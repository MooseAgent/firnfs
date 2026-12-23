//! a tar stream applied to a volume as an image layer, no request per file

use crate::attr::{errno, file_type, now};
use crate::engine::{link, Engine, State};
use crate::tar::{self, Entry, Event, Kind, Reader};
use firn_core::model::{Edit, Error, Ino, Meta, Vol, ROOT};
use firn_core::store::StoreError;
use firn_core::tree::Body;
use firn_fuse::Errno;
use std::collections::{HashSet, VecDeque};

/// OCI: the name after the prefix is gone from the layers below
const WHITEOUT: &[u8] = b".wh.";
/// OCI: the directory shows nothing from the layers below
const OPAQUE: &[u8] = b".wh..wh..opq";

/// symlinks followed in one path, as the kernel allows
const HOPS: usize = 40;

/// regular file whose bytes are still arriving
struct Filling {
    ino: Ino,
    at: u64,
    left: u64,
    meta: Meta,
}

struct Work {
    vol: Vol,
    filling: Option<Filling>,
    /// creating children moves a directory's mtime: set last
    dirs: Vec<(Ino, Meta)>,
    /// names this stream made: an opaque marker spares them
    placed: HashSet<(Ino, Vec<u8>)>,
    /// names changed in the volume's root, which the kernel may cache
    top: HashSet<Vec<u8>>,
}

pub struct Intake {
    reader: Reader,
    work: Work,
    /// bytes taken: the only offset the next write may have
    taken: u64,
    failed: bool,
}

/// as `filepath.Clean` on a rooted path: `..` cannot climb out
fn clean(path: &[u8]) -> Vec<&[u8]> {
    let mut parts = Vec::new();
    for part in path.split(|b| *b == b'/') {
        match part {
            b"" | b"." => {}
            b".." => drop(parts.pop()),
            part => parts.push(part),
        }
    }
    parts
}

/// the kernel's encoding, which `Meta::rdev` holds
fn device(major: u32, minor: u32) -> u32 {
    minor & 0xff | major << 8 | (minor & !0xff) << 12
}

impl Work {
    fn lookup(&self, state: &State, dir: Ino, name: &[u8]) -> Result<Option<Ino>, Errno> {
        match state.store().lookup(self.vol, dir, name) {
            Ok(ino) => Ok(Some(ino)),
            Err(StoreError::Fs(Error::NotFound)) => Ok(None),
            Err(e) => Err(errno(e)),
        }
    }

    fn is_dir(&self, state: &State, ino: Ino) -> bool {
        (state.node(self.vol, ino)).is_some_and(|node| matches!(node.body, Body::Dir(_)))
    }

    fn children(&self, state: &State, dir: Ino) -> Vec<(Vec<u8>, Ino)> {
        match state.node(self.vol, dir).map(|node| &node.body) {
            Some(Body::Dir(names)) => (names.from(0))
                .map(|(_, name, ino)| (name.to_vec(), ino))
                .collect(),
            _ => Vec::new(),
        }
    }

    /// where `parts` lead, symlinks followed inside the volume. `make`: missing directories appear
    fn walk(&mut self, state: &mut State, parts: &[&[u8]], make: bool) -> Result<Ino, Errno> {
        let mut todo: VecDeque<Vec<u8>> = parts.iter().map(|part| part.to_vec()).collect();
        let (mut trail, mut hops) = (vec![ROOT], 0);
        while let Some(part) = todo.pop_front() {
            match part.as_slice() {
                b"" | b"." => continue,
                b".." => {
                    if trail.len() > 1 {
                        trail.pop();
                    }
                    continue;
                }
                _ => {}
            }
            let dir = trail[trail.len() - 1];
            if !self.is_dir(state, dir) {
                return Err(libc::ENOTDIR);
            }
            let Some(ino) = self.lookup(state, dir, &part)? else {
                if !make {
                    return Err(libc::ENOENT);
                }
                let time = now();
                let meta = Meta {
                    mode: libc::S_IFDIR | 0o755,
                    rdev: 0,
                    uid: 0,
                    gid: 0,
                    mtime: time,
                    ctime: time,
                    atime: time,
                };
                trail.push(self.create(state, dir, &part, true, meta)?);
                continue;
            };
            let node = state.node(self.vol, ino).ok_or(libc::EIO)?;
            if file_type(node) != libc::S_IFLNK {
                trail.push(ino);
                continue;
            }
            hops += 1;
            if hops > HOPS {
                return Err(libc::ELOOP);
            }
            let target = state.read(self.vol, ino, 0, usize::MAX).map_err(errno)?;
            if target.first() == Some(&b'/') {
                trail.truncate(1);
            }
            for piece in target.split(|b| *b == b'/').rev() {
                todo.push_front(piece.to_vec());
            }
        }
        Ok(trail[trail.len() - 1])
    }

    fn create(
        &mut self,
        state: &mut State,
        dir: Ino,
        name: &[u8],
        is_dir: bool,
        meta: Meta,
    ) -> Result<Ino, Errno> {
        let ino = state.alloc_ino();
        let create = Edit::Create {
            at: link(dir, name),
            ino,
            dir: is_dir,
            meta,
        };
        state.edit(self.vol, create).map_err(errno)?;
        if dir == ROOT {
            self.top.insert(name.to_vec());
        }
        Ok(ino)
    }

    /// `name` in `dir` and all below it. depth is the stream's to choose: no recursion
    fn remove(
        &mut self,
        engine: &Engine,
        state: &mut State,
        dir: Ino,
        name: &[u8],
    ) -> Result<(), Errno> {
        let Some(ino) = self.lookup(state, dir, name)? else {
            return Ok(());
        };
        if dir == ROOT {
            self.top.insert(name.to_vec());
        }
        let mut stack = vec![(dir, name.to_vec(), ino, false)];
        while let Some((dir, name, ino, emptied)) = stack.pop() {
            let below = match emptied {
                true => Vec::new(),
                false => self.children(state, ino),
            };
            if below.is_empty() {
                let (at, time) = (link(dir, &name), now());
                (state.edit(self.vol, Edit::Unlink { at, time })).map_err(errno)?;
                engine.reap_if_unreferenced(state, self.vol, ino);
                continue;
            }
            stack.push((dir, name, ino, true));
            stack.extend((below.into_iter()).map(|(name, child)| (ino, name, child, false)));
        }
        Ok(())
    }

    /// removes what this stream did not place, at any depth
    fn hide_lower(&mut self, engine: &Engine, state: &mut State, dir: Ino) -> Result<(), Errno> {
        let mut dirs = vec![dir];
        while let Some(dir) = dirs.pop() {
            for (name, ino) in self.children(state, dir) {
                let key = (dir, name);
                if !self.placed.contains(&key) {
                    self.remove(engine, state, dir, &key.1)?;
                } else if self.is_dir(state, ino) {
                    dirs.push(ino);
                }
            }
        }
        Ok(())
    }

    /// store stamps and strips set-id as it goes: make it what the stream says
    fn settle(&self, state: &mut State, ino: Ino, want: Meta) -> Result<(), Errno> {
        let Some(node) = state.node(self.vol, ino) else {
            return Ok(());
        };
        let has = node.meta;
        if (Meta {
            ctime: has.ctime,
            ..want
        }) == has
        {
            return Ok(());
        }
        let meta = Meta {
            ctime: now(),
            ..want
        };
        (state.edit(self.vol, Edit::SetMeta { ino, meta })).map_err(errno)
    }

    fn place(&mut self, engine: &Engine, state: &mut State, entry: Entry) -> Result<(), Errno> {
        let parts = clean(&entry.path);
        // the root itself: nothing to place
        let Some((base, above)) = parts.split_last() else {
            return Ok(());
        };
        let dir = self.walk(state, above, true)?;
        if !self.is_dir(state, dir) {
            return Err(libc::ENOTDIR);
        }
        if *base == OPAQUE {
            return self.hide_lower(engine, state, dir);
        }
        if let Some(gone) = base.strip_prefix(WHITEOUT) {
            return self.remove(engine, state, dir, gone);
        }
        let found = self.lookup(state, dir, base)?;
        // a directory over a directory merges. anything else replaces
        let merged = found.filter(|ino| entry.kind == Kind::Dir && self.is_dir(state, *ino));
        if found.is_some() && merged.is_none() {
            self.remove(engine, state, dir, base)?;
        }
        self.placed.insert((dir, base.to_vec()));
        let kind = match entry.kind {
            Kind::Link => {
                // the name itself, as link(2): a symlink gets a second name, not its target
                let named = clean(&entry.link);
                let (last, above) = named.split_last().ok_or(libc::EPERM)?;
                let within = self.walk(state, above, false)?;
                let target = self.lookup(state, within, last)?.ok_or(libc::ENOENT)?;
                let (at, time) = (link(dir, base), now());
                let add = Edit::Link {
                    ino: target,
                    at,
                    time,
                };
                if dir == ROOT {
                    self.top.insert(base.to_vec());
                }
                return state.edit(self.vol, add).map_err(|e| match e {
                    StoreError::Fs(Error::IsDir) => libc::EPERM,
                    e => errno(e),
                });
            }
            Kind::File => libc::S_IFREG,
            Kind::Dir => libc::S_IFDIR,
            Kind::Symlink => libc::S_IFLNK,
            Kind::Char => libc::S_IFCHR,
            Kind::Block => libc::S_IFBLK,
            Kind::Fifo => libc::S_IFIFO,
        };
        let meta = Meta {
            mode: match entry.kind {
                Kind::Symlink => kind | 0o777,
                _ => kind | entry.mode,
            },
            rdev: match entry.kind {
                Kind::Char | Kind::Block => device(entry.major, entry.minor),
                _ => 0,
            },
            uid: entry.uid,
            gid: entry.gid,
            mtime: entry.mtime,
            ctime: now(),
            atime: entry.mtime,
        };
        let ino = match merged {
            Some(ino) => ino,
            None => self.create(state, dir, base, entry.kind == Kind::Dir, meta)?,
        };
        if entry.kind == Kind::Symlink {
            if entry.link.is_empty() {
                return Err(libc::EINVAL);
            }
            (state.write(self.vol, ino, 0, &entry.link, meta.mtime, true)).map_err(errno)?;
        }
        let plain = matches!(entry.kind, Kind::File | Kind::Dir);
        for (name, value) in entry.xattrs {
            // as a mount: ACLs would be stored, not enforced
            if name.starts_with(b"system.posix_acl_") {
                continue;
            }
            // as the kernel: user attributes on files and directories only
            if name.starts_with(b"user.") && !plain {
                continue;
            }
            let set = Edit::SetXattr {
                ino,
                name,
                value: Some(value),
                time: now(),
            };
            state.edit(self.vol, set).map_err(errno)?;
        }
        match entry.kind {
            Kind::Dir => self.dirs.push((ino, meta)),
            Kind::File if entry.size > 0 => {
                self.filling = Some(Filling {
                    ino,
                    at: 0,
                    left: entry.size,
                    meta,
                });
            }
            _ => self.settle(state, ino, meta)?,
        }
        Ok(())
    }

    fn fill(&mut self, state: &mut State, data: &[u8]) -> Result<(), Errno> {
        let filling = self.filling.as_mut().ok_or(libc::EIO)?;
        let Filling { ino, at, meta, .. } = *filling;
        (state.write(self.vol, ino, at, data, meta.mtime, true)).map_err(errno)?;
        filling.at += data.len() as u64;
        filling.left -= data.len() as u64;
        if filling.left == 0 {
            self.filling = None;
            self.settle(state, ino, meta)?;
        }
        Ok(())
    }

    fn on(&mut self, engine: &Engine, event: Event<'_>) -> Result<(), Errno> {
        // one entry or one piece per lock: other volumes' requests go between
        let mut state = engine.lock();
        match event {
            Event::Entry(entry) => self.place(engine, &mut state, entry),
            Event::Data(data) => self.fill(&mut state, data),
        }
    }
}

impl Intake {
    /// `top`: root names a stream that never finished had changed
    pub fn new(vol: Vol, top: HashSet<Vec<u8>>) -> Intake {
        Intake {
            reader: Reader::default(),
            work: Work {
                vol,
                filling: None,
                dirs: Vec::new(),
                placed: HashSet::new(),
                top,
            },
            taken: 0,
            failed: false,
        }
    }

    /// takes no more. the root names it changed go to its successor
    pub fn abandon(&mut self) -> HashSet<Vec<u8>> {
        self.failed = true;
        std::mem::take(&mut self.work.top)
    }

    pub fn take(&mut self, engine: &Engine, offset: u64, data: &[u8]) -> Result<(), Errno> {
        if self.failed {
            return Err(libc::EIO);
        }
        if offset != self.taken {
            return Err(libc::EINVAL);
        }
        let Intake { reader, work, .. } = self;
        let fed = reader.feed(data, &mut |event| work.on(engine, event));
        self.failed = fed.is_err();
        self.taken += data.len() as u64;
        fed.map_err(|e| match e {
            tar::Error::Malformed(_) => libc::EINVAL,
            tar::Error::Sink(errno) => errno,
        })
    }

    /// the stream's end: whether all of it applied, and the root's changed names
    pub fn finish(&mut self, engine: &Engine) -> (Result<(), Errno>, HashSet<Vec<u8>>) {
        let top = std::mem::take(&mut self.work.top);
        if self.failed {
            return (Err(libc::EIO), top);
        }
        self.failed = true;
        if !self.reader.resting() {
            return (Err(libc::EINVAL), top);
        }
        let mut state = engine.lock();
        for (ino, meta) in std::mem::take(&mut self.work.dirs) {
            // a later entry may have replaced it
            if !self.work.is_dir(&state, ino) {
                continue;
            }
            if let Err(e) = self.work.settle(&mut state, ino, meta) {
                return (Err(e), top);
            }
        }
        (Ok(()), top)
    }
}
