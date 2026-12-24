mod upgrade;

use crate::attr::{
    attr, errno, file_type, intake_attr, nanos, now, top_attr, PERM_MASK, SPECIAL, TOP_INO,
};
use crate::control;
use crate::engine::check::Place;
use crate::engine::{link, Engine, State};
use crate::handles::{Handles, Key};
use crate::intake::Intake;
use crate::stale::{Invalidations, Stale};
use crate::tally::{Tally, CHECKPOINTS};
use firn_core::model::{Edit, Error, Ino, Meta, Vol, BLOCK, NAME_MAX, ROOT, XATTR_MAX};
use firn_core::store::StoreError;
use firn_core::tree::{Body, Xattrs};
use firn_fuse::abi::{
    Attr, AttrOut, EntryOut, FallocateIn, GetattrIn, GetxattrIn, InHeader, IoctlOut, OpenOut,
    ReadIn, SetattrIn, StatfsOut, WriteOut, FATTR_ATIME, FATTR_ATIME_NOW, FATTR_CTIME, FATTR_FH,
    FATTR_GID, FATTR_KILL_SUIDGID, FATTR_MODE, FATTR_MTIME, FATTR_MTIME_NOW, FATTR_SIZE, FATTR_UID,
    FOPEN_KEEP_CACHE, GETATTR_FH, WRITE_CACHE, WRITE_KILL_SUIDGID,
};
use firn_fuse::abi::{ROOT_ID, WRITE};
use firn_fuse::{forgets, Errno, Kernel, Op, Out, Serve, LATER};
use std::collections::{HashMap, VecDeque};
use std::sync::atomic::{AtomicU64, AtomicUsize, Ordering};
use std::sync::{Arc, Mutex, MutexGuard, OnceLock};
use std::thread;
use std::time::Duration;
pub use upgrade::knock;
use upgrade::Upgrades;

/// sole writer inside a volume: any TTL is safe
const TTL: u64 = 3600;

/// `fh` of a descriptor that can write
const WRITER: u64 = 1;

pub struct Mount {
    engine: Arc<Engine>,
    stale: Arc<Invalidations>,
    kernel: OnceLock<Kernel>,
    /// last fork or drop: the top directory's mtime
    listed: AtomicU64,
    tally: Tally,
    /// volumes taking a tar stream: the kernel may learn nothing of them
    intakes: Mutex<HashMap<Vol, Arc<Mutex<Intake>>>>,
    /// `intakes.len()`, read without the lock
    taking: AtomicUsize,
    upgrades: Upgrades,
}

/// kernel's limit on a symlink's target
const LINK_MAX: usize = 4096;

/// kernel's limit
const XATTR_LIST_MAX: usize = 1 << 16;

/// of one file, as ext4 has it. they are a list
const NAMES_MAX: usize = 65_000;

/// size 0: answer the length
fn sized(out: &mut Out, size: u32, answer: &[u8]) -> Result<(), Errno> {
    let len = answer.len() as u32;
    match size {
        0 => out.put(&GetxattrIn {
            size: len,
            padding: 0,
        }),
        size if size < len => Err(libc::ERANGE),
        _ => out.bytes(answer),
    }
}

fn checked(name: &[u8]) -> Result<&[u8], Errno> {
    if name.len() > NAME_MAX {
        return Err(libc::ENAMETOOLONG);
    }
    Ok(name)
}

/// `<volume>.tar` in the top directory, never listed
fn intake_named(name: &[u8]) -> Option<Vol> {
    vol_named(name.strip_suffix(b".tar")?)
}

fn vol_named(name: &[u8]) -> Option<Vol> {
    let text = std::str::from_utf8(name).ok()?;
    let vol: Vol = text.parse().ok()?;
    (vol.to_string() == text).then_some(vol)
}

fn word(data: &[u8], at: usize) -> Result<u64, Errno> {
    let bytes = data.get(8 * at..8 * at + 8).ok_or(libc::EINVAL)?;
    Ok(u64::from_ne_bytes(
        bytes.try_into().map_err(|_| libc::EINVAL)?,
    ))
}

/// kernel flushing the times it keeps for a file
fn stamps_only(set: &SetattrIn) -> bool {
    set.valid & !FATTR_FH == FATTR_MTIME | FATTR_CTIME
}

/// for a change of a file's bytes. kernel stamps it, and sends the stamp
/// if it is another: one of ours would be news to it
fn kept_time(state: &State, vol: Vol, ino: Ino) -> u64 {
    state.node(vol, ino).map_or(0, |node| node.meta.mtime)
}

/// an empty file, and no block to give it
fn starved(state: &State, key: Key) -> bool {
    let Key::Node { vol, ino } = key else {
        return false;
    };
    state.full()
        && (state.node(vol, ino))
            .is_some_and(|node| matches!(&node.body, Body::File(file) if file.held() == 0))
}

fn within(key: Key) -> Result<(Vol, Ino), Errno> {
    match key {
        Key::Top | Key::Intake { .. } => Err(libc::EPERM),
        Key::Node { vol, ino } => Ok((vol, ino)),
    }
}

impl Mount {
    /// `volume`: its root is the mount's
    pub fn new(engine: Arc<Engine>, volume: Option<Vol>) -> Mount {
        if let Some(vol) = volume {
            let root = Key::Node { vol, ino: ROOT };
            *engine.handles() = Handles::below(root);
        }
        Mount::over(engine)
    }

    /// what a server before this one left. the engine has the handles
    pub fn resumed(engine: Arc<Engine>, listed: u64, stale: VecDeque<Stale>) -> Mount {
        let mount = Mount::over(engine);
        mount.listed.store(listed, Ordering::Relaxed);
        stale.into_iter().for_each(|stale| mount.stale.add(stale));
        mount
    }

    fn over(engine: Arc<Engine>) -> Mount {
        Mount {
            engine,
            stale: Arc::default(),
            kernel: OnceLock::new(),
            listed: AtomicU64::new(now()),
            tally: Tally::default(),
            intakes: Mutex::default(),
            taking: AtomicUsize::new(0),
            upgrades: Upgrades::default(),
        }
    }

    fn attr_of(&self, state: &State, key: Key) -> Result<Attr, Errno> {
        match key {
            Key::Top => Ok(top_attr(self.listed.load(Ordering::Relaxed))),
            Key::Intake { vol } => Ok(intake_attr(vol)),
            Key::Node { vol, ino } => Ok(attr(ino, state.node(vol, ino).ok_or(libc::ESTALE)?)),
        }
    }

    /// 0: kernel asks again before each write, see `writable`
    fn attr_ttl(&self, state: &State, key: Key) -> u64 {
        match starved(state, key) {
            true => 0,
            false => TTL,
        }
    }

    /// what a write is about to run into. the kernel takes its pages and
    /// sends them later, when nobody waits for the answer
    fn writable(&self, id: u64, key: Key, args: &GetattrIn) -> Result<(), Errno> {
        if args.getattr_flags & GETATTR_FH == 0 {
            return Ok(());
        }
        let writer = args.fh == WRITER;
        // without open requests a descriptor has no `fh`
        let told = writer || !self.engine.shared();
        let why = |state: &State| {
            let refused = self.engine.handles().refused(id, state.room());
            let starved = (writer && starved(state, key)).then_some(libc::ENOSPC);
            refused.filter(|_| told).or(starved)
        };
        if why(&self.engine.view()).is_none() {
            return Ok(());
        }
        let last = self.engine.with_space(None, |state| match why(state) {
            Some(libc::ENOSPC) => Err(StoreError::NoSpace),
            why => Ok(why),
        });
        if last != Err(LATER) {
            self.engine.handles().told(id);
        }
        match last? {
            None => Ok(()),
            Some(why) => Err(why),
        }
    }

    fn attr_out(&self, state: &State, key: Key) -> Result<AttrOut, Errno> {
        Ok(AttrOut {
            attr_valid: self.attr_ttl(state, key),
            attr: self.attr_of(state, key)?,
            ..Default::default()
        })
    }

    /// kernel's cached volume listing goes by this mtime
    fn relisted(&self) {
        self.listed.fetch_max(now(), Ordering::Relaxed);
        self.listed.fetch_add(1, Ordering::Relaxed);
        self.forget_dir(ROOT_ID);
    }

    fn intakes(&self) -> MutexGuard<'_, HashMap<Vol, Arc<Mutex<Intake>>>> {
        (self.intakes.lock()).unwrap_or_else(|poisoned| poisoned.into_inner())
    }

    fn taking(&self, vol: Vol) -> bool {
        self.taking.load(Ordering::Relaxed) != 0 && self.intakes().contains_key(&vol)
    }

    /// EBUSY: a stream is changing the volume behind the kernel
    fn key(&self, id: u64) -> Result<Key, Errno> {
        let key = self.engine.handles().key(id).ok_or(libc::ESTALE)?;
        match key {
            Key::Node { vol, .. } if self.taking(vol) => Err(libc::EBUSY),
            key => Ok(key),
        }
    }

    /// offset 0 starts a stream, over an abandoned one too
    fn take(&self, vol: Vol, args: &ReadIn, data: &[u8]) -> Result<(), Errno> {
        // cached pages arrive in any order
        if args.io_flags & WRITE_CACHE != 0 {
            return Err(libc::EINVAL);
        }
        let intake = match args.offset {
            0 => self.begin(vol)?,
            _ => (self.intakes().get(&vol).cloned()).ok_or(libc::EINVAL)?,
        };
        let mut intake = intake
            .lock()
            .unwrap_or_else(|poisoned| poisoned.into_inner());
        intake.take(&self.engine, args.offset, data)
    }

    fn begin(&self, vol: Vol) -> Result<Arc<Mutex<Intake>>, Errno> {
        if (self.engine.view().volume(vol)).ok_or(libc::ENOENT)?.sealed {
            return Err(libc::EROFS);
        }
        // no lock held: its writer may be waiting for one
        let abandoned = self.intakes().get(&vol).cloned();
        let top = abandoned
            .map(|old| (old.lock().unwrap_or_else(|poisoned| poisoned.into_inner())).abandon());
        let mut intakes = self.intakes();
        // a held node may cache what the stream is about to change
        let held = (self.engine.handles().within(vol)).any(|(_, ino)| ino != ROOT);
        if top.is_none() && held {
            return Err(libc::EBUSY);
        }
        let fresh = Arc::new(Mutex::new(Intake::new(vol, top.unwrap_or_default())));
        intakes.insert(vol, fresh.clone());
        self.taking.store(intakes.len(), Ordering::Relaxed);
        Ok(fresh)
    }

    fn end(&self, vol: Vol) {
        let mut intakes = self.intakes();
        intakes.remove(&vol);
        self.taking.store(intakes.len(), Ordering::Relaxed);
    }

    /// stream's fsync: it ended whole, and the kernel may look again
    fn finish(&self, vol: Vol) -> Result<(), Errno> {
        let Some(intake) = self.intakes().get(&vol).cloned() else {
            return Ok(());
        };
        let (done, top) = (intake.lock())
            .unwrap_or_else(|poisoned| poisoned.into_inner())
            .finish(&self.engine);
        let held: Vec<(u64, bool)> = {
            let state = self.engine.view();
            let dir =
                |ino| (state.node(vol, ino)).is_none_or(|node| file_type(node) == libc::S_IFDIR);
            let handles = self.engine.handles();
            handles
                .within(vol)
                .map(|(id, ino)| (id, dir(ino)))
                .collect()
        };
        self.end(vol);
        let root = self.engine.handles().id(Key::Node { vol, ino: ROOT });
        for name in root.iter().flat_map(|_| &top) {
            self.forget_name(root.unwrap_or(ROOT_ID), name);
        }
        for (id, dir) in held {
            match dir {
                true => self.forget_dir(id),
                false => self.forget(Stale::Attr { id }),
            }
        }
        done
    }

    /// holds one more lookup on `key`
    fn entry(&self, state: &State, key: Key, ttl: u64) -> Result<EntryOut, Errno> {
        let attr = self.attr_of(state, key)?;
        Ok(EntryOut {
            nodeid: self.engine.handles().remember(key),
            entry_valid: ttl,
            attr_valid: self.attr_ttl(state, key),
            attr,
            ..Default::default()
        })
    }

    fn lookup(&self, header: &InHeader, name: &[u8]) -> Result<EntryOut, Errno> {
        let (vol, dir) = match self.key(header.nodeid)? {
            Key::Top => {
                let state = self.engine.view();
                if let Some(vol) = intake_named(name).filter(|vol| state.volume(*vol).is_some()) {
                    let key = Key::Intake { vol };
                    // not cached: gone with its volume
                    return Ok(EntryOut {
                        nodeid: self.engine.handles().remember(key),
                        attr: intake_attr(vol),
                        ..Default::default()
                    });
                }
                let vol = vol_named(name).ok_or(libc::ENOENT)?;
                let key = self.engine.key(&state, vol, ROOT).ok_or(libc::ENOENT)?;
                return self.entry(&state, key, TTL);
            }
            Key::Node { vol, ino } => (vol, ino),
            Key::Intake { .. } => return Err(libc::ENOTDIR),
        };
        let name = checked(name)?;
        // for the tests: a bug
        debug_assert!(name != b"a name that panics");
        let state = self.engine.view();
        let found = match state.store().lookup(vol, dir, name) {
            Ok(found) => found,
            // kernel caches the miss
            Err(StoreError::Fs(Error::NotFound)) if state.node(vol, dir).is_some() => {
                return Ok(EntryOut {
                    entry_valid: TTL,
                    ..Default::default()
                });
            }
            Err(e) => return Err(errno(e)),
        };
        let key = self.engine.key(&state, vol, found).ok_or(libc::ENOENT)?;
        let pending = self.engine.handles().breaking(header.pid);
        if pending != Some(key) {
            // walk ended on another file: pending break needs nothing
            let last = (state.node(vol, found)).is_some_and(|node| {
                file_type(node) != libc::S_IFDIR && file_type(node) != libc::S_IFLNK
            });
            if pending.is_some() && last {
                self.engine.handles().broke(header.pid, false);
            }
            return self.entry(&state, key, TTL);
        }
        // came back by name after ESTALE: make file the fork's
        drop(state);
        let mut state = self.engine.lock();
        let meta = state.node(vol, found).ok_or(libc::ENOENT)?.meta;
        let own = state.edit(vol, Edit::SetMeta { ino: found, meta });
        let refused = matches!(own, Err(StoreError::Fs(Error::ReadOnly)));
        self.engine.handles().broke(header.pid, refused);
        if !refused {
            own.map_err(errno)?;
        }
        self.renamed_key(&state, vol, found, pending, Some((dir, name)));
        let key = self.engine.key(&state, vol, found).ok_or(libc::ENOENT)?;
        self.entry(&state, key, TTL)
    }

    /// a moment later, from the thread that may wait
    fn forget(&self, what: Stale) {
        self.stale.add(what);
    }

    fn forget_name(&self, dir: u64, name: &[u8]) {
        let name = name.to_vec();
        self.forget(Stale::Name { dir, name });
    }

    /// directories only, lock not held: their eviction awaits no request
    fn forget_dir(&self, id: u64) {
        if let Some(kernel) = self.kernel.get() {
            // failure: nothing cached
            let _ = kernel.forget_attr(id);
        }
    }

    /// kernel's time flush for a shared file a fork changed
    fn echoed(&self, state: &State, id: u64, key: Key, set: &SetattrIn) -> bool {
        let Key::Node { vol, ino } = key else {
            return false;
        };
        let flushed = stamps_only(set);
        let sealed = state.volume(vol).is_some_and(|volume| volume.sealed);
        let kept = (state.node(vol, ino))
            .is_some_and(|node| node.meta.mtime == nanos(set.mtime, set.mtimensec));
        if flushed && sealed && kept {
            self.forget(Stale::Attr { id });
        }
        flushed && sealed && kept
    }

    /// file became fork's own: kernel must look names up again
    fn renamed_key(
        &self,
        state: &State,
        vol: Vol,
        ino: Ino,
        before: Option<Key>,
        fresh: Option<(Ino, &[u8])>,
    ) {
        if before.is_none() || self.engine.key(state, vol, ino) == before {
            return;
        }
        let Some(node) = state.node(vol, ino) else {
            return;
        };
        for link in &node.links {
            if fresh == Some((link.dir, link.name.as_slice())) {
                continue;
            }
            let dir = Key::Node { vol, ino: link.dir };
            if let Some(dir) = self.engine.handles().id(dir) {
                self.forget_name(dir, &link.name);
            }
        }
    }

    /// sealed owner: see `Handles::stale`
    fn changeable(&self, state: &State, header: &InHeader, key: Key) -> Result<(), Errno> {
        let (vol, ino) = within(key)?;
        let volume = state.volume(vol).ok_or(libc::ESTALE)?;
        if !volume.sealed {
            return Ok(());
        }
        match state.node(vol, ino).map(|node| &node.body) {
            Some(Body::File(_)) => Err(self.engine.handles().stale(header.pid, key)),
            _ => Err(libc::EROFS),
        }
    }

    fn create(
        &self,
        header: &InHeader,
        name: &[u8],
        dir: bool,
        (mode, rdev): (u32, u32),
        content: &[u8],
    ) -> Result<EntryOut, Errno> {
        let (vol, parent) = within(self.key(header.nodeid)?)?;
        let at = link(parent, checked(name)?);
        let mut state = self.engine.lock();
        let (ino, time) = (state.alloc_ino(), now());
        // setgid dir: children get its group, subdirs the bit
        let above = state.node(vol, parent).ok_or(libc::ENOENT)?.meta;
        let (mode, gid) = match (above.mode & libc::S_ISGID != 0, dir) {
            (true, true) => (mode | libc::S_ISGID, above.gid),
            (true, false) => (mode, above.gid),
            (false, _) => (mode, header.gid),
        };
        let meta = Meta {
            mode,
            rdev,
            uid: header.uid,
            gid,
            mtime: time,
            ctime: time,
            atime: time,
        };
        let create = Edit::Create {
            at: at.clone(),
            ino,
            dir,
            meta,
        };
        state.edit(vol, create).map_err(errno)?;
        if let Err(e) = state.write(vol, ino, 0, content, meta.mtime, true) {
            // no symlink without target
            let _ = state.edit(vol, Edit::Unlink { at, time });
            self.engine.reap_if_unreferenced(&mut state, vol, ino);
            return Err(errno(e));
        }
        self.entry(&state, Key::Node { vol, ino }, TTL)
    }

    fn remove(&self, parent: u64, name: &[u8], dir: bool) -> Result<(), Errno> {
        let (vol, parent) = within(self.key(parent)?)?;
        let name = checked(name)?;
        let mut state = self.engine.lock();
        let child = state.store().lookup(vol, parent, name).map_err(errno)?;
        let is_dir = state
            .node(vol, child)
            .is_some_and(|node| matches!(node.body, Body::Dir(_)));
        match (dir, is_dir) {
            (true, false) => return Err(libc::ENOTDIR),
            (false, true) => return Err(libc::EISDIR),
            _ => {}
        }
        let before = self.engine.key(&state, vol, child);
        let (at, time) = (link(parent, name), now());
        (state.edit(vol, Edit::Unlink { at, time })).map_err(errno)?;
        self.renamed_key(&state, vol, child, before, None);
        self.engine.reap_if_unreferenced(&mut state, vol, child);
        Ok(())
    }

    fn rename(
        &self,
        parent: u64,
        name: &[u8],
        newparent: u64,
        newname: &[u8],
        flags: u32,
    ) -> Result<(), Errno> {
        let (name, newname) = (checked(name)?, checked(newname)?);
        if flags & !libc::RENAME_NOREPLACE != 0 {
            return Err(libc::EINVAL);
        }
        let (vol, parent) = within(self.key(parent)?)?;
        let (newvol, newparent) = within(self.key(newparent)?)?;
        if vol != newvol {
            return Err(libc::EXDEV);
        }
        let mut state = self.engine.lock();
        let moved = state.store().lookup(vol, parent, name).map_err(errno)?;
        let replaced = state.store().lookup(vol, newparent, newname).ok();
        if flags & libc::RENAME_NOREPLACE != 0 && replaced.is_some() {
            return Err(libc::EEXIST);
        }
        let key = |state: &State, ino| self.engine.key(state, vol, ino);
        let before = (
            key(&state, moved),
            replaced.and_then(|ino| key(&state, ino)),
        );
        let (from, to, time) = (link(parent, name), link(newparent, newname), now());
        (state.edit(vol, Edit::Rename { from, to, time })).map_err(errno)?;
        self.renamed_key(&state, vol, moved, before.0, None);
        if let Some(replaced) = replaced {
            self.renamed_key(&state, vol, replaced, before.1, None);
            self.engine.reap_if_unreferenced(&mut state, vol, replaced);
        }
        Ok(())
    }

    /// target id may be shared: directory names the fork
    fn link(&self, header: &InHeader, target: u64, name: &[u8]) -> Result<EntryOut, Errno> {
        let (vol, parent) = within(self.key(header.nodeid)?)?;
        let name = checked(name)?;
        let (_, ino) = within(self.key(target)?)?;
        let mut state = self.engine.lock();
        let before = self.engine.key(&state, vol, ino);
        if before != Some(self.key(target)?) {
            return Err(libc::EXDEV);
        }
        if (state.node(vol, ino)).is_some_and(|node| node.links.len() >= NAMES_MAX) {
            return Err(libc::EMLINK);
        }
        let (at, time) = (link(parent, name), now());
        state
            .edit(vol, Edit::Link { ino, at, time })
            .map_err(|e| match e {
                StoreError::Fs(Error::IsDir) => libc::EPERM,
                e => errno(e),
            })?;
        self.renamed_key(&state, vol, ino, before, Some((parent, name)));
        let key = self.engine.key(&state, vol, ino).ok_or(libc::ENOENT)?;
        self.entry(&state, key, TTL)
    }

    fn setattr(&self, header: &InHeader, set: &SetattrIn) -> Result<AttrOut, Errno> {
        let key = self.key(header.nodeid)?;
        let has = |bit| set.valid & bit != 0;
        let mut state = self.engine.lock();
        // kernel's times and truncation mean nothing to a stream
        if matches!(key, Key::Intake { .. }) {
            return Ok(AttrOut {
                attr: self.attr_of(&state, key)?,
                ..Default::default()
            });
        }
        if self.echoed(&state, header.nodeid, key, set) {
            return self.attr_out(&state, key);
        }
        self.changeable(&state, header, key)?;
        let (vol, ino) = within(key)?;
        // no name left: these times are never read back
        let orphan = (state.node(vol, ino)).is_some_and(|node| node.links.is_empty());
        if orphan && stamps_only(set) {
            return self.attr_out(&state, key);
        }
        let time = now();
        if has(FATTR_SIZE) {
            let fsetid = !has(FATTR_KILL_SUIDGID);
            // kernel's stamp if sent: no SetMeta needed after
            let stamp = match has(FATTR_CTIME) {
                true => nanos(set.ctime, set.ctimensec),
                false => time,
            };
            (state.truncate(vol, ino, set.size, stamp, fsetid)).map_err(errno)?;
        }
        let old = state.node(vol, ino).ok_or(libc::ENOENT)?.meta;
        let meta = Meta {
            mode: match has(FATTR_MODE) {
                true => old.mode & !PERM_MASK | set.mode & PERM_MASK,
                false => old.mode,
            },
            uid: if has(FATTR_UID) { set.uid } else { old.uid },
            gid: if has(FATTR_GID) { set.gid } else { old.gid },
            mtime: match (has(FATTR_MTIME), has(FATTR_MTIME_NOW)) {
                (true, true) => time,
                (true, false) => nanos(set.mtime, set.mtimensec),
                (false, _) => old.mtime,
            },
            atime: match (has(FATTR_ATIME), has(FATTR_ATIME_NOW)) {
                (true, true) => time,
                (true, false) => nanos(set.atime, set.atimensec),
                (false, _) => old.atime,
            },
            // files: kernel owns it
            ctime: match has(FATTR_CTIME) {
                true => nanos(set.ctime, set.ctimensec),
                false => time,
            },
            ..old
        };
        let given = FATTR_MODE | FATTR_UID | FATTR_GID | FATTR_ATIME | FATTR_MTIME | FATTR_CTIME;
        if has(given) && meta != old {
            let set = Edit::SetMeta { ino, meta };
            state.edit(vol, set).map_err(errno)?;
        }
        self.attr_out(&state, key)
    }

    /// wire has no caller flag: plain caller. kernel has sent the pages
    /// of a range to be zeroed first
    fn fallocate(&self, header: &InHeader, range: &FallocateIn) -> Result<(), Errno> {
        let end = (range.offset.checked_add(range.length)).ok_or(libc::EFBIG)?;
        let key = self.key(header.nodeid)?;
        self.changeable(&self.engine.view(), header, key)?;
        let (vol, ino) = within(key)?;
        let mode = range.mode as i32;
        let (zeroed, kept) = match mode & !libc::FALLOC_FL_KEEP_SIZE {
            0 => (false, true),
            libc::FALLOC_FL_PUNCH_HOLE => (true, false),
            libc::FALLOC_FL_ZERO_RANGE => (true, true),
            _ => return Err(libc::EOPNOTSUPP),
        };
        self.engine.with_space(None, |state| {
            let len = match state.node(vol, ino).map(|node| &node.body) {
                Some(Body::File(file)) => file.len(),
                _ => return Err(StoreError::Fs(Error::IsDir)),
            };
            // nothing is kept past the end
            let last = match mode & libc::FALLOC_FL_KEEP_SIZE {
                0 => end,
                _ => end.min(len),
            };
            let time = kept_time(state, vol, ino);
            if zeroed {
                state.punch(vol, ino, (range.offset, end), time, false)?;
            }
            if kept && range.offset < last {
                state.keep(vol, ino, (range.offset, last), time, false)?;
            }
            Ok(())
        })
    }

    /// None: top directory
    fn xattrs<'a>(&self, state: &'a State, id: u64) -> Result<Option<&'a Xattrs>, Errno> {
        let Key::Node { vol, ino } = self.key(id)? else {
            return Ok(None);
        };
        let node = state.node(vol, ino).ok_or(libc::ENOENT)?;
        Ok(Some(&node.xattrs))
    }

    /// no `value`: remove
    fn setxattr(
        &self,
        header: &InHeader,
        flags: u32,
        name: &[u8],
        value: Option<&[u8]>,
    ) -> Result<(), Errno> {
        // ACLs would be stored, not enforced
        if name.starts_with(b"system.posix_acl_") {
            return Err(libc::EOPNOTSUPP);
        }
        if name.len() > NAME_MAX {
            return Err(libc::ERANGE);
        }
        if value.is_some_and(|value| value.len() > XATTR_MAX) {
            return Err(libc::E2BIG);
        }
        let key = self.key(header.nodeid)?;
        let mut state = self.engine.lock();
        self.changeable(&state, header, key)?;
        let (vol, ino) = within(key)?;
        let xattrs = &state.node(vol, ino).ok_or(libc::ENOENT)?.xattrs;
        let had = xattrs.get(name).is_some();
        match flags as i32 {
            libc::XATTR_CREATE if had => return Err(libc::EEXIST),
            libc::XATTR_REPLACE if !had => return Err(libc::ENODATA),
            _ => {}
        }
        // kernel's list limit
        let listed: usize = xattrs.iter().map(|(name, _)| name.len() + 1).sum();
        if value.is_some() && !had && listed + name.len() + 1 > XATTR_LIST_MAX {
            return Err(libc::ENOSPC);
        }
        let set = Edit::SetXattr {
            ino,
            name: name.to_vec(),
            value: value.map(<[u8]>::to_vec),
            time: now(),
        };
        state.edit(vol, set).map_err(errno)
    }

    /// stateless: offset is hash place + 3, stable under changes
    fn readdir(&self, key: Key, args: &ReadIn, plus: bool, out: &mut Out<'_>) -> Result<(), Errno> {
        let state = self.engine.view();
        let (offset, limit) = (args.offset, args.size as usize);
        let dir = libc::S_IFDIR >> 12;
        let unnamed = plus.then(EntryOut::default);
        let (own, parent) = match key {
            Key::Intake { .. } => return Err(libc::ENOTDIR),
            Key::Top => (TOP_INO, TOP_INO),
            Key::Node { vol, ino } => {
                let node = state.node(vol, ino).ok_or(libc::ENOENT)?;
                match (node.links.first(), ino) {
                    (Some(link), _) => (ino, link.dir),
                    (None, ROOT) => (ino, TOP_INO),
                    (None, _) => (ino, ino),
                }
            }
        };
        if offset == 0 && !out.dirent(limit, unnamed.as_ref(), (own, 1, dir), b".") {
            return Ok(());
        }
        if offset <= 1 && !out.dirent(limit, unnamed.as_ref(), (parent, 2, dir), b"..") {
            return Ok(());
        }
        let from = offset.saturating_sub(2);
        // (place, volume, inode, type, name)
        let entries: Box<dyn Iterator<Item = (u64, Vol, Ino, u32, Vec<u8>)> + '_> = match key {
            Key::Top => Box::new(
                (state.store().vols().iter())
                    .filter(move |(vol, _)| *vol >= from)
                    .map(move |(vol, _)| (vol, vol, ROOT, dir, vol.to_string().into_bytes())),
            ),
            Key::Intake { .. } => return Err(libc::ENOTDIR),
            Key::Node { vol, ino } => {
                let Some(Body::Dir(names)) = state.node(vol, ino).map(|node| &node.body) else {
                    return Err(libc::ENOTDIR);
                };
                let state = &state;
                Box::new(names.from(from).filter_map(move |(hash, name, ino)| {
                    let kind = file_type(state.node(vol, ino)?) >> 12;
                    Some((hash, vol, ino, kind, name.to_vec()))
                }))
            }
        };
        let (mut place, mut start) = (None, out.len());
        // node ids given at this place
        let mut given = Vec::new();
        for (at, vol, ino, kind, name) in entries {
            if place != Some(at) {
                (place, start) = (Some(at), out.len());
                given.clear();
            }
            let entry = (self.engine.key(&state, vol, ino))
                .filter(|_| plus)
                .and_then(|key| self.entry(&state, key, TTL).ok());
            given.extend(entry.map(|entry| entry.nodeid));
            let entry = entry.or(unnamed);
            if !out.dirent(
                limit,
                entry.as_ref(),
                (ino, at.saturating_add(3), kind),
                &name,
            ) {
                // kernel counts lookups only for entries the reply holds
                let mut handles = self.engine.handles();
                for id in &given {
                    handles.forget(*id, 1);
                }
                // one place fills a whole reply: hash is broken
                if start == 0 {
                    return Err(libc::EIO);
                }
                out.rewind(start);
                break;
            }
        }
        Ok(())
    }

    fn statfs(&self) -> StatfsOut {
        let state = self.engine.view();
        let store = state.store();
        let free = state.spare_blocks();
        let files = (store.vols().iter())
            .map(|(_, volume)| volume.fs.nodes().len() as u64)
            .sum();
        StatfsOut {
            blocks: store.data_blocks(),
            bfree: free,
            bavail: free.saturating_sub(state.kept_blocks()),
            files,
            ffree: u64::MAX - files,
            bsize: BLOCK as u32,
            namelen: NAME_MAX as u32,
            frsize: BLOCK as u32,
            ..Default::default()
        }
    }

    /// caller: root or server's user. changes durable on return
    fn control(
        &self,
        header: &InHeader,
        cmd: u32,
        data: &[u8],
        out: &mut Out<'_>,
    ) -> Result<(), Errno> {
        let top = self.key(header.nodeid)? == Key::Top;
        let any = matches!(cmd, control::STATS | control::CHECK | control::UPGRADE);
        if !top && !(header.nodeid == ROOT_ID && any) {
            return Err(libc::ENOTTY);
        }
        // SAFETY: cannot fail
        if header.uid != 0 && header.uid != unsafe { libc::geteuid() } {
            return Err(libc::EPERM);
        }
        let vol = || word(data, 0);
        let mut dropped = None;
        let answer: Vec<u64> = match cmd {
            control::FORK => {
                let wanted = Some(word(data, 1)?).filter(|wanted| *wanted != 0);
                let made = self.engine.lock().fork(vol()?, wanted).map_err(errno)?;
                vec![vol()?, made]
            }
            control::SEAL => {
                if self.taking(vol()?) {
                    return Err(libc::EBUSY);
                }
                self.engine.lock().seal(vol()?).map_err(errno)?;
                vec![]
            }
            control::DROP => {
                let mut state = self.engine.lock();
                state.discard(vol()?).map_err(errno)?;
                let root = Key::Node {
                    vol: vol()?,
                    ino: ROOT,
                };
                dropped = self.engine.handles().id(root);
                self.end(vol()?);
                vec![]
            }
            control::USAGE => {
                let used = self.engine.view().usage(vol()?);
                let (nodes, blocks) = used.ok_or(libc::ENOENT)?;
                vec![nodes, blocks * BLOCK]
            }
            control::CHECK => {
                let from = Place {
                    vol: vol()?,
                    ino: word(data, 1)?,
                    block: word(data, 2)?,
                };
                control::answer(&self.engine.check(from))
            }
            control::UPGRADE => {
                // as it was before: this one may have failed by the next line
                let told = self.upgrades.told();
                if word(data, 0)? != 0 {
                    self.upgrades.ask();
                }
                told.words()
            }
            control::STATS => {
                let mut counts = self.tally.counts();
                counts[CHECKPOINTS] = self.engine.view().paused();
                counts.as_flattened().to_vec()
            }
            _ => return Err(libc::ENOTTY),
        };
        if matches!(cmd, control::FORK | control::SEAL | control::DROP) {
            self.engine.fsync().map_err(errno)?;
        }
        if cmd == control::DROP {
            // kernel still holds the name and all below
            self.forget_name(ROOT_ID, vol()?.to_string().as_bytes());
        }
        // a walk revalidates the root's attributes: finds volume gone
        if let Some(root) = dropped {
            self.forget_dir(root);
        }
        if matches!(cmd, control::FORK | control::DROP) {
            self.relisted();
        }
        out.put(&IoctlOut::default())?;
        (answer.iter()).try_for_each(|word| out.bytes(&word.to_ne_bytes()))
    }
}

impl Serve for Mount {
    fn attach(&self, kernel: Kernel) {
        let _ = self.kernel.set(kernel.clone());
        self.engine.attach(kernel.clone());
        let stale = self.stale.clone();
        thread::spawn(move || stale.send(&kernel));
    }

    fn admits(&self, opcode: u32, len: usize, before: usize) -> bool {
        opcode != WRITE || self.engine.admits(len, before)
    }

    fn admit(&self, opcode: u32, len: usize) {
        if opcode == WRITE {
            self.engine.admit(len);
        }
    }

    fn served(&self, opcode: u32, took: Duration) {
        self.tally.add(opcode, took);
    }

    fn panicked(&self) {
        self.upgrades.ask_after_a_bug();
    }

    fn say(&self, text: &str) {
        crate::log::say(text);
    }

    fn serve(&self, header: &InHeader, op: Op<'_>, out: &mut Out<'_>) -> Result<(), Errno> {
        let id = header.nodeid;
        let regular = |mode: u32, umask: u32| libc::S_IFREG | mode & !umask & PERM_MASK;
        match op {
            Op::Lookup { name } => out.put(&self.lookup(header, name)?),
            Op::Forget { nlookup } => {
                self.engine.forget([(id, nlookup)].into_iter());
                Ok(())
            }
            Op::BatchForget { items } => {
                self.engine
                    .forget(forgets(items).map(|one| (one.nodeid, one.nlookup)));
                Ok(())
            }
            Op::Getattr(args) => {
                let key = self.key(id)?;
                self.writable(id, key, &args)?;
                out.put(&self.attr_out(&self.engine.view(), key)?)
            }
            Op::Setattr(set) => out.put(&self.setattr(header, &set)?),
            Op::Readlink => {
                let (vol, ino) = within(self.key(id)?)?;
                let target = self.engine.read(vol, ino, 0, out.room(LINK_MAX)?);
                out.filled(target.map_err(errno)?);
                Ok(())
            }
            Op::Symlink { name, target } => {
                out.put(&self.create(header, name, false, (libc::S_IFLNK | 0o777, 0), target)?)
            }
            Op::Mknod { args, name } => {
                let kind = args.mode & libc::S_IFMT;
                let special = kind | args.mode & !args.umask & PERM_MASK;
                let node = match kind {
                    libc::S_IFREG => (regular(args.mode, args.umask), 0),
                    libc::S_IFCHR | libc::S_IFBLK => (special, args.rdev),
                    _ if SPECIAL.contains(&kind) => (special, 0),
                    _ => return Err(libc::EPERM),
                };
                out.put(&self.create(header, name, false, node, &[])?)
            }
            Op::Mkdir { args, name } => {
                let mode = libc::S_IFDIR | args.mode & !args.umask & PERM_MASK;
                out.put(&self.create(header, name, true, (mode, 0), &[])?)
            }
            Op::Unlink { name } => self.remove(id, name, false),
            Op::Rmdir { name } => self.remove(id, name, true),
            Op::Rename {
                args,
                name,
                newname,
            } => self.rename(id, name, args.newdir, newname, args.flags),
            Op::Link { target, name } => out.put(&self.link(header, target, name)?),
            // ENOSYS: kernel stops sending open and release
            Op::Open(_) if !self.engine.shared() => Err(libc::ENOSYS),
            Op::Open(_) if matches!(self.key(id)?, Key::Intake { .. }) => {
                out.put(&OpenOut::default())
            }
            Op::Open(args) => {
                let writes = args.flags as i32 & libc::O_ACCMODE != libc::O_RDONLY;
                if writes || args.flags as i32 & libc::O_TRUNC != 0 {
                    self.changeable(&self.engine.view(), header, self.key(id)?)?;
                }
                out.put(&OpenOut {
                    fh: if writes { WRITER } else { 0 },
                    open_flags: FOPEN_KEEP_CACHE,
                    ..Default::default()
                })
            }
            Op::Release => Ok(()),
            Op::Read(args) => {
                let (vol, ino) = within(self.key(id)?)?;
                let into = out.room(args.size as usize)?;
                let len = self.engine.read(vol, ino, args.offset, into);
                out.filled(len.map_err(errno)?);
                Ok(())
            }
            Op::Write { args, data } => {
                let (vol, ino) = match self.key(id)? {
                    Key::Intake { vol } => {
                        self.take(vol, &args, data)?;
                        return out.put(&WriteOut {
                            size: data.len() as u32,
                            padding: 0,
                        });
                    }
                    key => within(key)?,
                };
                let fsetid = args.io_flags & WRITE_KILL_SUIDGID == 0;
                let cached = (args.io_flags & WRITE_CACHE != 0).then_some(id);
                let written = self.engine.with_space(cached, |state| {
                    let time = kept_time(state, vol, ino);
                    state.write(vol, ino, args.offset, data, time, fsetid)
                });
                if let Err(why) = written {
                    if cached.is_some() && why != LATER {
                        let room = self.engine.view().room();
                        self.engine.handles().refuse(id, why, room);
                        self.forget(Stale::Attr { id });
                    }
                    return Err(why);
                }
                out.put(&WriteOut {
                    size: data.len() as u32,
                    padding: 0,
                })
            }
            Op::Statfs => out.put(&self.statfs()),
            Op::Setxattr { flags, name, value } => self.setxattr(header, flags, name, Some(value)),
            Op::Removexattr { name } => self.setxattr(header, 0, name, None),
            Op::Getxattr { size, name } => {
                let state = self.engine.view();
                let found = self.xattrs(&state, id)?.and_then(|xattrs| xattrs.get(name));
                sized(out, size, found.ok_or(libc::ENODATA)?)
            }
            Op::Listxattr { size } => {
                let state = self.engine.view();
                let names = (self.xattrs(&state, id)?.into_iter())
                    .flat_map(Xattrs::iter)
                    .flat_map(|(name, _)| [name, &[0]])
                    .flatten();
                sized(out, size, &names.copied().collect::<Vec<u8>>())
            }
            Op::Fsync | Op::Fsyncdir => {
                let key = self.engine.handles().key(id);
                if let Some(Key::Intake { vol }) = key {
                    self.finish(vol)?;
                }
                self.engine.fsync().map_err(errno)
            }
            // whatever the durability: somebody asked for this one
            Op::Syncfs => self.engine.commit().map_err(errno),
            Op::Destroy => self.engine.rest().map_err(errno),
            Op::Fallocate(range) => self.fallocate(header, &range),
            // ENOSYS: kernel stops asking, checks listings by mtime
            Op::Opendir | Op::Releasedir(_) => Err(libc::ENOSYS),
            Op::Readdir { args, plus } => self.readdir(self.key(id)?, &args, plus, out),
            Op::Ioctl { cmd, data, .. } => self.control(header, cmd, data, out),
            Op::Create { args, name } => {
                out.put(&self.create(
                    header,
                    name,
                    false,
                    (regular(args.mode, args.umask), 0),
                    &[],
                )?)?;
                let writes = args.flags as i32 & libc::O_ACCMODE != libc::O_RDONLY;
                out.put(&OpenOut {
                    fh: if writes { WRITER } else { 0 },
                    open_flags: FOPEN_KEEP_CACHE,
                    ..Default::default()
                })
            }
            Op::Other => Err(libc::ENOSYS),
        }
    }
}
