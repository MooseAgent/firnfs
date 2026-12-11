//! FUSE requests in, core operations out.

use crate::attr::{attr, errno, file_type, nanos, now, top_attr, PERM_MASK, SPECIAL, TOP_INO};
use crate::control;
use crate::engine::{link, Engine, State};
use crate::handles::Key;
use crate::tally::Tally;
use firn_core::model::{Edit, Error, Ino, Meta, Vol, BLOCK, NAME_MAX, ROOT, XATTR_MAX};
use firn_core::store::StoreError;
use firn_core::tree::{Body, Xattrs};
use firn_fuse::abi::ROOT_ID;
use firn_fuse::abi::{
    AttrOut, EntryOut, FallocateIn, GetxattrIn, InHeader, IoctlOut, OpenOut, SetattrIn, StatfsOut,
    WriteOut, FATTR_CTIME, FATTR_GID, FATTR_KILL_SUIDGID, FATTR_MODE, FATTR_MTIME, FATTR_MTIME_NOW,
    FATTR_SIZE, FATTR_UID, FOPEN_CACHE_DIR, FOPEN_KEEP_CACHE, WRITE_KILL_SUIDGID,
};
use firn_fuse::{forgets, Errno, Kernel, Op, Out, Serve};
use std::collections::HashMap;
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::mpsc::{channel, Sender};
use std::sync::{Arc, Mutex, OnceLock};
use std::thread;
use std::time::Duration;

/// Seconds the kernel may cache an entry or its attributes. Inside a
/// volume this process is the only writer, so any length is safe.
const TTL: u64 = 3600;

struct Listed {
    ino: Ino,
    file_type: u32,
    name: Vec<u8>,
}

pub struct Mount {
    engine: Arc<Engine>,
    /// Directory listings, snapshotted at `opendir` so paging through one is
    /// stable under concurrent changes.
    listings: Mutex<HashMap<u64, Arc<[Listed]>>>,
    next_handle: AtomicU64,
    /// Names the kernel is to forget, as directory id and name. Sent
    /// from a thread of its own: the kernel may make the sender wait for
    /// the very request that found the name stale.
    stale: OnceLock<Mutex<Sender<(u64, Vec<u8>)>>>,
    tally: Tally,
}

/// The longest list of attribute names the kernel takes.
const XATTR_LIST_MAX: usize = 1 << 16;

/// Answers a request for an attribute or for the list of names: with
/// `size` zero by how long the answer is, otherwise by the answer, if
/// `size` has room for it.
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

/// A volume's name as the top directory lists it.
fn vol_named(name: &[u8]) -> Option<Vol> {
    let text = std::str::from_utf8(name).ok()?;
    let vol: Vol = text.parse().ok()?;
    (vol.to_string() == text).then_some(vol)
}

/// Word `at` of an ioctl's argument.
fn word(data: &[u8], at: usize) -> Result<u64, Errno> {
    let bytes = data.get(8 * at..8 * at + 8).ok_or(libc::EINVAL)?;
    Ok(u64::from_ne_bytes(
        bytes.try_into().map_err(|_| libc::EINVAL)?,
    ))
}

/// The volume and inode a request for anything but the top directory is
/// about.
fn within(key: Key) -> Result<(Vol, Ino), Errno> {
    match key {
        Key::Top => Err(libc::EPERM),
        Key::Node { vol, ino } => Ok((vol, ino)),
    }
}

fn attr_of(state: &State, key: Key) -> Result<firn_fuse::abi::Attr, Errno> {
    match key {
        Key::Top => Ok(top_attr()),
        Key::Node { vol, ino } => Ok(attr(ino, state.node(vol, ino).ok_or(libc::ESTALE)?)),
    }
}

fn attr_out(state: &State, key: Key) -> Result<AttrOut, Errno> {
    Ok(AttrOut {
        attr_valid: TTL,
        attr: attr_of(state, key)?,
        ..Default::default()
    })
}

impl Mount {
    pub fn new(engine: Arc<Engine>) -> Mount {
        Mount {
            engine,
            listings: Mutex::default(),
            next_handle: AtomicU64::new(1),
            stale: OnceLock::new(),
            tally: Tally::default(),
        }
    }

    fn listings(&self) -> std::sync::MutexGuard<'_, HashMap<u64, Arc<[Listed]>>> {
        self.listings
            .lock()
            .unwrap_or_else(|poisoned| poisoned.into_inner())
    }

    fn key(&self, id: u64) -> Result<Key, Errno> {
        self.engine.handles().key(id).ok_or(libc::ESTALE)
    }

    /// The reply that names `key`, with one more lookup held on it, good
    /// for `ttl` seconds.
    fn entry(&self, state: &State, key: Key, ttl: u64) -> Result<EntryOut, Errno> {
        let attr = attr_of(state, key)?;
        Ok(EntryOut {
            nodeid: self.engine.handles().remember(key),
            entry_valid: ttl,
            attr_valid: TTL,
            attr,
            ..Default::default()
        })
    }

    fn lookup(&self, header: &InHeader, name: &[u8]) -> Result<EntryOut, Errno> {
        let (vol, dir) = match self.key(header.nodeid)? {
            Key::Top => {
                let state = self.engine.view();
                let vol = vol_named(name).ok_or(libc::ENOENT)?;
                let key = self.engine.key(&state, vol, ROOT).ok_or(libc::ENOENT)?;
                // Volumes come and go without the kernel knowing, so it
                // asks each time it walks through one's name. A container
                // starts its walks below that name and does not pay.
                return self.entry(&state, key, 0);
            }
            Key::Node { vol, ino } => (vol, ino),
        };
        let name = checked(name)?;
        let state = self.engine.view();
        let found = match state.store().lookup(vol, dir, name) {
            Ok(found) => found,
            // A miss in a directory that exists. The kernel caches it.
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
            // A walk ends at the first thing that is neither a directory
            // nor a symlink. If that is not the file the caller was
            // turned away from, that file needs nothing.
            let last = (state.node(vol, found)).is_some_and(|node| {
                file_type(node) != libc::S_IFDIR && file_type(node) != libc::S_IFLNK
            });
            if pending.is_some() && last {
                self.engine.handles().broke(header.pid, false);
            }
            return self.entry(&state, key, TTL);
        }
        // A change to this file was just turned away because another
        // volume owns it. The caller has come back by name, so the volume
        // to change is known: make the file this volume's own, which gives
        // it a key of its own. Its blocks stay shared.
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

    fn forget_name(&self, dir: u64, name: &[u8]) {
        if let Some(stale) = self.stale.get() {
            let stale = stale
                .lock()
                .unwrap_or_else(|poisoned| poisoned.into_inner());
            // Nobody listens once the filesystem is unmounted.
            let _ = stale.send((dir, name.to_vec()));
        }
    }

    /// Call after an edit to file `ino` of `vol` that the kernel knew as
    /// `before`. If the edit made the file the volume's own, the kernel
    /// still holds the old inode under each of the file's names, and
    /// would go on reading the shared file through them. Makes it look
    /// them up again, all but `fresh`, which the caller's reply renews.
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

    /// `Ok` if a file named `key` may change. A file a sealed volume owns
    /// may not: see `Handles::stale`.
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
        // A set-group-ID directory gives what is made in it its group, and
        // a directory made in it the bit.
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
        };
        let create = Edit::Create {
            at: at.clone(),
            ino,
            dir,
            meta,
        };
        state.edit(vol, create).map_err(errno)?;
        if let Err(e) = state.write(vol, ino, 0, content, meta.mtime, true) {
            // A symlink without its target must not stay behind.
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

    /// One more name for a file. The request names the file by an id
    /// that may be shared between forks, and the directory says which
    /// fork is meant.
    fn link(&self, header: &InHeader, target: u64, name: &[u8]) -> Result<EntryOut, Errno> {
        let (vol, parent) = within(self.key(header.nodeid)?)?;
        let name = checked(name)?;
        let (_, ino) = within(self.key(target)?)?;
        let mut state = self.engine.lock();
        let before = self.engine.key(&state, vol, ino);
        if before != Some(self.key(target)?) {
            return Err(libc::EXDEV);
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
        self.changeable(&state, header, key)?;
        let (vol, ino) = within(key)?;
        let time = now();
        if has(FATTR_SIZE) {
            let fsetid = !has(FATTR_KILL_SUIDGID);
            (state.truncate(vol, ino, set.size, time, fsetid)).map_err(errno)?;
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
            // The kernel names a time of change only when it keeps the
            // times itself, under its writeback cache.
            ctime: match has(FATTR_CTIME) {
                true => nanos(set.ctime, set.ctimensec),
                false => time,
            },
            ..old
        };
        if has(FATTR_MODE | FATTR_UID | FATTR_GID | FATTR_MTIME | FATTR_CTIME) {
            let set = Edit::SetMeta { ino, meta };
            state.edit(vol, set).map_err(errno)?;
        }
        attr_out(&state, key)
    }

    /// Makes sure a file reaches to the end of a range. Nothing is set
    /// aside for it: blocks are found when they are written, as for any
    /// write. The request does not say whether its caller may keep set-id
    /// bits, so it is taken for one who may not.
    fn fallocate(&self, header: &InHeader, range: &FallocateIn) -> Result<(), Errno> {
        let end = (range.offset.checked_add(range.length)).ok_or(libc::EFBIG)?;
        let key = self.key(header.nodeid)?;
        let mut state = self.engine.lock();
        self.changeable(&state, header, key)?;
        let (vol, ino) = within(key)?;
        let Body::File(file) = &state.node(vol, ino).ok_or(libc::ENOENT)?.body else {
            return Err(libc::EISDIR);
        };
        match range.mode as i32 {
            0 if end > file.len() => state.truncate(vol, ino, end, now(), false).map_err(errno),
            0 | libc::FALLOC_FL_KEEP_SIZE => Ok(()),
            _ => Err(libc::EOPNOTSUPP),
        }
    }

    /// The extended attributes of the node `id` names. The directory of
    /// volumes has none.
    fn xattrs<'a>(&self, state: &'a State, id: u64) -> Result<Option<&'a Xattrs>, Errno> {
        let Key::Node { vol, ino } = self.key(id)? else {
            return Ok(None);
        };
        let node = state.node(vol, ino).ok_or(libc::ENOENT)?;
        Ok(Some(&node.xattrs))
    }

    /// Sets an extended attribute, or with no `value` removes it.
    fn setxattr(
        &self,
        header: &InHeader,
        flags: u32,
        name: &[u8],
        value: Option<&[u8]>,
    ) -> Result<(), Errno> {
        // Access control lists would be stored and not enforced.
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
        // The kernel takes no list of names longer than this.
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

    fn list(&self, key: Key) -> Result<Arc<[Listed]>, Errno> {
        let state = self.engine.view();
        let dir = |ino, name: &[u8]| Listed {
            ino,
            file_type: libc::S_IFDIR,
            name: name.to_vec(),
        };
        let (vol, ino) = match key {
            Key::Top => {
                let dots = [dir(TOP_INO, b"."), dir(TOP_INO, b"..")];
                let vols = (state.store().vols().iter())
                    .map(|(vol, _)| dir(ROOT, vol.to_string().as_bytes()));
                return Ok(dots.into_iter().chain(vols).collect());
            }
            Key::Node { vol, ino } => (vol, ino),
        };
        let node = state.node(vol, ino).ok_or(libc::ENOENT)?;
        let Body::Dir(names) = &node.body else {
            return Err(libc::ENOTDIR);
        };
        let parent = match node.links.first() {
            Some(link) => link.dir,
            None if ino == ROOT => TOP_INO,
            None => ino,
        };
        let dots = [dir(ino, b"."), dir(parent, b"..")];
        let listed = names.iter().filter_map(|(name, ino)| {
            Some(Listed {
                ino,
                file_type: file_type(state.node(vol, ino)?),
                name: name.to_vec(),
            })
        });
        Ok(dots.into_iter().chain(listed).collect())
    }

    fn readdir(
        &self,
        key: Key,
        handle: u64,
        offset: u64,
        size: u32,
        out: &mut Out<'_>,
    ) -> Result<(), Errno> {
        // Offset zero is a rewind, which must see the directory as it is now.
        let listing = if offset == 0 {
            let listing = self.list(key)?;
            self.listings().insert(handle, listing.clone());
            listing
        } else {
            self.listings().get(&handle).cloned().ok_or(libc::EBADF)?
        };
        for (index, listed) in listing.iter().enumerate().skip(offset as usize) {
            let kind = listed.file_type >> 12;
            if !out.dirent(
                size as usize,
                listed.ino,
                index as u64 + 1,
                kind,
                &listed.name,
            ) {
                break;
            }
        }
        Ok(())
    }

    fn statfs(&self) -> StatfsOut {
        let state = self.engine.view();
        let store = state.store();
        let free = store.free_blocks();
        let files = (store.vols().iter())
            .map(|(_, volume)| volume.fs.nodes().len() as u64)
            .sum();
        StatfsOut {
            blocks: store.data_blocks(),
            bfree: free,
            bavail: free,
            files,
            ffree: u64::MAX - files,
            bsize: BLOCK as u32,
            namelen: NAME_MAX as u32,
            frsize: BLOCK as u32,
            ..Default::default()
        }
    }

    /// A request of `control`, asked of the top directory by whoever runs
    /// the filesystem or by root. A change is durable when it returns, as
    /// `fsync` is.
    fn control(
        &self,
        header: &InHeader,
        cmd: u32,
        data: &[u8],
        out: &mut Out<'_>,
    ) -> Result<(), Errno> {
        if self.key(header.nodeid)? != Key::Top {
            return Err(libc::ENOTTY);
        }
        // SAFETY: cannot fail.
        if header.uid != 0 && header.uid != unsafe { libc::geteuid() } {
            return Err(libc::EPERM);
        }
        let vol = || word(data, 0);
        let answer: Vec<u64> = match cmd {
            control::FORK => {
                let wanted = Some(word(data, 1)?).filter(|wanted| *wanted != 0);
                let made = self.engine.lock().fork(vol()?, wanted).map_err(errno)?;
                vec![vol()?, made]
            }
            control::SEAL => {
                self.engine.lock().seal(vol()?).map_err(errno)?;
                vec![]
            }
            control::DROP => {
                self.engine.lock().discard(vol()?).map_err(errno)?;
                vec![]
            }
            control::USAGE => {
                let used = self.engine.view().usage(vol()?);
                let (nodes, blocks) = used.ok_or(libc::ENOENT)?;
                vec![nodes, blocks * BLOCK]
            }
            control::STATS => self.tally.counts().as_flattened().to_vec(),
            _ => return Err(libc::ENOTTY),
        };
        if matches!(cmd, control::FORK | control::SEAL | control::DROP) {
            self.engine.fsync().map_err(errno)?;
        }
        if cmd == control::DROP {
            // The kernel still has the volume's name and all it looked up
            // below it. Nothing behind them answers any more.
            self.forget_name(ROOT_ID, vol()?.to_string().as_bytes());
        }
        out.put(&IoctlOut::default())?;
        (answer.iter()).try_for_each(|word| out.bytes(&word.to_ne_bytes()))
    }
}

impl Serve for Mount {
    fn attach(&self, kernel: Kernel) {
        let (stale, names) = channel::<(u64, Vec<u8>)>();
        if self.stale.set(Mutex::new(stale)).is_ok() {
            thread::spawn(move || {
                for (dir, name) in names {
                    // A failure leaves the name to go stale by itself.
                    let _ = kernel.forget_name(dir, &name);
                }
            });
        }
    }

    fn served(&self, opcode: u32, took: Duration) {
        self.tally.add(opcode, took);
    }

    fn serve(&self, header: &InHeader, op: Op<'_>, out: &mut Out<'_>) -> Result<(), Errno> {
        let id = header.nodeid;
        let regular = |mode: u32, umask: u32| libc::S_IFREG | mode & !umask & PERM_MASK;
        match op {
            Op::Lookup { name } => out.put(&self.lookup(header, name)?),
            Op::Forget { nlookup } => {
                self.engine.forget(id, nlookup);
                Ok(())
            }
            Op::BatchForget { items } => {
                forgets(items).for_each(|one| self.engine.forget(one.nodeid, one.nlookup));
                Ok(())
            }
            Op::Getattr => out.put(&attr_out(&self.engine.view(), self.key(id)?)?),
            Op::Setattr(set) => out.put(&self.setattr(header, &set)?),
            Op::Readlink => {
                let (vol, ino) = within(self.key(id)?)?;
                let target = self.engine.view().read(vol, ino, 0, usize::MAX);
                out.bytes(&target.map_err(errno)?)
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
            // Without sharing no open needs an answer. The kernel stops
            // sending open and release once open is refused this way, and
            // keeps its page cache across opens.
            Op::Open(_) if !self.engine.shared() => Err(libc::ENOSYS),
            Op::Open(args) => {
                let reads = args.flags as i32 & libc::O_ACCMODE == libc::O_RDONLY;
                if !reads || args.flags as i32 & libc::O_TRUNC != 0 {
                    self.changeable(&self.engine.view(), header, self.key(id)?)?;
                }
                out.put(&OpenOut {
                    open_flags: FOPEN_KEEP_CACHE,
                    ..Default::default()
                })
            }
            Op::Release => Ok(()),
            Op::Read(args) => {
                let (vol, ino) = within(self.key(id)?)?;
                let state = self.engine.view();
                let data = state.read(vol, ino, args.offset, args.size as usize);
                out.bytes(&data.map_err(errno)?)
            }
            Op::Write { args, data } => {
                let (vol, ino) = within(self.key(id)?)?;
                let mut state = self.engine.lock();
                let fsetid = args.io_flags & WRITE_KILL_SUIDGID == 0;
                (state.write(vol, ino, args.offset, data, now(), fsetid)).map_err(errno)?;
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
            Op::Fsync | Op::Fsyncdir => self.engine.fsync().map_err(errno),
            Op::Fallocate(range) => self.fallocate(header, &range),
            Op::Opendir => {
                let key = self.key(id)?;
                let fh = self.next_handle.fetch_add(1, Ordering::Relaxed);
                self.listings().insert(fh, self.list(key)?);
                // A directory in a volume changes only through requests
                // for it, which the kernel knows of, so it may keep the
                // listing. Volumes come and go without it knowing.
                let open_flags = match key {
                    Key::Top => 0,
                    Key::Node { .. } => FOPEN_CACHE_DIR | FOPEN_KEEP_CACHE,
                };
                out.put(&OpenOut {
                    fh,
                    open_flags,
                    ..Default::default()
                })
            }
            Op::Readdir(args) => self.readdir(self.key(id)?, args.fh, args.offset, args.size, out),
            Op::Releasedir(args) => {
                self.listings().remove(&args.fh);
                Ok(())
            }
            Op::Ioctl { cmd, data, .. } => self.control(header, cmd, data, out),
            Op::Create { args, name } => {
                out.put(&self.create(
                    header,
                    name,
                    false,
                    (regular(args.mode, args.umask), 0),
                    &[],
                )?)?;
                out.put(&OpenOut {
                    open_flags: FOPEN_KEEP_CACHE,
                    ..Default::default()
                })
            }
            Op::Other => Err(libc::ENOSYS),
        }
    }
}
