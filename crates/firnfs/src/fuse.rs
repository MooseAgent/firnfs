//! FUSE requests in, core operations out.

use crate::attr::{attr, errno, kind, nanos, now, PERM_MASK};
use crate::engine::{link, Engine, State};
use firn_core::model::{Ino, Meta, Op, NAME_MAX, ROOT};
use firn_core::tree::{Body, Node};
use fuser::{
    Errno, FileAttr, FileHandle, FileType, Filesystem, FopenFlags, Generation, INodeNo,
    KernelConfig, LockOwner, OpenFlags, Owner, RenameFlags, ReplyAttr, ReplyCreate, ReplyData,
    ReplyDirectory, ReplyEmpty, ReplyEntry, ReplyOpen, ReplyStatfs, ReplyWrite, Request, TimeOrNow,
    WriteFlags,
};
use std::collections::HashMap;
use std::ffi::OsStr;
use std::io;
use std::os::unix::ffi::OsStrExt;
use std::path::Path;
use std::sync::{Arc, Mutex};
use std::time::{Duration, SystemTime};

/// This process is the only writer, so the kernel may cache for as long as
/// it likes.
const TTL: Duration = Duration::from_secs(3600);

const GENERATION: Generation = Generation(0);

struct Listed {
    ino: Ino,
    kind: FileType,
    name: Vec<u8>,
}

pub struct Mount {
    engine: Arc<Engine>,
    /// Directory listings, snapshotted at `opendir` so paging through one is
    /// stable under concurrent changes.
    listings: Mutex<HashMap<u64, Arc<[Listed]>>>,
    next_handle: Mutex<u64>,
}

impl Mount {
    pub fn new(engine: Arc<Engine>) -> Mount {
        Mount {
            engine,
            listings: Mutex::default(),
            next_handle: Mutex::new(1),
        }
    }

    fn create_node(
        &self,
        parent: INodeNo,
        name: &OsStr,
        dir: bool,
        mode: u32,
        owner: Owner,
        content: &[u8],
    ) -> Result<FileAttr, Errno> {
        let name = checked(name)?;
        let mut state = self.engine.lock();
        let ino = state.alloc_ino();
        let meta = Meta {
            mode,
            uid: owner.uid,
            gid: owner.gid,
            mtime: now(),
        };
        state
            .mutate(Op::Create {
                at: link(parent.0, name),
                ino,
                dir,
                meta,
            })
            .map_err(errno)?;
        if !content.is_empty() {
            let write = Op::Write {
                ino,
                off: 0,
                data: content.to_vec(),
                mtime: meta.mtime,
            };
            state.mutate(write).map_err(errno)?;
        }
        state.remember(ino);
        entry(&state, ino)
    }

    fn remove(&self, parent: INodeNo, name: &OsStr, dir: bool) -> Result<(), Errno> {
        let name = checked(name)?;
        let mut state = self.engine.lock();
        let child = child(&state, parent.0, name)?;
        let is_dir = state
            .node(child)
            .is_some_and(|node| matches!(node.body, Body::Dir(_)));
        match (dir, is_dir) {
            (true, false) => return Err(Errno::ENOTDIR),
            (false, true) => return Err(Errno::EISDIR),
            _ => {}
        }
        state
            .mutate(Op::Unlink {
                at: link(parent.0, name),
            })
            .map_err(errno)?;
        state.reap_if_unreferenced(child);
        Ok(())
    }

    fn list(&self, ino: Ino) -> Result<Arc<[Listed]>, Errno> {
        let state = self.engine.lock();
        let node = state.node(ino).ok_or(Errno::ENOENT)?;
        let Body::Dir(names) = &node.body else {
            return Err(Errno::ENOTDIR);
        };
        let parent = node.link.as_ref().map_or(ROOT, |link| link.dir);
        let dots = [(&b"."[..], ino), (&b".."[..], parent)];
        let listed = dots
            .into_iter()
            .chain(names.iter())
            .filter_map(|(name, ino)| {
                Some(Listed {
                    ino,
                    kind: kind(state.node(ino)?),
                    name: name.to_vec(),
                })
            });
        Ok(listed.collect())
    }
}

fn checked(name: &OsStr) -> Result<&[u8], Errno> {
    let name = name.as_bytes();
    if name.len() > NAME_MAX {
        return Err(Errno::ENAMETOOLONG);
    }
    Ok(name)
}

fn child(state: &State, dir: Ino, name: &[u8]) -> Result<Ino, Errno> {
    match &state.node(dir).ok_or(Errno::ENOENT)?.body {
        Body::Dir(names) => names.get(name).ok_or(Errno::ENOENT),
        Body::File(_) => Err(Errno::ENOTDIR),
    }
}

fn entry(state: &State, ino: Ino) -> Result<FileAttr, Errno> {
    state
        .node(ino)
        .map(|node| attr(ino, node))
        .ok_or(Errno::ENOENT)
}

fn file(node: &Node) -> Result<&[u8], Errno> {
    match &node.body {
        Body::File(data) => Ok(data),
        Body::Dir(_) => Err(Errno::EISDIR),
    }
}

fn reply_entry(reply: ReplyEntry, result: Result<FileAttr, Errno>) {
    match result {
        Ok(attr) => reply.entry(&TTL, &attr, GENERATION),
        Err(e) => reply.error(e),
    }
}

fn reply_attr(reply: ReplyAttr, result: Result<FileAttr, Errno>) {
    match result {
        Ok(attr) => reply.attr(&TTL, &attr),
        Err(e) => reply.error(e),
    }
}

fn reply_empty(reply: ReplyEmpty, result: Result<(), Errno>) {
    match result {
        Ok(()) => reply.ok(),
        Err(e) => reply.error(e),
    }
}

impl Filesystem for Mount {
    fn init(&mut self, _req: &Request, _config: &mut KernelConfig) -> io::Result<()> {
        Ok(())
    }

    fn destroy(&mut self) {
        // Nowhere to report failure; the next mount recovers the last commit.
        let _ = self.engine.commit();
    }

    fn lookup(&self, _req: &Request, parent: INodeNo, name: &OsStr, reply: ReplyEntry) {
        let mut state = self.engine.lock();
        let found = checked(name)
            .and_then(|name| child(&state, parent.0, name))
            .and_then(|ino| {
                state.remember(ino);
                entry(&state, ino)
            });
        reply_entry(reply, found);
    }

    fn forget(&self, _req: &Request, ino: INodeNo, nlookup: u64) {
        self.engine.lock().forget(ino.0, nlookup);
    }

    fn getattr(&self, _req: &Request, ino: INodeNo, _fh: Option<FileHandle>, reply: ReplyAttr) {
        reply_attr(reply, entry(&self.engine.lock(), ino.0));
    }

    fn setattr(
        &self,
        _req: &Request,
        ino: INodeNo,
        mode: Option<u32>,
        uid: Option<u32>,
        gid: Option<u32>,
        size: Option<u64>,
        _atime: Option<TimeOrNow>,
        mtime: Option<TimeOrNow>,
        _ctime: Option<SystemTime>,
        _fh: Option<FileHandle>,
        _crtime: Option<SystemTime>,
        _chgtime: Option<SystemTime>,
        _bkuptime: Option<SystemTime>,
        _flags: Option<fuser::BsdFileFlags>,
        _kill_suid_gid: bool,
        reply: ReplyAttr,
    ) {
        let ino = ino.0;
        let mut state = self.engine.lock();
        let result = (|| {
            if let Some(len) = size {
                state
                    .mutate(Op::Truncate {
                        ino,
                        len,
                        mtime: now(),
                    })
                    .map_err(errno)?;
            }
            let old = state.node(ino).ok_or(Errno::ENOENT)?.meta;
            let meta = Meta {
                mode: mode.map_or(old.mode, |mode| old.mode & !PERM_MASK | mode & PERM_MASK),
                uid: uid.unwrap_or(old.uid),
                gid: gid.unwrap_or(old.gid),
                mtime: match mtime {
                    Some(TimeOrNow::SpecificTime(time)) => nanos(time),
                    Some(TimeOrNow::Now) => now(),
                    None => old.mtime,
                },
            };
            if meta != old {
                state.mutate(Op::SetMeta { ino, meta }).map_err(errno)?;
            }
            entry(&state, ino)
        })();
        reply_attr(reply, result);
    }

    fn readlink(&self, _req: &Request, ino: INodeNo, reply: ReplyData) {
        let state = self.engine.lock();
        match state.node(ino.0).ok_or(Errno::ENOENT).and_then(file) {
            Ok(target) => reply.data(target),
            Err(e) => reply.error(e),
        }
    }

    fn mknod(
        &self,
        _req: &Request,
        parent: INodeNo,
        name: &OsStr,
        mode: u32,
        umask: u32,
        _rdev: u32,
        owner: Owner,
        reply: ReplyEntry,
    ) {
        if mode & libc::S_IFMT != libc::S_IFREG {
            return reply.error(Errno::EPERM);
        }
        let mode = libc::S_IFREG | mode & !umask & PERM_MASK;
        reply_entry(
            reply,
            self.create_node(parent, name, false, mode, owner, &[]),
        );
    }

    fn mkdir(
        &self,
        _req: &Request,
        parent: INodeNo,
        name: &OsStr,
        mode: u32,
        umask: u32,
        owner: Owner,
        reply: ReplyEntry,
    ) {
        let mode = libc::S_IFDIR | mode & !umask & PERM_MASK;
        reply_entry(
            reply,
            self.create_node(parent, name, true, mode, owner, &[]),
        );
    }

    fn unlink(&self, _req: &Request, parent: INodeNo, name: &OsStr, reply: ReplyEmpty) {
        reply_empty(reply, self.remove(parent, name, false));
    }

    fn rmdir(&self, _req: &Request, parent: INodeNo, name: &OsStr, reply: ReplyEmpty) {
        reply_empty(reply, self.remove(parent, name, true));
    }

    fn symlink(
        &self,
        _req: &Request,
        parent: INodeNo,
        link_name: &OsStr,
        target: &Path,
        owner: Owner,
        reply: ReplyEntry,
    ) {
        let mode = libc::S_IFLNK | 0o777;
        let target = target.as_os_str().as_bytes();
        reply_entry(
            reply,
            self.create_node(parent, link_name, false, mode, owner, target),
        );
    }

    fn rename(
        &self,
        _req: &Request,
        parent: INodeNo,
        name: &OsStr,
        newparent: INodeNo,
        newname: &OsStr,
        flags: RenameFlags,
        _owner: Option<Owner>,
        reply: ReplyEmpty,
    ) {
        let mut state = self.engine.lock();
        let result = (|| {
            let (name, newname) = (checked(name)?, checked(newname)?);
            let replaced = child(&state, newparent.0, newname).ok();
            if !(flags - RenameFlags::RENAME_NOREPLACE).is_empty() {
                return Err(Errno::EINVAL);
            }
            if flags.contains(RenameFlags::RENAME_NOREPLACE) && replaced.is_some() {
                return Err(Errno::EEXIST);
            }
            let (from, to) = (link(parent.0, name), link(newparent.0, newname));
            state.mutate(Op::Rename { from, to }).map_err(errno)?;
            if let Some(replaced) = replaced {
                state.reap_if_unreferenced(replaced);
            }
            Ok(())
        })();
        reply_empty(reply, result);
    }

    fn open(
        &self,
        _req: &Request,
        _ino: INodeNo,
        _flags: OpenFlags,
        _kill_suid_gid: bool,
        reply: ReplyOpen,
    ) {
        reply.opened(FileHandle(0), FopenFlags::FOPEN_KEEP_CACHE);
    }

    fn read(
        &self,
        _req: &Request,
        ino: INodeNo,
        _fh: FileHandle,
        offset: u64,
        size: u32,
        _flags: OpenFlags,
        _lock_owner: Option<LockOwner>,
        reply: ReplyData,
    ) {
        let state = self.engine.lock();
        match state.node(ino.0).ok_or(Errno::ENOENT).and_then(file) {
            Ok(data) => {
                let start = data.len().min(offset as usize);
                let end = data.len().min(start + size as usize);
                reply.data(&data[start..end]);
            }
            Err(e) => reply.error(e),
        }
    }

    fn write(
        &self,
        _req: &Request,
        ino: INodeNo,
        _fh: FileHandle,
        offset: u64,
        data: &[u8],
        _write_flags: WriteFlags,
        _flags: OpenFlags,
        _lock_owner: Option<LockOwner>,
        reply: ReplyWrite,
    ) {
        let write = Op::Write {
            ino: ino.0,
            off: offset,
            data: data.to_vec(),
            mtime: now(),
        };
        match self.engine.lock().mutate(write) {
            Ok(()) => reply.written(data.len() as u32),
            Err(e) => reply.error(errno(e)),
        }
    }

    fn flush(
        &self,
        _req: &Request,
        _ino: INodeNo,
        _fh: FileHandle,
        _lock_owner: LockOwner,
        reply: ReplyEmpty,
    ) {
        reply.ok();
    }

    fn fsync(
        &self,
        _req: &Request,
        _ino: INodeNo,
        _fh: FileHandle,
        _datasync: bool,
        reply: ReplyEmpty,
    ) {
        reply_empty(reply, self.engine.fsync().map_err(errno));
    }

    fn opendir(&self, _req: &Request, ino: INodeNo, _flags: OpenFlags, reply: ReplyOpen) {
        match self.list(ino.0) {
            Ok(listing) => {
                let mut next = self.next_handle.lock().unwrap();
                let handle = *next;
                *next += 1;
                self.listings.lock().unwrap().insert(handle, listing);
                reply.opened(FileHandle(handle), FopenFlags::empty());
            }
            Err(e) => reply.error(e),
        }
    }

    fn readdir(
        &self,
        _req: &Request,
        ino: INodeNo,
        fh: FileHandle,
        offset: u64,
        mut reply: ReplyDirectory,
    ) {
        // Offset zero is a rewind, which must see the directory as it is now.
        let listing = if offset == 0 {
            match self.list(ino.0) {
                Ok(listing) => {
                    self.listings.lock().unwrap().insert(fh.0, listing.clone());
                    listing
                }
                Err(e) => return reply.error(e),
            }
        } else {
            match self.listings.lock().unwrap().get(&fh.0) {
                Some(listing) => listing.clone(),
                None => return reply.error(Errno::EBADF),
            }
        };
        for (index, listed) in listing.iter().enumerate().skip(offset as usize) {
            let name = OsStr::from_bytes(&listed.name);
            if reply.add(INodeNo(listed.ino), index as u64 + 1, listed.kind, name) {
                break;
            }
        }
        reply.ok();
    }

    fn releasedir(
        &self,
        _req: &Request,
        _ino: INodeNo,
        fh: FileHandle,
        _flags: OpenFlags,
        reply: ReplyEmpty,
    ) {
        self.listings.lock().unwrap().remove(&fh.0);
        reply.ok();
    }

    fn fsyncdir(
        &self,
        _req: &Request,
        _ino: INodeNo,
        _fh: FileHandle,
        _datasync: bool,
        reply: ReplyEmpty,
    ) {
        reply_empty(reply, self.engine.fsync().map_err(errno));
    }

    fn statfs(&self, _req: &Request, _ino: INodeNo, reply: ReplyStatfs) {
        const BLOCK: u64 = 4096;
        let state = self.engine.lock();
        let store = state.store();
        let used = store.committed() + store.queued() as u64;
        let free = store.capacity().saturating_sub(used) / BLOCK;
        let files = store.fs().nodes().len() as u64;
        reply.statfs(
            store.capacity() / BLOCK,
            free,
            free,
            files,
            u64::MAX - files,
            BLOCK as u32,
            NAME_MAX as u32,
            BLOCK as u32,
        );
    }

    fn create(
        &self,
        _req: &Request,
        parent: INodeNo,
        name: &OsStr,
        mode: u32,
        umask: u32,
        _flags: i32,
        _kill_suid_gid: bool,
        owner: Owner,
        reply: ReplyCreate,
    ) {
        let mode = libc::S_IFREG | mode & !umask & PERM_MASK;
        match self.create_node(parent, name, false, mode, owner, &[]) {
            Ok(attr) => reply.created(
                &TTL,
                &attr,
                GENERATION,
                FileHandle(0),
                FopenFlags::FOPEN_KEEP_CACHE,
            ),
            Err(e) => reply.error(e),
        }
    }
}
