//! FUSE requests in, core operations out.

use crate::attr::{attr, errno, file_type, nanos, now, PERM_MASK};
use crate::engine::{link, Engine, State, HOME};
use firn_core::model::{Edit, Ino, Meta, BLOCK, NAME_MAX, ROOT};
use firn_core::tree::Body;
use firn_fuse::abi::{
    AttrOut, EntryOut, InHeader, OpenOut, SetattrIn, StatfsOut, WriteOut, FATTR_GID, FATTR_MODE,
    FATTR_MTIME, FATTR_MTIME_NOW, FATTR_SIZE, FATTR_UID, FOPEN_KEEP_CACHE,
};
use firn_fuse::{forgets, Errno, Op, Out, Serve};
use std::collections::HashMap;
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::{Arc, Mutex};

/// Seconds the kernel may cache an entry or its attributes. This process
/// is the only writer, so any length is safe.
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
}

fn checked(name: &[u8]) -> Result<&[u8], Errno> {
    if name.len() > NAME_MAX {
        return Err(libc::ENAMETOOLONG);
    }
    Ok(name)
}

fn child(state: &State, dir: Ino, name: &[u8]) -> Result<Ino, Errno> {
    state
        .store()
        .lookup(HOME, dir, checked(name)?)
        .map_err(errno)
}

fn entry(state: &State, ino: Ino) -> Result<EntryOut, Errno> {
    let node = state.node(ino).ok_or(libc::ENOENT)?;
    Ok(EntryOut {
        nodeid: ino,
        entry_valid: TTL,
        attr_valid: TTL,
        attr: attr(ino, node),
        ..Default::default()
    })
}

fn attr_out(state: &State, ino: Ino) -> Result<AttrOut, Errno> {
    let node = state.node(ino).ok_or(libc::ENOENT)?;
    Ok(AttrOut {
        attr_valid: TTL,
        attr: attr(ino, node),
        ..Default::default()
    })
}

impl Mount {
    pub fn new(engine: Arc<Engine>) -> Mount {
        Mount {
            engine,
            listings: Mutex::default(),
            next_handle: AtomicU64::new(1),
        }
    }

    fn listings(&self) -> std::sync::MutexGuard<'_, HashMap<u64, Arc<[Listed]>>> {
        self.listings
            .lock()
            .unwrap_or_else(|poisoned| poisoned.into_inner())
    }

    fn create(
        &self,
        header: &InHeader,
        name: &[u8],
        dir: bool,
        mode: u32,
        content: &[u8],
    ) -> Result<EntryOut, Errno> {
        let at = link(header.nodeid, checked(name)?);
        let mut state = self.engine.lock();
        let ino = state.alloc_ino();
        let meta = Meta {
            mode,
            uid: header.uid,
            gid: header.gid,
            mtime: now(),
        };
        let create = Edit::Create {
            at: at.clone(),
            ino,
            dir,
            meta,
        };
        state.mutate(create).map_err(errno)?;
        if let Err(e) = state.write(ino, 0, content, meta.mtime) {
            // A symlink without its target must not stay behind.
            let _ = state.mutate(Edit::Unlink { at });
            self.engine.reap_if_unreferenced(&mut state, ino);
            return Err(errno(e));
        }
        self.engine.remember(ino);
        entry(&state, ino)
    }

    fn remove(&self, parent: Ino, name: &[u8], dir: bool) -> Result<(), Errno> {
        let mut state = self.engine.lock();
        let child = child(&state, parent, name)?;
        let is_dir = state
            .node(child)
            .is_some_and(|node| matches!(node.body, Body::Dir(_)));
        match (dir, is_dir) {
            (true, false) => return Err(libc::ENOTDIR),
            (false, true) => return Err(libc::EISDIR),
            _ => {}
        }
        let at = link(parent, name);
        state.mutate(Edit::Unlink { at }).map_err(errno)?;
        self.engine.reap_if_unreferenced(&mut state, child);
        Ok(())
    }

    fn rename(
        &self,
        parent: Ino,
        name: &[u8],
        newparent: Ino,
        newname: &[u8],
        flags: u32,
    ) -> Result<(), Errno> {
        let (name, newname) = (checked(name)?, checked(newname)?);
        if flags & !libc::RENAME_NOREPLACE != 0 {
            return Err(libc::EINVAL);
        }
        let mut state = self.engine.lock();
        let replaced = child(&state, newparent, newname).ok();
        if flags & libc::RENAME_NOREPLACE != 0 && replaced.is_some() {
            return Err(libc::EEXIST);
        }
        let (from, to) = (link(parent, name), link(newparent, newname));
        state.mutate(Edit::Rename { from, to }).map_err(errno)?;
        if let Some(replaced) = replaced {
            self.engine.reap_if_unreferenced(&mut state, replaced);
        }
        Ok(())
    }

    fn setattr(&self, ino: Ino, set: &SetattrIn) -> Result<AttrOut, Errno> {
        let has = |bit| set.valid & bit != 0;
        let mut state = self.engine.lock();
        if has(FATTR_SIZE) {
            state.truncate(ino, set.size, now()).map_err(errno)?;
        }
        let old = state.node(ino).ok_or(libc::ENOENT)?.meta;
        let meta = Meta {
            mode: match has(FATTR_MODE) {
                true => old.mode & !PERM_MASK | set.mode & PERM_MASK,
                false => old.mode,
            },
            uid: if has(FATTR_UID) { set.uid } else { old.uid },
            gid: if has(FATTR_GID) { set.gid } else { old.gid },
            mtime: match (has(FATTR_MTIME), has(FATTR_MTIME_NOW)) {
                (true, true) => now(),
                (true, false) => nanos(set.mtime, set.mtimensec),
                (false, _) => old.mtime,
            },
        };
        if meta != old {
            let set = Edit::SetMeta { ino, meta };
            state.mutate(set).map_err(errno)?;
        }
        attr_out(&state, ino)
    }

    fn list(&self, ino: Ino) -> Result<Arc<[Listed]>, Errno> {
        let state = self.engine.view();
        let node = state.node(ino).ok_or(libc::ENOENT)?;
        let Body::Dir(names) = &node.body else {
            return Err(libc::ENOTDIR);
        };
        let parent = node.link.as_ref().map_or(ROOT, |link| link.dir);
        let dots = [(&b"."[..], ino), (&b".."[..], parent)];
        let listed = dots
            .into_iter()
            .chain(names.iter())
            .filter_map(|(name, ino)| {
                Some(Listed {
                    ino,
                    file_type: file_type(state.node(ino)?),
                    name: name.to_vec(),
                })
            });
        Ok(listed.collect())
    }

    fn readdir(
        &self,
        ino: Ino,
        handle: u64,
        offset: u64,
        size: u32,
        out: &mut Out<'_>,
    ) -> Result<(), Errno> {
        // Offset zero is a rewind, which must see the directory as it is now.
        let listing = if offset == 0 {
            let listing = self.list(ino)?;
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
        let files = (store.vols().volume(HOME)).map_or(0, |volume| volume.fs.nodes().len() as u64);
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
}

impl Serve for Mount {
    fn serve(&self, header: &InHeader, op: Op<'_>, out: &mut Out<'_>) -> Result<(), Errno> {
        let ino = header.nodeid;
        let regular = |mode: u32, umask: u32| libc::S_IFREG | mode & !umask & PERM_MASK;
        match op {
            Op::Lookup { name } => {
                let state = self.engine.view();
                let found = child(&state, ino, name)?;
                self.engine.remember(found);
                out.put(&entry(&state, found)?)
            }
            Op::Forget { nlookup } => {
                self.engine.forget(ino, nlookup);
                Ok(())
            }
            Op::BatchForget { items } => {
                forgets(items).for_each(|one| self.engine.forget(one.nodeid, one.nlookup));
                Ok(())
            }
            Op::Getattr => out.put(&attr_out(&self.engine.view(), ino)?),
            Op::Setattr(set) => out.put(&self.setattr(ino, &set)?),
            Op::Readlink => {
                let target = self.engine.view().read(ino, 0, usize::MAX);
                out.bytes(&target.map_err(errno)?)
            }
            Op::Symlink { name, target } => {
                out.put(&self.create(header, name, false, libc::S_IFLNK | 0o777, target)?)
            }
            Op::Mknod { args, name } => {
                if args.mode & libc::S_IFMT != libc::S_IFREG {
                    return Err(libc::EPERM);
                }
                out.put(&self.create(header, name, false, regular(args.mode, args.umask), &[])?)
            }
            Op::Mkdir { args, name } => {
                let mode = libc::S_IFDIR | args.mode & !args.umask & PERM_MASK;
                out.put(&self.create(header, name, true, mode, &[])?)
            }
            Op::Unlink { name } => self.remove(ino, name, false),
            Op::Rmdir { name } => self.remove(ino, name, true),
            Op::Rename {
                args,
                name,
                newname,
            } => self.rename(ino, name, args.newdir, newname, args.flags),
            // The kernel stops sending open and release once open is
            // refused this way, and keeps its page cache across opens.
            Op::Open => Err(libc::ENOSYS),
            Op::Read(args) => {
                let data = self
                    .engine
                    .view()
                    .read(ino, args.offset, args.size as usize);
                out.bytes(&data.map_err(errno)?)
            }
            Op::Write { args, data } => {
                let mut state = self.engine.lock();
                state.write(ino, args.offset, data, now()).map_err(errno)?;
                out.put(&WriteOut {
                    size: data.len() as u32,
                    padding: 0,
                })
            }
            Op::Statfs => out.put(&self.statfs()),
            Op::Fsync | Op::Fsyncdir => self.engine.fsync().map_err(errno),
            Op::Opendir => {
                let fh = self.next_handle.fetch_add(1, Ordering::Relaxed);
                self.listings().insert(fh, self.list(ino)?);
                out.put(&OpenOut {
                    fh,
                    ..Default::default()
                })
            }
            Op::Readdir(args) => self.readdir(ino, args.fh, args.offset, args.size, out),
            Op::Releasedir(args) => {
                self.listings().remove(&args.fh);
                Ok(())
            }
            Op::Create { args, name } => {
                out.put(&self.create(header, name, false, regular(args.mode, args.umask), &[])?)?;
                out.put(&OpenOut {
                    open_flags: FOPEN_KEEP_CACHE,
                    ..Default::default()
                })
            }
            Op::Other => Err(libc::ENOSYS),
        }
    }
}
