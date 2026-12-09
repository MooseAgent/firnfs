//! Translation between the core's vocabulary and FUSE's.

use firn_core::model::{Error, Ino, Meta};
use firn_core::store::StoreError;
use firn_core::tree::{Body, Node};
use fuser::{Errno, FileAttr, FileType, INodeNo};
use std::time::{Duration, SystemTime, UNIX_EPOCH};

pub const PERM_MASK: u32 = 0o7777;

pub fn now() -> u64 {
    SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .map_or(0, |since| since.as_nanos() as u64)
}

pub fn nanos(time: SystemTime) -> u64 {
    time.duration_since(UNIX_EPOCH)
        .map_or(0, |since| since.as_nanos() as u64)
}

pub fn kind(node: &Node) -> FileType {
    match node.body {
        Body::Dir(_) => FileType::Directory,
        Body::File(_) if node.meta.mode & libc::S_IFMT == libc::S_IFLNK => FileType::Symlink,
        Body::File(_) => FileType::RegularFile,
    }
}

pub fn attr(ino: Ino, node: &Node) -> FileAttr {
    let Meta {
        mode,
        uid,
        gid,
        mtime,
    } = node.meta;
    let time = UNIX_EPOCH + Duration::from_nanos(mtime);
    let (size, nlink) = match &node.body {
        Body::File(data) => (data.len() as u64, node.link.is_some() as u32),
        Body::Dir(_) => (0, 2),
    };
    FileAttr {
        ino: INodeNo(ino),
        size,
        blocks: size.div_ceil(512),
        atime: time,
        mtime: time,
        ctime: time,
        crtime: time,
        kind: kind(node),
        perm: (mode & PERM_MASK) as u16,
        nlink,
        uid,
        gid,
        rdev: 0,
        blksize: 4096,
        flags: 0,
    }
}

pub fn errno(error: StoreError) -> Errno {
    match error {
        StoreError::Fs(Error::NotFound) => Errno::ENOENT,
        StoreError::Fs(Error::Exists) => Errno::EEXIST,
        StoreError::Fs(Error::NotDir) => Errno::ENOTDIR,
        StoreError::Fs(Error::IsDir) => Errno::EISDIR,
        StoreError::Fs(Error::NotEmpty) => Errno::ENOTEMPTY,
        StoreError::Fs(Error::CrossDir) => Errno::EXDEV,
        StoreError::Fs(Error::Invalid) => Errno::EINVAL,
        StoreError::Fs(Error::TooBig) => Errno::EFBIG,
        StoreError::NoSpace => Errno::ENOSPC,
        StoreError::Io | StoreError::Corrupt | StoreError::BadPlan => Errno::EIO,
    }
}
