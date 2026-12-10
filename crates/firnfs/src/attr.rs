//! Translation between the core's vocabulary and FUSE's.

use firn_core::model::{Error, Ino, Meta, BLOCK};
use firn_core::store::StoreError;
use firn_core::tree::{Body, Node};
use firn_fuse::abi::Attr;
use firn_fuse::Errno;
use std::time::{SystemTime, UNIX_EPOCH};

pub const PERM_MASK: u32 = 0o7777;

const NANOS: u64 = 1_000_000_000;

pub fn now() -> u64 {
    SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .map_or(0, |since| since.as_nanos() as u64)
}

pub fn nanos(secs: u64, nsec: u32) -> u64 {
    secs.saturating_mul(NANOS).saturating_add(nsec as u64)
}

/// What a file can be besides a regular one. Each is a file to the core,
/// told apart by its mode.
pub const SPECIAL: [u32; 5] = [
    libc::S_IFLNK,
    libc::S_IFIFO,
    libc::S_IFSOCK,
    libc::S_IFCHR,
    libc::S_IFBLK,
];

/// The `S_IFMT` bits of a node.
pub fn file_type(node: &Node) -> u32 {
    let kind = node.meta.mode & libc::S_IFMT;
    match node.body {
        Body::Dir(_) => libc::S_IFDIR,
        Body::File(_) if SPECIAL.contains(&kind) => kind,
        Body::File(_) => libc::S_IFREG,
    }
}

/// What `stat` reports as the inode of the directory of volumes. No
/// volume has an inode this large, so no directory looks like its own
/// ancestor.
pub const TOP_INO: u64 = 1 << 63;

/// The directory of volumes: owned by whoever runs the filesystem.
pub fn top_attr() -> Attr {
    // SAFETY: neither call can fail.
    let (uid, gid) = unsafe { (libc::geteuid(), libc::getegid()) };
    Attr {
        ino: TOP_INO,
        mode: libc::S_IFDIR | 0o755,
        nlink: 1,
        uid,
        gid,
        blksize: BLOCK as u32,
        ..Default::default()
    }
}

pub fn attr(ino: Ino, node: &Node) -> Attr {
    let Meta {
        mode,
        rdev,
        uid,
        gid,
        mtime,
        ctime,
    } = node.meta;
    let split = |time: u64| (time / NANOS, (time % NANOS) as u32);
    let ((secs, nsec), (csecs, cnsec)) = (split(mtime), split(ctime));
    let (size, nlink) = match &node.body {
        Body::File(file) => (file.len(), node.links.len() as u32),
        // One, as btrfs has it: nothing may infer the number of
        // subdirectories from it.
        Body::Dir(_) => (0, 1),
    };
    Attr {
        ino,
        size,
        blocks: size.div_ceil(512),
        atime: secs,
        mtime: secs,
        ctime: csecs,
        atimensec: nsec,
        mtimensec: nsec,
        ctimensec: cnsec,
        mode: file_type(node) | mode & PERM_MASK,
        nlink,
        uid,
        gid,
        rdev,
        blksize: BLOCK as u32,
        flags: 0,
    }
}

pub fn errno(error: StoreError) -> Errno {
    match error {
        StoreError::Fs(Error::NotFound) => libc::ENOENT,
        StoreError::Fs(Error::Exists) => libc::EEXIST,
        StoreError::Fs(Error::NotDir) => libc::ENOTDIR,
        StoreError::Fs(Error::IsDir) => libc::EISDIR,
        StoreError::Fs(Error::NotEmpty) => libc::ENOTEMPTY,
        StoreError::Fs(Error::Invalid) => libc::EINVAL,
        StoreError::Fs(Error::TooBig) => libc::EFBIG,
        StoreError::Fs(Error::ReadOnly) => libc::EROFS,
        StoreError::Fs(Error::Busy) => libc::EBUSY,
        StoreError::Fs(Error::NoXattr) => libc::ENODATA,
        StoreError::Fs(Error::Privileged) => libc::ETXTBSY,
        StoreError::NoSpace => libc::ENOSPC,
        StoreError::Io
        | StoreError::Corrupt
        | StoreError::Resized
        | StoreError::Unsupported
        | StoreError::BadPlan => libc::EIO,
    }
}
