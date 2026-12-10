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

/// The `S_IFMT` bits of a node.
pub fn file_type(node: &Node) -> u32 {
    match node.body {
        Body::Dir(_) => libc::S_IFDIR,
        Body::File(_) if node.meta.mode & libc::S_IFMT == libc::S_IFLNK => libc::S_IFLNK,
        Body::File(_) => libc::S_IFREG,
    }
}

pub fn attr(ino: Ino, node: &Node) -> Attr {
    let Meta {
        mode,
        uid,
        gid,
        mtime,
    } = node.meta;
    let (secs, nsec) = (mtime / NANOS, (mtime % NANOS) as u32);
    let (size, nlink) = match &node.body {
        Body::File(file) => (file.len(), node.link.is_some() as u32),
        Body::Dir(_) => (0, 2),
    };
    Attr {
        ino,
        size,
        blocks: size.div_ceil(512),
        atime: secs,
        mtime: secs,
        ctime: secs,
        atimensec: nsec,
        mtimensec: nsec,
        ctimensec: nsec,
        mode: file_type(node) | mode & PERM_MASK,
        nlink,
        uid,
        gid,
        rdev: 0,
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
        StoreError::NoSpace => libc::ENOSPC,
        StoreError::Io
        | StoreError::Corrupt
        | StoreError::Resized
        | StoreError::Unsupported
        | StoreError::BadPlan => libc::EIO,
    }
}
