use firn_core::model::{Error, Ino, Meta, Vol, BLOCK, ROOT};
use firn_core::store::StoreError;
use firn_core::tree::{Body, Node};
use firn_fuse::abi::Attr;
use firn_fuse::Errno;

pub const PERM_MASK: u32 = 0o7777;

const NANOS: i64 = 1_000_000_000;

/// the core's times are opaque: ours hold signed nanoseconds since
/// 1970, years 1677 to 2262
pub fn nanos(secs: u64, nsec: u32) -> u64 {
    (secs as i64)
        .saturating_mul(NANOS)
        .saturating_add(nsec as i64) as u64
}

/// the kernel stamps what it changes from this clock too: one order
pub fn now() -> u64 {
    let mut now = libc::timespec {
        tv_sec: 0,
        tv_nsec: 0,
    };
    // SAFETY: fills `now`. this clock always exists
    unsafe { libc::clock_gettime(libc::CLOCK_REALTIME_COARSE, &mut now) };
    nanos(now.tv_sec as u64, now.tv_nsec as u32)
}

/// files to the core, told apart by mode
pub const SPECIAL: [u32; 5] = [
    libc::S_IFLNK,
    libc::S_IFIFO,
    libc::S_IFSOCK,
    libc::S_IFCHR,
    libc::S_IFBLK,
];

pub fn file_type(node: &Node) -> u32 {
    let kind = node.meta.mode & libc::S_IFMT;
    match node.body {
        Body::Dir(_) => libc::S_IFDIR,
        Body::File(_) if SPECIAL.contains(&kind) => kind,
        Body::File(_) => libc::S_IFREG,
    }
}

/// above any volume's inodes: no dir looks like its ancestor
pub const TOP_INO: u64 = 1 << 63;

/// owned by the server's user. `mtime`: last fork or drop
pub fn top_attr(mtime: u64) -> Attr {
    // SAFETY: cannot fail
    let (uid, gid) = unsafe { (libc::geteuid(), libc::getegid()) };
    Attr {
        ino: TOP_INO,
        mode: libc::S_IFDIR | 0o755,
        nlink: 1,
        uid,
        gid,
        mtime: split(mtime).0,
        mtimensec: split(mtime).1,
        blksize: BLOCK as u32,
        ..Default::default()
    }
}

/// write-only, the server's user's: what a control request asks of its caller
pub fn intake_attr(vol: Vol) -> Attr {
    Attr {
        ino: TOP_INO + 1 + vol,
        mode: libc::S_IFREG | 0o200,
        ..top_attr(0)
    }
}

fn split(time: u64) -> (u64, u32) {
    let time = time as i64;
    (time.div_euclid(NANOS) as u64, time.rem_euclid(NANOS) as u32)
}

pub fn attr(ino: Ino, node: &Node) -> Attr {
    let Meta {
        mode,
        rdev,
        uid,
        gid,
        mtime,
        ctime,
        atime,
    } = node.meta;
    let ((asecs, ansec), (secs, nsec), (csecs, cnsec)) = (split(atime), split(mtime), split(ctime));
    let (size, blocks, nlink) = match &node.body {
        // never 0: `tar -S` reads no data then, and the kernel may hold
        // some it has not sent
        Body::File(file) => {
            let sectors = file.held() as u64 * (BLOCK / 512);
            (file.len(), sectors.max(1), node.links.len() as u32)
        }
        // 1, as btrfs: says nothing of subdirectory count
        Body::Dir(_) => (0, 0, (ino == ROOT || !node.links.is_empty()) as u32),
    };
    Attr {
        ino,
        size,
        blocks,
        atime: asecs,
        mtime: secs,
        ctime: csecs,
        atimensec: ansec,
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
        StoreError::NoSpace | StoreError::LogFull => libc::ENOSPC,
        StoreError::Io
        | StoreError::Damaged(_)
        | StoreError::Corrupt
        | StoreError::Resized
        | StoreError::Unsupported
        | StoreError::BadPlan
        | StoreError::Overtaken => libc::EIO,
    }
}
