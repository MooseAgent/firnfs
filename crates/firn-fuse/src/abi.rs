//! from uapi fuse.h (7.45) and io_uring.h. only what firnfs uses

use std::mem::size_of;

/// # Safety
/// `repr(C)`, integers only, no padding
pub unsafe trait Pod: Copy {}

macro_rules! pod {
    ($(#[$meta:meta])* $name:ident ($size:expr) { $($field:ident: $ty:ty,)* }) => {
        $(#[$meta])*
        #[repr(C)]
        #[derive(Clone, Copy, Default, Debug)]
        pub struct $name { $(pub $field: $ty,)* }
        unsafe impl Pod for $name {}
        const _: () = assert!(size_of::<$name>() == $size);
    };
}

pub const KERNEL_VERSION: u32 = 7;
pub const KERNEL_MINOR_VERSION: u32 = 45;
/// oldest protocol with these layouts
pub const MIN_MINOR_VERSION: u32 = 36;
pub const ROOT_ID: u64 = 1;
pub const MIN_READ_BUFFER: usize = 8192;

pub const LOOKUP: u32 = 1;
pub const FORGET: u32 = 2;
pub const GETATTR: u32 = 3;
pub const SETATTR: u32 = 4;
pub const READLINK: u32 = 5;
pub const SYMLINK: u32 = 6;
pub const MKNOD: u32 = 8;
pub const MKDIR: u32 = 9;
pub const UNLINK: u32 = 10;
pub const RMDIR: u32 = 11;
pub const RENAME: u32 = 12;
pub const LINK: u32 = 13;
pub const OPEN: u32 = 14;
pub const READ: u32 = 15;
pub const WRITE: u32 = 16;
pub const STATFS: u32 = 17;
pub const RELEASE: u32 = 18;
pub const FSYNC: u32 = 20;
pub const SETXATTR: u32 = 21;
pub const GETXATTR: u32 = 22;
pub const LISTXATTR: u32 = 23;
pub const REMOVEXATTR: u32 = 24;
pub const INIT: u32 = 26;
pub const OPENDIR: u32 = 27;
pub const READDIR: u32 = 28;
pub const RELEASEDIR: u32 = 29;
pub const FSYNCDIR: u32 = 30;
pub const DESTROY: u32 = 38;
pub const SYNCFS: u32 = 50;
pub const CREATE: u32 = 35;
pub const INTERRUPT: u32 = 36;
pub const IOCTL: u32 = 39;
pub const BATCH_FORGET: u32 = 42;
pub const FALLOCATE: u32 = 43;
pub const READDIRPLUS: u32 = 44;
pub const RENAME2: u32 = 45;

/// no constant above: answered ENOSYS
pub fn opcode_name(opcode: u32) -> Option<&'static str> {
    Some(match opcode {
        LOOKUP => "lookup",
        FORGET => "forget",
        GETATTR => "getattr",
        SETATTR => "setattr",
        READLINK => "readlink",
        SYMLINK => "symlink",
        MKNOD => "mknod",
        MKDIR => "mkdir",
        UNLINK => "unlink",
        RMDIR => "rmdir",
        RENAME => "rename",
        LINK => "link",
        OPEN => "open",
        READ => "read",
        WRITE => "write",
        STATFS => "statfs",
        RELEASE => "release",
        FSYNC => "fsync",
        SETXATTR => "setxattr",
        GETXATTR => "getxattr",
        LISTXATTR => "listxattr",
        REMOVEXATTR => "removexattr",
        25 => "flush",
        INIT => "init",
        OPENDIR => "opendir",
        READDIR => "readdir",
        RELEASEDIR => "releasedir",
        FSYNCDIR => "fsyncdir",
        DESTROY => "destroy",
        SYNCFS => "syncfs",
        31 => "getlk",
        32 => "setlk",
        33 => "setlkw",
        34 => "access",
        CREATE => "create",
        INTERRUPT => "interrupt",
        37 => "bmap",
        IOCTL => "ioctl",
        40 => "poll",
        BATCH_FORGET => "batch_forget",
        FALLOCATE => "fallocate",
        READDIRPLUS => "readdirplus",
        RENAME2 => "rename2",
        46 => "lseek",
        47 => "copy_file_range",
        51 => "tmpfile",
        52 => "statx",
        _ => return None,
    })
}

pub const ASYNC_READ: u64 = 1 << 0;
pub const BIG_WRITES: u64 = 1 << 5;
pub const AUTO_INVAL_DATA: u64 = 1 << 12;
pub const DO_READDIRPLUS: u64 = 1 << 13;
pub const READDIRPLUS_AUTO: u64 = 1 << 14;
pub const WRITEBACK_CACHE: u64 = 1 << 16;
pub const PARALLEL_DIROPS: u64 = 1 << 18;
pub const MAX_PAGES: u64 = 1 << 22;
pub const CACHE_SYMLINKS: u64 = 1 << 23;
pub const HANDLE_KILLPRIV_V2: u64 = 1 << 28;
pub const INIT_EXT: u64 = 1 << 30;
pub const OVER_IO_URING: u64 = 1 << 41;

pub const NOTIFY_INVAL_INODE: i32 = 2;
pub const NOTIFY_INVAL_ENTRY: i32 = 3;

pub const FATTR_MODE: u32 = 1 << 0;
pub const FATTR_UID: u32 = 1 << 1;
pub const FATTR_GID: u32 = 1 << 2;
pub const FATTR_SIZE: u32 = 1 << 3;
pub const FATTR_ATIME: u32 = 1 << 4;
pub const FATTR_MTIME: u32 = 1 << 5;
pub const FATTR_FH: u32 = 1 << 6;
pub const FATTR_ATIME_NOW: u32 = 1 << 7;
pub const FATTR_MTIME_NOW: u32 = 1 << 8;
pub const FATTR_CTIME: u32 = 1 << 10;
pub const FATTR_KILL_SUIDGID: u32 = 1 << 11;

/// sent for a descriptor: before a write, a read at the end or a seek
pub const GETATTR_FH: u32 = 1 << 0;

pub const WRITE_CACHE: u32 = 1 << 0;
pub const WRITE_KILL_SUIDGID: u32 = 1 << 2;

pub const FOPEN_KEEP_CACHE: u32 = 1 << 1;
pub const FOPEN_CACHE_DIR: u32 = 1 << 3;

pod!(InHeader (40) {
    len: u32,
    opcode: u32,
    unique: u64,
    nodeid: u64,
    uid: u32,
    gid: u32,
    pid: u32,
    total_extlen: u16,
    padding: u16,
});

pod!(OutHeader (16) {
    len: u32,
    error: i32,
    unique: u64,
});

pod!(Attr (88) {
    ino: u64,
    size: u64,
    blocks: u64,
    atime: u64,
    mtime: u64,
    ctime: u64,
    atimensec: u32,
    mtimensec: u32,
    ctimensec: u32,
    mode: u32,
    nlink: u32,
    uid: u32,
    gid: u32,
    rdev: u32,
    blksize: u32,
    flags: u32,
});

pod!(EntryOut (128) {
    nodeid: u64,
    generation: u64,
    entry_valid: u64,
    attr_valid: u64,
    entry_valid_nsec: u32,
    attr_valid_nsec: u32,
    attr: Attr,
});

pod!(AttrOut (104) {
    attr_valid: u64,
    attr_valid_nsec: u32,
    dummy: u32,
    attr: Attr,
});

pod!(SetattrIn (88) {
    valid: u32,
    padding: u32,
    fh: u64,
    size: u64,
    lock_owner: u64,
    atime: u64,
    mtime: u64,
    ctime: u64,
    atimensec: u32,
    mtimensec: u32,
    ctimensec: u32,
    mode: u32,
    unused4: u32,
    uid: u32,
    gid: u32,
    unused5: u32,
});

pod!(MknodIn (16) {
    mode: u32,
    rdev: u32,
    umask: u32,
    padding: u32,
});

pod!(MkdirIn (8) {
    mode: u32,
    umask: u32,
});

pod!(RenameIn (8) {
    newdir: u64,
});

pod!(Rename2In (16) {
    newdir: u64,
    flags: u32,
    padding: u32,
});

pod!(CreateIn (16) {
    flags: u32,
    mode: u32,
    umask: u32,
    open_flags: u32,
});

pod!(NotifyInvalInodeOut (24) {
    ino: u64,
    off: i64,
    len: i64,
});

pod!(NotifyInvalEntryOut (16) {
    parent: u64,
    namelen: u32,
    flags: u32,
});

pod!(
    /// also `fuse_getxattr_out`, and `fuse_setxattr_in` with `padding` as flags
    GetxattrIn (8) {
    size: u32,
    padding: u32,
});

pod!(LinkIn (8) {
    oldnodeid: u64,
});

pod!(OpenIn (8) {
    flags: u32,
    open_flags: u32,
});

pod!(FallocateIn (32) {
    fh: u64,
    offset: u64,
    length: u64,
    mode: u32,
    padding: u32,
});

pod!(IoctlIn (32) {
    fh: u64,
    flags: u32,
    cmd: u32,
    arg: u64,
    in_size: u32,
    out_size: u32,
});

pod!(IoctlOut (16) {
    result: i32,
    flags: u32,
    in_iovs: u32,
    out_iovs: u32,
});

pod!(OpenOut (16) {
    fh: u64,
    open_flags: u32,
    backing_id: i32,
});

pod!(ReleaseIn (24) {
    fh: u64,
    flags: u32,
    release_flags: u32,
    lock_owner: u64,
});

pod!(
    /// also `fuse_write_in`, `io_flags` as `write_flags`
    ReadIn (40) {
    fh: u64,
    offset: u64,
    size: u32,
    io_flags: u32,
    lock_owner: u64,
    flags: u32,
    padding: u32,
});

pod!(WriteOut (8) {
    size: u32,
    padding: u32,
});

pod!(StatfsOut (80) {
    blocks: u64,
    bfree: u64,
    bavail: u64,
    files: u64,
    ffree: u64,
    bsize: u32,
    namelen: u32,
    frsize: u32,
    padding: u32,
    spare: [u32; 6],
});

pod!(GetattrIn (16) {
    getattr_flags: u32,
    dummy: u32,
    fh: u64,
});

pod!(ForgetIn (8) {
    nlookup: u64,
});

pod!(BatchForgetIn (8) {
    count: u32,
    dummy: u32,
});

pod!(ForgetOne (16) {
    nodeid: u64,
    nlookup: u64,
});

pod!(InitIn (64) {
    major: u32,
    minor: u32,
    max_readahead: u32,
    flags: u32,
    flags2: u32,
    unused: [u32; 11],
});

pod!(InitOut (64) {
    major: u32,
    minor: u32,
    max_readahead: u32,
    flags: u32,
    max_background: u16,
    congestion_threshold: u16,
    max_write: u32,
    time_gran: u32,
    max_pages: u16,
    map_alignment: u16,
    flags2: u32,
    max_stack_depth: u32,
    request_timeout: u16,
    unused: [u16; 11],
});

pod!(Dirent (24) {
    ino: u64,
    off: u64,
    namelen: u32,
    kind: u32,
});

pub const URING_CMD_REGISTER: u32 = 1;
pub const URING_CMD_COMMIT_AND_FETCH: u32 = 2;

pod!(UringEntInOut (32) {
    flags: u64,
    commit_id: u64,
    payload_sz: u32,
    padding: u32,
    reserved: u64,
});

#[repr(C)]
#[derive(Clone, Copy)]
pub struct UringReqHeader {
    /// `InHeader` in, `OutHeader` out
    pub in_out: [u8; 128],
    pub op_in: [u8; 128],
    pub ent: UringEntInOut,
}
const _: () = assert!(size_of::<UringReqHeader>() == 288);

pod!(UringCmdReq (24) {
    flags: u64,
    commit_id: u64,
    qid: u16,
    padding: [u8; 6],
});

pub const IORING_OP_URING_CMD: u8 = 46;
pub const IORING_SETUP_SQE128: u32 = 1 << 10;
pub const IORING_OFF_SQ_RING: i64 = 0;
pub const IORING_OFF_CQ_RING: i64 = 0x800_0000;
pub const IORING_OFF_SQES: i64 = 0x1000_0000;
pub const IORING_ENTER_GETEVENTS: u32 = 1;

pod!(SqOffsets (40) {
    head: u32,
    tail: u32,
    ring_mask: u32,
    ring_entries: u32,
    flags: u32,
    dropped: u32,
    array: u32,
    resv1: u32,
    user_addr: u64,
});

pod!(CqOffsets (40) {
    head: u32,
    tail: u32,
    ring_mask: u32,
    ring_entries: u32,
    overflow: u32,
    cqes: u32,
    flags: u32,
    resv1: u32,
    user_addr: u64,
});

pod!(UringParams (120) {
    sq_entries: u32,
    cq_entries: u32,
    flags: u32,
    sq_thread_cpu: u32,
    sq_thread_idle: u32,
    features: u32,
    wq_fd: u32,
    resv: [u32; 3],
    sq_off: SqOffsets,
    cq_off: CqOffsets,
});

pod!(
    /// for `IORING_OP_URING_CMD`
    Sqe (128) {
    opcode: u8,
    flags: u8,
    ioprio: u16,
    fd: i32,
    cmd_op: u32,
    pad1: u32,
    addr: u64,
    len: u32,
    op_flags: u32,
    user_data: u64,
    buf_index: u16,
    personality: u16,
    file_index: u32,
    cmd: [u64; 10],
});

pod!(Cqe (16) {
    user_data: u64,
    res: i32,
    flags: u32,
});
