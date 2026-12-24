//! the mount. root asks the kernel, anyone else asks `fusermount3`

use std::ffi::CString;
use std::fmt::Display;
use std::fs::{self, File};
use std::io;
use std::mem::{size_of, zeroed};
use std::os::fd::{AsRawFd, FromRawFd, OwnedFd};
use std::os::unix::ffi::OsStrExt;
use std::os::unix::net::UnixStream;
use std::os::unix::process::CommandExt;
use std::path::Path;
use std::process::Command;

fn receive_fd(socket: &UnixStream) -> io::Result<OwnedFd> {
    let mut byte = 0u8;
    let mut iov = libc::iovec {
        iov_base: (&mut byte as *mut u8).cast(),
        iov_len: 1,
    };
    let mut control = [0u64; 8];
    // SAFETY: plain data. pointers outlive the call
    let mut message: libc::msghdr = unsafe { zeroed() };
    message.msg_iov = &mut iov;
    message.msg_iovlen = 1;
    message.msg_control = control.as_mut_ptr().cast();
    message.msg_controllen = size_of::<[u64; 8]>() as _;
    // SAFETY: live buffers of stated sizes
    let got = unsafe { libc::recvmsg(socket.as_raw_fd(), &mut message, libc::MSG_CMSG_CLOEXEC) };
    if got < 0 {
        return Err(io::Error::last_os_error());
    }
    // SAFETY: kernel filled it. header checked before fd is read
    unsafe {
        let header = libc::CMSG_FIRSTHDR(&message);
        if header.is_null()
            || (*header).cmsg_level != libc::SOL_SOCKET
            || (*header).cmsg_type != libc::SCM_RIGHTS
        {
            return Err(io::Error::other("fusermount3 sent no descriptor"));
        }
        Ok(OwnedFd::from_raw_fd(
            libc::CMSG_DATA(header).cast::<i32>().read_unaligned(),
        ))
    }
}

/// what to mount. root's mount serves all users, with set-id files and
/// device nodes, as a container's root needs. anyone else's is their own
pub struct Mount<'a> {
    pub at: &'a Path,
    /// shown as the device
    pub source: &'a Path,
    pub subtype: &'a str,
    /// the source is a block device, of blocks this long: the kernel
    /// makes it its own. root only
    pub block: Option<u64>,
    /// words of `FLAGS`
    pub flags: &'a [String],
}

/// what mount(8) says about any filesystem: the bit, and whether the
/// word sets it
pub const FLAGS: &[(&str, libc::c_ulong, bool)] = &[
    ("ro", libc::MS_RDONLY, true),
    ("rw", libc::MS_RDONLY, false),
    ("nosuid", libc::MS_NOSUID, true),
    ("suid", libc::MS_NOSUID, false),
    ("nodev", libc::MS_NODEV, true),
    ("dev", libc::MS_NODEV, false),
    ("noexec", libc::MS_NOEXEC, true),
    ("exec", libc::MS_NOEXEC, false),
    ("sync", libc::MS_SYNCHRONOUS, true),
    ("async", libc::MS_SYNCHRONOUS, false),
    ("dirsync", libc::MS_DIRSYNC, true),
    ("noatime", libc::MS_NOATIME, true),
    ("atime", libc::MS_NOATIME, false),
    ("nodiratime", libc::MS_NODIRATIME, true),
    ("relatime", libc::MS_RELATIME, true),
];

fn root() -> bool {
    // SAFETY: cannot fail
    unsafe { libc::geteuid() == 0 }
}

fn named(what: impl Display, e: io::Error) -> io::Error {
    io::Error::new(e.kind(), format!("{what}: {e}"))
}

fn c_string(bytes: impl Into<Vec<u8>>) -> io::Result<CString> {
    CString::new(bytes).map_err(io::Error::other)
}

/// the mount, and the kernel's end of it
pub fn mount(mount: &Mount) -> io::Result<OwnedFd> {
    // before the mount: after it a look at the path is a request
    let at = mount.at.canonicalize()?;
    let dev = match root() {
        true => ask_kernel(mount)?,
        false => ask_helper(mount)?,
    };
    widen(&at);
    Ok(dev)
}

/// root needs no helper, and no libfuse where it runs
fn ask_kernel(mount: &Mount) -> io::Result<OwnedFd> {
    let dev = (File::options().read(true).write(true).open("/dev/fuse"))
        .map_err(|e| named("/dev/fuse", e))?;
    let flags = mount.flags.iter().fold(0, |flags, word| {
        match FLAGS.iter().find(|(name, ..)| name == word) {
            Some((_, bit, true)) => flags | bit,
            Some((_, bit, false)) => flags & !bit,
            None => flags,
        }
    });
    let mut data = format!(
        "fd={},rootmode=40000,user_id=0,group_id=0,default_permissions,allow_other",
        dev.as_raw_fd()
    );
    let kind = match mount.block {
        Some(len) => {
            data.push_str(&format!(",blksize={len}"));
            "fuseblk"
        }
        None => "fuse",
    };
    let source = c_string(mount.source.as_os_str().as_bytes())?;
    let at = c_string(mount.at.as_os_str().as_bytes())?;
    let kind = c_string(format!("{kind}.{}", mount.subtype))?;
    let data = c_string(data)?;
    // SAFETY: strings end with a zero and outlive the call
    let done = unsafe {
        libc::mount(
            source.as_ptr(),
            at.as_ptr(),
            kind.as_ptr(),
            flags,
            data.as_ptr().cast(),
        )
    };
    match done {
        0 => Ok(dev.into()),
        _ => Err(named(
            format_args!("mount at {}", mount.at.display()),
            io::Error::last_os_error(),
        )),
    }
}

/// for `fusermount3 -o`
fn helper_options(mount: &Mount) -> String {
    let source = (mount.source.to_string_lossy())
        .replace('\\', "\\\\")
        .replace(',', "\\,");
    let mut options = format!(
        "fsname={source},subtype={},default_permissions,nosuid,nodev",
        mount.subtype
    );
    // the kernel's own choice, and no word of fusermount3
    for flag in mount.flags.iter().filter(|flag| *flag != "relatime") {
        options.push(',');
        options.push_str(flag);
    }
    options
}

/// set-uid root: it mounts for a user what is theirs alone
fn ask_helper(mount: &Mount) -> io::Result<OwnedFd> {
    let options = helper_options(mount);
    let (ours, theirs) = UnixStream::pair()?;
    let theirs_fd = theirs.as_raw_fd();
    let mut helper = Command::new("fusermount3");
    helper
        .arg("-o")
        .arg(options)
        .arg("--")
        .arg(mount.at)
        .env("_FUSE_COMMFD", theirs_fd.to_string());
    // SAFETY: only `fcntl` between fork and exec, async-signal-safe
    unsafe {
        helper.pre_exec(move || match libc::fcntl(theirs_fd, libc::F_SETFD, 0) {
            -1 => Err(io::Error::last_os_error()),
            _ => Ok(()),
        });
    }
    let mut helper = helper.spawn().map_err(|e| named("fusermount3", e))?;
    drop(theirs);
    let dev = receive_fd(&ours);
    if !helper.wait()?.success() {
        return Err(io::Error::other("fusermount3 failed"));
    }
    dev
}

/// true: a server that was killed had left its mount there, and now it
/// is detached. it served nobody, and a mount on it would hide it for good
pub fn vacate(at: &Path) -> bool {
    let Ok(path) = c_string(at.as_os_str().as_bytes()) else {
        return false;
    };
    // always a request, where the kernel may still know attributes.
    // SAFETY: string ends with a zero, and plain data comes back
    let asked = unsafe { libc::statfs(path.as_ptr(), &mut zeroed()) };
    // the last: its queue thread is dead, and the rest about to follow
    let gone = [libc::ENOTCONN, libc::ECONNABORTED, libc::ECANCELED].map(Some);
    let dead = asked != 0 && gone.contains(&io::Error::last_os_error().raw_os_error());
    if dead {
        detach(at);
    }
    dead
}

/// no new users. those there are keep their files
pub fn detach(at: &Path) {
    if root() {
        if let Ok(at) = c_string(at.as_os_str().as_bytes()) {
            // SAFETY: string ends with a zero and outlives the call
            unsafe { libc::umount2(at.as_ptr(), libc::MNT_DETACH) };
        }
    } else {
        let _ = Command::new("fusermount3")
            .args(["-u", "-z", "--"])
            .arg(at)
            .status();
    }
}

/// kernel's defaults for a FUSE mount: dirty pages capped at 1% of
/// memory, and reads ahead in pieces of 128 KiB, a request each
fn widen(at: &Path) {
    let Ok(mounts) = fs::read_to_string("/proc/self/mountinfo") else {
        return;
    };
    // fields: id, parent, major:minor, root, mount point
    let device = (mounts.lines().rev())
        .map(|line| line.split(' ').collect::<Vec<_>>())
        .find(|fields| fields.get(4).is_some_and(|point| Path::new(point) == at))
        .and_then(|fields| fields.get(2).map(|device| device.to_string()));
    let Some(device) = device else {
        return;
    };
    // programs under one memory limit with us can fill it with dirty
    // pages, and then we find no memory to write them back
    let share = memory_limit().map(|limit| limit / 4);
    // the second name is that of a mount backed by a device. not root:
    // both values stay
    for name in [device.clone(), format!("{device}-fuseblk")] {
        let set = |value: &str, to| fs::write(format!("/sys/class/bdi/{name}/{value}"), to);
        let capped = share.map(|share| set("max_bytes", share.to_string()));
        // refused as more than the kernel lets all mounts have: no cap
        // is needed. an older kernel cannot set it: its own stays
        if capped.is_none_or(|set| set.is_err_and(|e| e.kind() == io::ErrorKind::InvalidInput)) {
            let _ = set("max_ratio", "100".to_string());
        }
        let ahead = (crate::MAX_IO / 1024).to_string();
        let _ = set("read_ahead_kb", ahead);
    }
}

/// smallest one set on a control group this process is in. None: only
/// the machine's memory
fn memory_limit() -> Option<u64> {
    let groups = fs::read_to_string("/proc/self/cgroup").ok()?;
    let limits = groups.lines().flat_map(|line| {
        // number, controllers (none in version 2), path
        let mut fields = line.splitn(3, ':').skip(1);
        let (controllers, path) = (fields.next()?, fields.next()?);
        let path = path.trim_start_matches('/');
        if controllers.is_empty() {
            let group = Path::new("/sys/fs/cgroup").join(path);
            return (group.ancestors())
                .filter_map(|group| read_number(&group.join("memory.max"), ""))
                .min();
        }
        if !controllers.split(',').any(|name| name == "memory") {
            return None;
        }
        let top = Path::new("/sys/fs/cgroup/memory");
        // inside a container its own group may be the top one
        ([top.join(path), top.to_path_buf()].iter())
            .find_map(|group| read_number(&group.join("memory.stat"), "hierarchical_memory_limit "))
    });
    let all = read_number(Path::new("/proc/meminfo"), "MemTotal:")? << 10;
    limits.min().filter(|limit| *limit < all)
}

/// first number after `name`, at the start of a line
fn read_number(file: &Path, name: &str) -> Option<u64> {
    let text = fs::read_to_string(file).ok()?;
    let rest = text.lines().find_map(|line| line.strip_prefix(name))?;
    rest.split_whitespace().next()?.parse().ok()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn the_helper_gets_words_it_knows() {
        let flags = ["ro", "relatime", "noexec"].map(String::from);
        let mount = Mount {
            at: Path::new("/mnt"),
            source: Path::new("/a,b\\c"),
            subtype: "firnfs",
            block: None,
            flags: &flags,
        };
        assert_eq!(
            helper_options(&mount),
            "fsname=/a\\,b\\\\c,subtype=firnfs,default_permissions,nosuid,nodev,ro,noexec"
        );
    }
}
