//! `fusermount3` mounts, hands back `/dev/fuse`

use std::fs;
use std::io;
use std::mem::{size_of, zeroed};
use std::os::fd::{AsRawFd, FromRawFd, OwnedFd};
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

/// `options`: for `fusermount3 -o`
pub fn mount(mountpoint: &Path, options: &str) -> io::Result<OwnedFd> {
    // before the mount: after it a look at the path is a request
    let at = mountpoint.canonicalize()?;
    let (ours, theirs) = UnixStream::pair()?;
    let theirs_fd = theirs.as_raw_fd();
    let mut helper = Command::new("fusermount3");
    helper
        .arg("-o")
        .arg(options)
        .arg("--")
        .arg(mountpoint)
        .env("_FUSE_COMMFD", theirs_fd.to_string());
    // SAFETY: only `fcntl` between fork and exec, async-signal-safe
    unsafe {
        helper.pre_exec(move || match libc::fcntl(theirs_fd, libc::F_SETFD, 0) {
            -1 => Err(io::Error::last_os_error()),
            _ => Ok(()),
        });
    }
    let mut helper = helper.spawn()?;
    drop(theirs);
    let dev = receive_fd(&ours);
    if !helper.wait()?.success() {
        return Err(io::Error::other("fusermount3 failed"));
    }
    widen(&at);
    dev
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
