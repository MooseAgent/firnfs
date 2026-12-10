//! Fork, seal and drop: requests to a mounted filesystem, sent as ioctls
//! on its top directory.

use firn_core::model::Vol;
use std::fs::File;
use std::io;
use std::os::fd::AsRawFd;
use std::path::Path;

const fn request(direction: u32, number: u32, size: u32) -> u32 {
    direction << 30 | size << 16 | 0xfe << 8 | number
}

const WRITE: u32 = 1;
const READ: u32 = 2;

/// Takes the volume to fork and the name the fork is to have, or zero
/// for the next free one; gives both names back.
pub const FORK: u32 = request(READ | WRITE, 1, 16);
pub const SEAL: u32 = request(WRITE, 2, 8);
pub const DROP: u32 = request(WRITE, 3, 8);

fn send(mount: &Path, request: u32, arg: &mut [u64]) -> io::Result<()> {
    let top = File::open(mount)?;
    // SAFETY: `arg` is as long as the request's size field says.
    match unsafe { libc::ioctl(top.as_raw_fd(), request as _, arg.as_mut_ptr()) } {
        0 => Ok(()),
        _ => Err(io::Error::last_os_error()),
    }
}

pub fn fork(mount: &Path, from: Vol, wanted: Option<Vol>) -> io::Result<Vol> {
    let mut arg = [from, wanted.unwrap_or(0)];
    send(mount, FORK, &mut arg)?;
    Ok(arg[1])
}

pub fn seal(mount: &Path, vol: Vol) -> io::Result<()> {
    send(mount, SEAL, &mut [vol])
}

pub fn drop(mount: &Path, vol: Vol) -> io::Result<()> {
    send(mount, DROP, &mut [vol])
}
