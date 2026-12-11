//! Fork, seal, drop, a volume's usage and the tally of requests: requests
//! to a mounted filesystem, sent as ioctls on its top directory.

use crate::tally::Counts;
use firn_core::model::Vol;
use std::fs::File;
use std::io;
use std::mem::size_of;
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
/// Takes a volume; gives back how many nodes and how many bytes it holds
/// that the volume it was forked from does not.
pub const USAGE: u32 = request(READ | WRITE, 5, 16);
pub const STATS: u32 = request(READ, 4, size_of::<Counts>() as u32);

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

pub fn usage(mount: &Path, vol: Vol) -> io::Result<(u64, u64)> {
    let mut arg = [vol, 0];
    send(mount, USAGE, &mut arg)?;
    Ok((arg[0], arg[1]))
}

pub fn stats(mount: &Path) -> io::Result<Counts> {
    let mut counts: Counts = [[0; 2]; _];
    send(mount, STATS, counts.as_flattened_mut())?;
    Ok(counts)
}
