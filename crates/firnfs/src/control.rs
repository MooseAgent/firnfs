//! ioctls on the mount's top directory, and the stream a volume takes

use crate::tally::Counts;
use firn_core::model::Vol;
use std::fs::{File, OpenOptions};
use std::io::{self, Read, Write};
use std::mem::size_of;
use std::os::fd::AsRawFd;
use std::os::unix::fs::OpenOptionsExt;
use std::path::Path;

const fn request(direction: u32, number: u32, size: u32) -> u32 {
    direction << 30 | size << 16 | 0xfe << 8 | number
}

const WRITE: u32 = 1;
const READ: u32 = 2;

/// in: volume, wanted name or 0. out: both names
pub const FORK: u32 = request(READ | WRITE, 1, 16);
pub const SEAL: u32 = request(WRITE, 2, 8);
pub const DROP: u32 = request(WRITE, 3, 8);
/// in: volume. out: nodes, bytes changed since fork
pub const USAGE: u32 = request(READ | WRITE, 5, 16);
pub const STATS: u32 = request(READ, 4, size_of::<Counts>() as u32);

fn send(mount: &Path, request: u32, arg: &mut [u64]) -> io::Result<()> {
    let top = File::open(mount)?;
    // SAFETY: `arg` is as long as the request says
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

/// `tar` becomes files of `vol`: see `intake.rs`
pub fn apply(mount: &Path, vol: Vol, mut tar: impl Read) -> io::Result<()> {
    // direct: pieces reach the server in order, one request each
    let mut intake = (OpenOptions::new().write(true))
        .custom_flags(libc::O_DIRECT)
        .open(mount.join(format!("{vol}.tar")))?;
    let mut piece = vec![0; firn_fuse::MAX_IO];
    loop {
        let mut filled = 0;
        while filled < piece.len() {
            match tar.read(&mut piece[filled..])? {
                0 => break,
                n => filled += n,
            }
        }
        if filled == 0 {
            // the server learns here that the stream is whole
            return intake.sync_all();
        }
        intake.write_all(&piece[..filled])?;
    }
}

pub fn stats(mount: &Path) -> io::Result<Counts> {
    let mut counts: Counts = [[0; 2]; _];
    send(mount, STATS, counts.as_flattened_mut())?;
    Ok(counts)
}
