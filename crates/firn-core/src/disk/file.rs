#[cfg(verus_keep_ghost)]
use super::DiskView;
use super::{Crashed, Disk, Done, IoError, Pending};
use std::fs::{File, OpenOptions, TryLockError};
use std::io;
use std::os::fd::AsRawFd;
use std::os::unix::fs::FileExt;
use std::path::Path;
use vstd::prelude::*;

/// Where the body starts. The head sits alone in the first block so that a
/// head write never shares a sector with body bytes.
const BODY_AT: u64 = 4096;

verus! {

/// A file or block device as a `Disk`.
///
/// Trusted: nothing here is proved. It assumes a write of `HEAD_LEN` bytes
/// at offset zero is atomic, and that `sync_data` makes every earlier write
/// durable.
#[verifier::external_body]
pub struct FileDisk {
    file: File,
    cap: u64,
}

impl Disk for FileDisk {
    uninterp spec fn model(&self) -> DiskView;

    #[verifier::external_body]
    fn capacity(&self) -> u64 {
        self.cap
    }

    #[verifier::external_body]
    fn read_head(&self) -> Result<Vec<u8>, IoError> {
        self.read_at(0, crate::wire::HEAD_LEN)
    }

    #[verifier::external_body]
    fn read(&self, off: u64, len: usize) -> Result<Vec<u8>, IoError> {
        self.read_at(BODY_AT + off, len)
    }

    #[verifier::external_body]
    fn write(&mut self, off: u64, data: &[u8], Ghost(allowed): Ghost<spec_fn(Crashed) -> bool>) -> Result<
        (),
        IoError,
    > {
        self.file.write_all_at(data, BODY_AT + off).map_err(|_| IoError)
    }

    #[verifier::external_body]
    fn write_head(&mut self, head: &[u8], Ghost(allowed): Ghost<spec_fn(Crashed) -> bool>) -> Result<
        (),
        IoError,
    > {
        self.file.write_all_at(head, 0).map_err(|_| IoError)
    }

    #[verifier::external_body]
    fn sync(&mut self) -> Result<(), IoError> {
        self.file.sync_data().map_err(|_| IoError)
    }

    #[verifier::external_body]
    fn flush_begin(&mut self) -> Pending {
        let file = self.file.try_clone();
        Pending::new(move || file.and_then(|file| file.sync_data()).map_err(|_| IoError))
    }

    #[verifier::external_body]
    fn flush_end(&mut self, _done: Done) {
    }
}

} // verus!
impl FileDisk {
    pub fn open(path: &Path) -> io::Result<FileDisk> {
        let file = OpenOptions::new().read(true).write(true).open(path)?;
        file.try_lock().map_err(|e| match e {
            TryLockError::WouldBlock => {
                io::Error::new(io::ErrorKind::WouldBlock, "image in use by another process")
            }
            TryLockError::Error(e) => e,
        })?;
        let cap = file.metadata()?.len().checked_sub(BODY_AT).ok_or_else(|| {
            io::Error::new(
                io::ErrorKind::InvalidInput,
                "image smaller than its head block",
            )
        })?;
        Ok(FileDisk { file, cap })
    }

    pub fn create(path: &Path, size: u64) -> io::Result<FileDisk> {
        let file = OpenOptions::new()
            .read(true)
            .write(true)
            .create_new(true)
            .open(path)?;
        file.set_len(size)?;
        // In a sparse image every flush also waits for the host filesystem
        // to journal the blocks it just allocated.
        // SAFETY: plain syscall on an open descriptor.
        match unsafe { libc::posix_fallocate(file.as_raw_fd(), 0, size as libc::off_t) } {
            0 | libc::EOPNOTSUPP | libc::EINVAL => {}
            errno => return Err(io::Error::from_raw_os_error(errno)),
        }
        drop(file);
        Self::open(path)
    }

    fn read_at(&self, at: u64, len: usize) -> Result<Vec<u8>, IoError> {
        let mut buf = vec![0; len];
        self.file.read_exact_at(&mut buf, at).map_err(|_| IoError)?;
        Ok(buf)
    }
}
