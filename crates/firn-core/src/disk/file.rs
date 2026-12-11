//! The device the server runs on: a file or a block device.

#[cfg(verus_keep_ghost)]
use super::DiskView;
use super::{Crashed, Disk, Done, IoError, Pending};
use std::fs::{File, OpenOptions, TryLockError};
use std::io;
use std::os::unix::fs::FileExt;
use std::path::Path;
use std::sync::Arc;
use vstd::prelude::*;

/// Each head slot has a block to itself, so writing one cannot tear the
/// other or the body.
const SLOT: u64 = 4096;

const BODY_AT: u64 = 2 * SLOT;

verus! {

/// A file or block device as a `Disk`.
///
/// Trusted: nothing here is proved. It assumes `sync_data` makes every
/// earlier write durable.
#[verifier::external_body]
pub struct FileDisk {
    file: Arc<File>,
    cap: u64,
}

impl Disk for FileDisk {
    uninterp spec fn model(&self) -> DiskView;

    #[verifier::external_body]
    fn capacity(&self) -> u64 {
        self.cap
    }

    #[verifier::external_body]
    fn read_head(&self, slot: u64) -> Result<Vec<u8>, IoError> {
        self.read_at(slot * SLOT, crate::wire::HEAD_LEN)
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
    fn write_head(&mut self, slot: u64, head: &[u8], Ghost(allowed): Ghost<spec_fn(Crashed) -> bool>) -> Result<
        (),
        IoError,
    > {
        self.file.write_all_at(head, slot * SLOT).map_err(|_| IoError)
    }

    #[verifier::external_body]
    fn sync(&mut self) -> Result<(), IoError> {
        self.file.sync_data().map_err(|_| IoError)
    }

    #[verifier::external_body]
    fn flush_begin(&mut self) -> Pending {
        let file = self.file.clone();
        Pending::new(move || file.sync_data().map_err(|_| IoError))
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
                "image smaller than its head blocks",
            )
        })?;
        Ok(FileDisk {
            file: Arc::new(file),
            cap,
        })
    }

    /// Creates an image of `size` bytes. Unless `sparse`, every byte is
    /// written once. A host filesystem is slow the first time a block of a
    /// file is written, and firnfs never overwrites in place, so on a sparse
    /// or merely reserved image every write would pay that.
    pub fn create(path: &Path, size: u64, sparse: bool) -> io::Result<FileDisk> {
        let file = OpenOptions::new()
            .read(true)
            .write(true)
            .create_new(true)
            .open(path)?;
        file.set_len(size)?;
        if !sparse {
            let zeros = vec![0u8; 1 << 20];
            let mut at = 0;
            while at < size {
                let step = zeros.len().min((size - at) as usize);
                file.write_all_at(&zeros[..step], at)?;
                at += step as u64;
            }
            file.sync_all()?;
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
