use super::piece::{fetch, Piece};
#[cfg(verus_keep_ghost)]
use super::piece::{fits, gathered};
#[cfg(verus_keep_ghost)]
use super::DiskView;
use super::{Crashed, Disk, IoError, Pending};
use std::fs::{File, OpenOptions, TryLockError};
use std::io;
use std::os::unix::fs::FileExt;
use std::path::Path;
use std::sync::Arc;
use vstd::prelude::*;

/// own block per slot: no tearing neighbours
const SLOT: u64 = 4096;

const BODY_AT: u64 = 2 * SLOT;

verus! {

/// trusted. assumes sync_data makes earlier writes durable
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
    fn write_padded(
        &mut self,
        off: u64,
        data: &[u8],
        pad: usize,
        Ghost(allowed): Ghost<spec_fn(Crashed) -> bool>,
    ) -> Result<(), IoError> {
        self.padded(BODY_AT + off, data, pad).map_err(|_| IoError)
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
    fn flush_end(&mut self) {
    }
}

/// second handle on the image. trusted: reads what the first reads
pub struct Reader {
    disk: FileDisk,
}

impl FileDisk {
    #[verifier::external_body]
    pub fn reader(&self) -> (reader: Reader)
        ensures
            reader.body() == self.model().body,
    {
        Reader { disk: FileDisk { file: self.file.clone(), cap: self.cap } }
    }
}

impl Reader {
    pub closed spec fn body(&self) -> Seq<u8> {
        self.disk.model().body
    }

    pub fn fetch(&self, pieces: &[Piece]) -> (data: Result<Vec<u8>, IoError>)
        requires
            fits(pieces@, self.body().len()),
            gathered(pieces@, self.body()).len() <= usize::MAX,
        ensures
            data matches Ok(data) ==> data@ == gathered(pieces@, self.body()),
    {
        fetch(&self.disk, pieces)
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

    /// non-sparse: host fs slow on first write per block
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
        }
        file.sync_all()?;
        drop(file);
        // the name too: a crash could lose a formatted image
        let dir = match path.parent() {
            Some(dir) if !dir.as_os_str().is_empty() => dir,
            _ => Path::new("."),
        };
        File::open(dir)?.sync_all()?;
        Self::open(path)
    }

    /// `data` then `pad` zeros. no write ends inside a block the pad completes
    fn padded(&self, at: u64, data: &[u8], pad: usize) -> io::Result<()> {
        let mut last = [0u8; SLOT as usize];
        // bytes of `data` in the block the zeros finish
        let tail = match pad < last.len() {
            true => (last.len() - pad).min(data.len()),
            false => 0,
        };
        if pad == 0 || tail == 0 {
            self.file.write_all_at(data, at)?;
            return self
                .file
                .write_all_at(&vec![0; pad], at + data.len() as u64);
        }
        let (whole, rest) = data.split_at(data.len() - tail);
        if !whole.is_empty() {
            self.file.write_all_at(whole, at)?;
        }
        last[..tail].copy_from_slice(rest);
        (self.file).write_all_at(&last[..tail + pad], at + whole.len() as u64)
    }

    fn read_at(&self, at: u64, len: usize) -> Result<Vec<u8>, IoError> {
        let mut buf = vec![0; len];
        self.file.read_exact_at(&mut buf, at).map_err(|_| IoError)?;
        Ok(buf)
    }
}
