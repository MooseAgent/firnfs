use super::piece::{fetch, Fault, Found};
#[cfg(verus_keep_ghost)]
use super::piece::{fits, gathered};
use super::stage::{Stage, Writer};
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

/// byte of the image an address stands for
pub fn image_offset(addr: u64) -> u64 {
    BODY_AT + addr
}

verus! {

/// trusted. assumes sync_data makes earlier writes durable
#[verifier::external_body]
pub struct FileDisk {
    stage: Arc<Stage>,
    cap: u64,
    /// None: a reader's
    #[allow(dead_code)]
    writer: Option<Writer>,
}

impl Disk for FileDisk {
    uninterp spec fn model(&self) -> DiskView;

    #[verifier::external_body]
    fn capacity(&self) -> u64 {
        self.cap
    }

    #[verifier::external_body]
    fn read_head(&self, slot: u64) -> Result<Vec<u8>, IoError> {
        let mut head = vec![0; crate::wire::HEAD_LEN];
        self.stage.read(slot * SLOT, &mut head).map_err(|_| IoError)?;
        Ok(head)
    }

    #[verifier::external_body]
    fn read(&self, off: u64, len: usize, out: &mut [u8], at: usize) -> Result<(), IoError> {
        self.stage.read(BODY_AT + off, &mut out[at..at + len]).map_err(|_| IoError)
    }

    #[verifier::external_body]
    fn write(&mut self, off: u64, data: &[u8], Ghost(allowed): Ghost<spec_fn(Crashed) -> bool>) -> Result<
        (),
        IoError,
    > {
        self.stage.write(BODY_AT + off, data, 0).map_err(|_| IoError)
    }

    #[verifier::external_body]
    fn write_padded(
        &mut self,
        off: u64,
        data: &[u8],
        pad: usize,
        Ghost(allowed): Ghost<spec_fn(Crashed) -> bool>,
    ) -> Result<(), IoError> {
        self.stage.write(BODY_AT + off, data, pad).map_err(|_| IoError)
    }

    #[verifier::external_body]
    fn write_head(&mut self, slot: u64, head: &[u8], Ghost(allowed): Ghost<spec_fn(Crashed) -> bool>) -> Result<
        (),
        IoError,
    > {
        self.stage.write(slot * SLOT, head, 0).map_err(|_| IoError)
    }

    #[verifier::external_body]
    fn sync(&mut self) -> Result<(), IoError> {
        self.stage.flush().map_err(|_| IoError)
    }

    #[verifier::external_body]
    fn flush_begin(&mut self) -> Pending {
        let stage = self.stage.clone();
        Pending::new(move || stage.flush().map_err(|_| IoError))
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
        Reader { disk: FileDisk { stage: self.stage.clone(), cap: self.cap, writer: None } }
    }
}

impl Reader {
    pub closed spec fn body(&self) -> Seq<u8> {
        self.disk.model().body
    }

    /// see `fetch`
    pub fn fetch(&self, found: &Found, out: &mut [u8]) -> (len: Result<usize, Fault>)
        requires
            fits(found.pieces@, self.body().len()),
            gathered(found.pieces@, self.body()).len() <= old(out)@.len() <= usize::MAX,
        ensures
            final(out)@.len() == old(out)@.len(),
            len matches Ok(len) ==> {
                let data = gathered(found.pieces@, self.body());
                len == data.len() && final(out)@.take(len as int) == data
            },
    {
        fetch(&self.disk, found, out)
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
        let stage = Stage::new(file);
        let writer = Some(Writer::start(&stage));
        Ok(FileDisk { stage, cap, writer })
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
}
