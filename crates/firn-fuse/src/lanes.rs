//! memory each queue thread has in common with the kernel. a request
//! stays in it when the process that had it is gone

use crate::abi::UringReqHeader;
use crate::session::MAX_IO;
use std::io;
use std::mem::size_of;
use std::os::fd::{AsRawFd, FromRawFd, OwnedFd};
use std::ptr::{self, NonNull};
use std::sync::atomic::{AtomicU32, Ordering};

/// kernel keeps the addresses it was given: the next process needs this
/// memory at the same ones. far below where Linux puts anything itself
const BASE: usize = 0x10_0000_0000;

/// a page, whatever its size
const HEAD: usize = 64 << 10;
const SLOT: usize = HEAD + MAX_IO;

#[repr(C)]
struct Head {
    request: UringReqHeader,
    /// read and not answered: whoever has the memory next does it
    held: AtomicU32,
}
const _: () = assert!(size_of::<Head>() <= HEAD);

pub(crate) struct Lanes {
    memory: OwnedFd,
    base: NonNull<u8>,
    count: usize,
}

// SAFETY: plain shared memory. `slot` says who may touch what
unsafe impl Send for Lanes {}
// SAFETY: same
unsafe impl Sync for Lanes {}

impl Lanes {
    pub fn new(count: usize) -> io::Result<Lanes> {
        // SAFETY: a name, and a descriptor nobody else has
        let memory = unsafe {
            match libc::memfd_create(c"firnfs-requests".as_ptr(), libc::MFD_CLOEXEC) {
                -1 => return Err(io::Error::last_os_error()),
                fd => OwnedFd::from_raw_fd(fd),
            }
        };
        // SAFETY: plain call. pages come when touched
        if unsafe { libc::ftruncate(memory.as_raw_fd(), (count * SLOT) as i64) } != 0 {
            return Err(io::Error::last_os_error());
        }
        // a second server in one process: it has no successor
        Lanes::map(&memory, count, libc::MAP_FIXED_NOREPLACE)
            .or_else(|_| Lanes::map(&memory, count, 0))
            .map(|base| Lanes {
                memory,
                base,
                count,
            })
    }

    /// of the process this one follows
    pub fn inherit(memory: OwnedFd) -> io::Result<Lanes> {
        // SAFETY: plain call
        let len = unsafe { libc::lseek(memory.as_raw_fd(), 0, libc::SEEK_END) };
        let count = len.max(0) as usize / SLOT;
        let base = Lanes::map(&memory, count, libc::MAP_FIXED_NOREPLACE)?;
        Ok(Lanes {
            memory,
            base,
            count,
        })
    }

    fn map(memory: &OwnedFd, count: usize, how: libc::c_int) -> io::Result<NonNull<u8>> {
        let hint = match how {
            0 => 0,
            _ => BASE,
        };
        // SAFETY: a new mapping, over none that is there
        let at = unsafe {
            libc::mmap(
                hint as *mut _,
                count * SLOT,
                libc::PROT_READ | libc::PROT_WRITE,
                libc::MAP_SHARED | how,
                memory.as_raw_fd(),
                0,
            )
        };
        match at {
            libc::MAP_FAILED => Err(io::Error::last_os_error()),
            at => Ok(NonNull::new(at.cast()).expect("mmap returned null")),
        }
    }

    pub fn count(&self) -> usize {
        self.count
    }

    /// None: another process could not use it
    pub fn memory(&self) -> Option<&OwnedFd> {
        (self.base.as_ptr() as usize == BASE).then_some(&self.memory)
    }

    /// # Safety
    ///
    /// one at a time for each lane, and none after `self`
    pub unsafe fn slot(&self, lane: usize) -> Slot {
        assert!(lane < self.count);
        // SAFETY: inside the mapping, which is zero or what a slot left
        let (head, payload) = unsafe {
            let at = self.base.add(lane * SLOT);
            let payload = std::slice::from_raw_parts_mut(at.add(HEAD).as_ptr(), MAX_IO);
            (at.cast::<Head>(), payload)
        };
        let iov = Box::new([
            libc::iovec {
                iov_base: head.as_ptr().cast(),
                iov_len: size_of::<UringReqHeader>(),
            },
            libc::iovec {
                iov_base: payload.as_mut_ptr().cast(),
                iov_len: payload.len(),
            },
        ]);
        Slot { head, payload, iov }
    }
}

impl Drop for Lanes {
    fn drop(&mut self) {
        // SAFETY: own mapping, and no slot is left
        unsafe { libc::munmap(self.base.as_ptr().cast(), self.count * SLOT) };
    }
}

/// one queue thread's
pub(crate) struct Slot {
    head: NonNull<Head>,
    payload: &'static mut [u8],
    pub iov: Box<[libc::iovec; 2]>,
}

impl Slot {
    pub fn header(&mut self) -> &mut UringReqHeader {
        self.parts().0
    }

    pub fn parts(&mut self) -> (&mut UringReqHeader, &mut [u8]) {
        // SAFETY: this slot's own, and the kernel is done with it while
        // a request is here
        let header = unsafe { &mut (*self.head.as_ptr()).request };
        (header, self.payload)
    }

    fn mark(&self) -> &AtomicU32 {
        // SAFETY: this slot's own
        unsafe { &*ptr::addr_of!((*self.head.as_ptr()).held) }
    }

    pub fn held(&self) -> bool {
        self.mark().load(Ordering::Acquire) != 0
    }

    pub fn hold(&self, held: bool) {
        self.mark().store(held as u32, Ordering::Release);
    }
}
