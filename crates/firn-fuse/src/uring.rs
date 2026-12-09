//! FUSE over io_uring: one queue per CPU, each served by a thread pinned
//! to that CPU.

use crate::abi::*;
use crate::request::{fixed_len, read};
use crate::session::{answer, Serve, MAX_IO};
use std::io;
use std::mem::size_of;
use std::os::fd::RawFd;
use std::ptr::{self, NonNull};
use std::sync::atomic::{AtomicU32, Ordering};
use std::sync::Arc;
use std::thread;

/// Requests one queue can hold at once.
const DEPTH: usize = 4;

/// A request tail up to this size is copied aside so that the reply may
/// use the whole payload buffer. A longer tail is write data, whose reply
/// is a few bytes.
const ASIDE: usize = MIN_READ_BUFFER;

struct Ring {
    fd: RawFd,
    sq_tail: NonNull<AtomicU32>,
    sq_mask: u32,
    sq_array: NonNull<u32>,
    sqes: NonNull<Sqe>,
    cq_head: NonNull<AtomicU32>,
    cq_tail: NonNull<AtomicU32>,
    cq_mask: u32,
    cqes: NonNull<Cqe>,
    /// Entries pushed since the last `enter`.
    queued: u32,
}

fn map(fd: RawFd, len: usize, offset: i64) -> io::Result<NonNull<u8>> {
    let prot = libc::PROT_READ | libc::PROT_WRITE;
    // SAFETY: a fresh shared mapping of the ring descriptor; the kernel
    // validates `len` and `offset`.
    let at = unsafe {
        libc::mmap(
            ptr::null_mut(),
            len,
            prot,
            libc::MAP_SHARED | libc::MAP_POPULATE,
            fd,
            offset,
        )
    };
    match at {
        libc::MAP_FAILED => Err(io::Error::last_os_error()),
        at => Ok(NonNull::new(at.cast()).expect("mmap returned null")),
    }
}

impl Ring {
    fn open(entries: u32) -> io::Result<Ring> {
        let mut params = UringParams {
            flags: IORING_SETUP_SQE128,
            ..Default::default()
        };
        // SAFETY: `params` is the structure the call expects.
        let fd = unsafe { libc::syscall(libc::SYS_io_uring_setup, entries, &mut params) } as RawFd;
        if fd < 0 {
            return Err(io::Error::last_os_error());
        }
        let (sq, cq) = (params.sq_off, params.cq_off);
        let sq_ring = map(
            fd,
            sq.array as usize + params.sq_entries as usize * 4,
            IORING_OFF_SQ_RING,
        )?;
        let cq_ring = map(
            fd,
            cq.cqes as usize + params.cq_entries as usize * size_of::<Cqe>(),
            IORING_OFF_CQ_RING,
        )?;
        let sqes = map(
            fd,
            params.sq_entries as usize * size_of::<Sqe>(),
            IORING_OFF_SQES,
        )?;
        // SAFETY: the offsets come from the kernel and lie inside the
        // mappings made above, which live as long as the process.
        unsafe {
            Ok(Ring {
                fd,
                sq_tail: sq_ring.add(sq.tail as usize).cast(),
                sq_mask: sq_ring.add(sq.ring_mask as usize).cast::<u32>().read(),
                sq_array: sq_ring.add(sq.array as usize).cast(),
                sqes: sqes.cast(),
                cq_head: cq_ring.add(cq.head as usize).cast(),
                cq_tail: cq_ring.add(cq.tail as usize).cast(),
                cq_mask: cq_ring.add(cq.ring_mask as usize).cast::<u32>().read(),
                cqes: cq_ring.add(cq.cqes as usize).cast(),
                queued: 0,
            })
        }
    }

    /// Queues a command on the FUSE connection `dev`. The caller never
    /// queues more than the ring holds between two `enter` calls.
    fn push(
        &mut self,
        dev: RawFd,
        cmd_op: u32,
        iov: &[libc::iovec; 2],
        user_data: u64,
        req: UringCmdReq,
    ) {
        let mut sqe = Sqe {
            opcode: IORING_OP_URING_CMD,
            fd: dev,
            cmd_op,
            addr: iov.as_ptr() as u64,
            len: 2,
            user_data,
            ..Default::default()
        };
        // SAFETY: both are plain bytes and the command area is the larger.
        unsafe {
            sqe.cmd
                .as_mut_ptr()
                .cast::<UringCmdReq>()
                .write_unaligned(req)
        };
        // SAFETY: `slot` is masked into the ring. This thread is the only
        // writer, and the kernel reads the entry after the tail moves.
        unsafe {
            let tail = self.sq_tail.as_ref().load(Ordering::Relaxed);
            let slot = tail & self.sq_mask;
            self.sqes.add(slot as usize).write(sqe);
            self.sq_array.add(slot as usize).write(slot);
            self.sq_tail
                .as_ref()
                .store(tail.wrapping_add(1), Ordering::Release);
        }
        self.queued += 1;
    }

    /// Submits what was pushed and waits for a completion.
    fn enter(&mut self) -> io::Result<()> {
        loop {
            // SAFETY: plain syscall on our ring.
            let done = unsafe {
                libc::syscall(
                    libc::SYS_io_uring_enter,
                    self.fd,
                    self.queued,
                    1,
                    IORING_ENTER_GETEVENTS,
                    0,
                    0,
                )
            };
            match done {
                -1 if io::Error::last_os_error().kind() == io::ErrorKind::Interrupted => continue,
                -1 => return Err(io::Error::last_os_error()),
                done => {
                    self.queued -= done as u32;
                    return Ok(());
                }
            }
        }
    }

    fn pop(&mut self) -> Option<Cqe> {
        // SAFETY: `head` is masked into the ring; the kernel published
        // every entry below `tail`.
        unsafe {
            let head = self.cq_head.as_ref().load(Ordering::Relaxed);
            if head == self.cq_tail.as_ref().load(Ordering::Acquire) {
                return None;
            }
            let cqe = self.cqes.add((head & self.cq_mask) as usize).read();
            self.cq_head
                .as_ref()
                .store(head.wrapping_add(1), Ordering::Release);
            Some(cqe)
        }
    }
}

/// One slot of a queue: the buffers the kernel fills with a request and
/// reads the reply from. They must not move while registered.
struct Entry {
    header: Box<UringReqHeader>,
    payload: Box<[u8]>,
    iov: Box<[libc::iovec; 2]>,
}

impl Entry {
    fn new() -> Entry {
        // SAFETY: the header is plain bytes; zero is a value.
        let mut header: Box<UringReqHeader> = Box::new(unsafe { std::mem::zeroed() });
        let mut payload = vec![0u8; MAX_IO].into_boxed_slice();
        let iov = Box::new([
            libc::iovec {
                iov_base: (&mut *header as *mut UringReqHeader).cast(),
                iov_len: size_of::<UringReqHeader>(),
            },
            libc::iovec {
                iov_base: payload.as_mut_ptr().cast(),
                iov_len: payload.len(),
            },
        ]);
        Entry {
            header,
            payload,
            iov,
        }
    }

    /// Replaces the request in this entry with its reply.
    fn answer<S: Serve>(&mut self, server: &S, aside: &mut [u8; ASIDE]) {
        let header: InHeader = read(&self.header.in_out).expect("header fits");
        let fixed_len = fixed_len(header.opcode);
        let rest_len = (self.header.ent.payload_sz as usize).min(self.payload.len());
        let fixed = self.header.op_in;
        let fixed = &fixed[..fixed_len];
        let answered = if rest_len <= ASIDE {
            aside[..rest_len].copy_from_slice(&self.payload[..rest_len]);
            answer(
                server,
                &header,
                fixed,
                &aside[..rest_len],
                &mut self.payload,
            )
        } else {
            let answered = answer(server, &header, fixed, &self.payload[..rest_len], aside);
            let len = answered.map_or(0, |(_, len)| len);
            self.payload[..len].copy_from_slice(&aside[..len]);
            answered
        };
        let (error, len) = answered.unwrap_or((0, 0));
        let reply = OutHeader {
            len: (size_of::<OutHeader>() + len) as u32,
            error,
            unique: header.unique,
        };
        // SAFETY: `OutHeader` is plain bytes and shorter than `in_out`.
        unsafe {
            self.header
                .in_out
                .as_mut_ptr()
                .cast::<OutHeader>()
                .write_unaligned(reply)
        };
        self.header.ent.payload_sz = len as u32;
    }
}

fn pin(cpu: usize) {
    // SAFETY: `set` is a plain bit set, initialized by CPU_ZERO.
    unsafe {
        let mut set: libc::cpu_set_t = std::mem::zeroed();
        libc::CPU_ZERO(&mut set);
        libc::CPU_SET(cpu, &mut set);
        // A CPU that cannot be pinned to still gets its queue served.
        libc::sched_setaffinity(0, size_of::<libc::cpu_set_t>(), &set);
    }
}

/// Serves queue `qid`. Returns once the connection is gone, with how many
/// requests it answered and the error that ended it, if any.
fn work<S: Serve>(dev: RawFd, qid: u16, server: &S) -> (u64, io::Result<()>) {
    let mut served = 0;
    let mut run = || -> io::Result<()> {
        pin(qid as usize);
        let mut ring = Ring::open(2 * DEPTH as u32)?;
        let mut entries: Vec<Entry> = (0..DEPTH).map(|_| Entry::new()).collect();
        let mut aside = Box::new([0u8; ASIDE]);
        let command = |commit_id| UringCmdReq {
            commit_id,
            qid,
            ..Default::default()
        };
        for (index, entry) in entries.iter().enumerate() {
            ring.push(
                dev,
                URING_CMD_REGISTER,
                &entry.iov,
                index as u64,
                command(0),
            );
        }
        loop {
            ring.enter()?;
            while let Some(cqe) = ring.pop() {
                match -cqe.res {
                    0 => {}
                    libc::ENOTCONN | libc::ECANCELED => return Ok(()),
                    errno => return Err(io::Error::from_raw_os_error(errno)),
                }
                let entry = &mut entries[cqe.user_data as usize];
                entry.answer(server, &mut aside);
                served += 1;
                let commit = command(entry.header.ent.commit_id);
                ring.push(
                    dev,
                    URING_CMD_COMMIT_AND_FETCH,
                    &entry.iov,
                    cqe.user_data,
                    commit,
                );
            }
        }
    };
    let done = run();
    (served, done)
}

fn possible_cpus() -> usize {
    // The kernel wants one queue per possible CPU, which can be more than
    // are online. The file holds ranges like "0-7" or "0-3,8-11".
    let listed = std::fs::read_to_string("/sys/devices/system/cpu/possible").unwrap_or_default();
    let last = listed
        .trim()
        .rsplit([',', '-'])
        .next()
        .and_then(|last| last.parse::<usize>().ok());
    last.map_or_else(
        || thread::available_parallelism().map_or(1, |n| n.get()),
        |last| last + 1,
    )
}

/// Starts one worker per queue. Until every queue has registered, and for
/// good if one cannot, the kernel keeps using `/dev/fuse`. With `required`,
/// a queue that cannot register ends the process instead.
pub(crate) fn spawn<S: Serve>(dev: RawFd, server: &Arc<S>, required: bool) {
    for qid in 0..possible_cpus() as u16 {
        let server = Arc::clone(server);
        thread::spawn(move || match work(dev, qid, &*server) {
            (_, Ok(())) => {}
            (0, Err(e)) if !required => eprintln!("firnfs: io_uring queue {qid} not used: {e}"),
            (_, Err(e)) => {
                // The kernel has no other path to this queue's requests.
                eprintln!("firnfs: io_uring queue {qid} failed: {e}");
                std::process::abort();
            }
        });
    }
}
