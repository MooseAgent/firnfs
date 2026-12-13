//! one queue per CPU, one pinned thread each

use crate::abi::*;
use crate::request::{fixed_len, read};
use crate::session::{answer, Serve, MAX_IO};
use std::io;
use std::mem::size_of;
use std::os::fd::RawFd;
use std::ptr::{self, NonNull};
use std::sync::atomic::{AtomicBool, AtomicU32, Ordering};
use std::sync::Arc;
use std::thread;

/// requests per queue
const DEPTH: usize = 4;

/// tail this short is copied aside: reply gets the buffer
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
    /// since last `enter`
    queued: u32,
}

fn map(fd: RawFd, len: usize, offset: i64) -> io::Result<NonNull<u8>> {
    let prot = libc::PROT_READ | libc::PROT_WRITE;
    // SAFETY: fresh shared mapping. kernel validates len and offset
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
        // SAFETY: `params` is what the call expects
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
        // SAFETY: kernel's offsets, inside mappings that live forever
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

    /// caller never queues more than the ring holds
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
        // SAFETY: plain bytes, command area is larger
        unsafe {
            sqe.cmd
                .as_mut_ptr()
                .cast::<UringCmdReq>()
                .write_unaligned(req)
        };
        // SAFETY: slot masked. sole writer. kernel reads after tail moves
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

    fn enter(&mut self) -> io::Result<()> {
        loop {
            // SAFETY: plain syscall on own ring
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
        // SAFETY: head masked. kernel published all below tail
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

/// buffers must not move while registered
struct Entry {
    header: Box<UringReqHeader>,
    payload: Box<[u8]>,
    iov: Box<[libc::iovec; 2]>,
}

impl Entry {
    fn new() -> Entry {
        // SAFETY: plain bytes, zero is valid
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
        // SAFETY: plain bytes, shorter than `in_out`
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
    // SAFETY: plain bit set, CPU_ZERO first
    unsafe {
        let mut set: libc::cpu_set_t = std::mem::zeroed();
        libc::CPU_ZERO(&mut set);
        libc::CPU_SET(cpu, &mut set);
        // unpinnable CPU still gets its queue served
        libc::sched_setaffinity(0, size_of::<libc::cpu_set_t>(), &set);
    }
}

/// nice value of a queue thread
const WEIGHT: libc::c_int = -10;

/// heavier than callers: they stay queued here, wake in place
fn outweigh() {
    // SAFETY: plain call. refused without CAP_SYS_NICE: weight stays
    unsafe {
        libc::setpriority(libc::PRIO_PROCESS, 0, WEIGHT);
    }
}

/// returns when connection is gone: count, and error if any
fn work<S: Serve>(dev: RawFd, qid: u16, server: &S, carries: &AtomicBool) -> (u64, io::Result<()>) {
    let mut served = 0;
    let mut run = || -> io::Result<()> {
        pin(qid as usize);
        outweigh();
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
                carries.store(true, Ordering::Relaxed);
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
    // one queue per possible CPU, not online. ranges like "0-3,8-11"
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

/// kernel uses `/dev/fuse` until every queue registers.
/// set once a request came by a queue
pub(crate) fn spawn<S: Serve>(dev: RawFd, server: &Arc<S>, required: bool) -> Arc<AtomicBool> {
    let carries = Arc::new(AtomicBool::new(false));
    for qid in 0..possible_cpus() as u16 {
        let (server, carries) = (Arc::clone(server), Arc::clone(&carries));
        thread::spawn(move || match work(dev, qid, &*server, &carries) {
            (_, Ok(())) => {}
            (0, Err(e)) if !required => eprintln!("firnfs: io_uring queue {qid} not used: {e}"),
            (_, Err(e)) => {
                // kernel has no other path to this queue
                eprintln!("firnfs: io_uring queue {qid} failed: {e}");
                std::process::abort();
            }
        });
    }
    carries
}
