//! one queue per CPU, one pinned thread each

use crate::abi::*;
use crate::gate::Gate;
use crate::lanes::{Lanes, Slot};
use crate::later::LOOK;
use crate::request::{fixed_len, read};
use crate::session::{answer, Answer, Serve};
use std::fs;
use std::io;
use std::mem::size_of;
use std::os::fd::RawFd;
use std::ptr::{self, NonNull};
use std::sync::atomic::{AtomicBool, AtomicI32, AtomicU32, AtomicU64, Ordering};
use std::sync::{Arc, OnceLock};
use std::thread;
use std::time::{Duration, Instant};

/// threads per queue, a ring and one request each. a thread that
/// sleeps on the device holds no request another could serve
pub const LANES: usize = 4;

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

/// the ring, and where its parts are
fn setup(entries: u32) -> io::Result<(RawFd, UringParams)> {
    let mut params = UringParams {
        flags: IORING_SETUP_SQE128,
        ..Default::default()
    };
    // SAFETY: `params` is what the call expects
    match unsafe { libc::syscall(libc::SYS_io_uring_setup, entries, &mut params) } {
        -1 => Err(io::Error::last_os_error()),
        fd => Ok((fd as RawFd, params)),
    }
}

/// this process can make a ring: no seccomp filter or sysctl forbids it
pub(crate) fn allowed() -> io::Result<()> {
    let (fd, _) = setup(2)?;
    // SAFETY: ours alone
    unsafe { libc::close(fd) };
    Ok(())
}

impl Ring {
    fn open(entries: u32) -> io::Result<Ring> {
        let (fd, params) = setup(entries)?;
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
    fn push(&mut self, dev: RawFd, cmd_op: u32, iov: &[libc::iovec; 2], req: UringCmdReq) {
        let mut sqe = Sqe {
            opcode: IORING_OP_URING_CMD,
            fd: dev,
            cmd_op,
            addr: iov.as_ptr() as u64,
            len: 2,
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

impl Slot {
    /// moves this much data: the work outweighs where the caller wakes
    fn heavy(&mut self) -> bool {
        let request = self.header();
        let header: InHeader = read(&request.in_out).expect("header fits");
        let asked = match header.opcode {
            READ => read::<ReadIn>(&request.op_in).map_or(0, |args| args.size),
            _ => request.ent.payload_sz,
        };
        asked as usize >= HEAVY
    }

    /// queues what takes the reply away and brings the next request
    fn commit(&mut self, ring: &mut Ring, dev: RawFd, qid: u16) {
        let command = UringCmdReq {
            commit_id: self.header().ent.commit_id,
            qid,
            ..Default::default()
        };
        ring.push(dev, URING_CMD_COMMIT_AND_FETCH, &self.iov, command);
    }

    fn answer<S: Serve>(&mut self, server: &S, aside: &mut [u8; ASIDE]) {
        let (request, payload) = self.parts();
        let header: InHeader = read(&request.in_out).expect("header fits");
        let rest_len = (request.ent.payload_sz as usize).min(payload.len());
        let fixed = &request.op_in[..fixed_len(header.opcode)];
        server.admit(header.opcode, rest_len);
        let short = rest_len <= ASIDE;
        if short {
            aside[..rest_len].copy_from_slice(&payload[..rest_len]);
        }
        let came = Instant::now();
        let (error, len) = loop {
            let (rest, reply) = match short {
                true => (&aside[..rest_len], &mut *payload),
                false => (&payload[..rest_len], &mut aside[..]),
            };
            match answer(server, &header, fixed, rest, reply, came.elapsed()) {
                Answer::Reply(error, len) => break (error, len),
                Answer::Silence => break (0, 0),
                Answer::Later => thread::sleep(LOOK),
            }
        };
        if !short {
            payload[..len].copy_from_slice(&aside[..len]);
        }
        let reply = OutHeader {
            len: (size_of::<OutHeader>() + len) as u32,
            error,
            unique: header.unique,
        };
        // SAFETY: plain bytes, shorter than `in_out`
        unsafe {
            request
                .in_out
                .as_mut_ptr()
                .cast::<OutHeader>()
                .write_unaligned(reply)
        };
        request.ent.payload_sz = len as u32;
    }
}

/// this thread to one CPU. false: it cannot be there
pub fn pin(cpu: usize) -> bool {
    // SAFETY: plain bit set, CPU_ZERO first
    unsafe {
        let mut set: libc::cpu_set_t = std::mem::zeroed();
        libc::CPU_ZERO(&mut set);
        libc::CPU_SET(cpu, &mut set);
        libc::sched_setaffinity(0, size_of::<libc::cpu_set_t>(), &set) == 0
    }
}

/// nice value of a queue thread when it does not yield
const WEIGHT: libc::c_int = -10;

/// false: refused, no CAP_SYS_NICE
fn outweigh() -> bool {
    // SAFETY: plain call
    unsafe { libc::setpriority(libc::PRIO_PROCESS, 0, WEIGHT) == 0 }
}

/// failure: class stays
fn classed(tid: libc::pid_t, policy: libc::c_int) {
    let priority = libc::sched_param { sched_priority: 0 };
    // SAFETY: plain call on a thread of this process
    unsafe {
        libc::sched_setscheduler(tid, policy, &priority);
    }
}

/// a request that carries this much is served in the normal class:
/// a yielding thread could be kept off its core for the whole of it
const HEAVY: usize = 64 << 10;

/// what the watchdog sees of one queue thread
#[derive(Default)]
struct Post {
    /// 0: thread never yields
    tid: AtomicI32,
    served: AtomicU64,
    gone: AtomicBool,
    /// watchdog keeps it in the normal class for now
    firm: AtomicBool,
    /// so does work of the server's own
    held: AtomicBool,
    /// and having nothing to do: nobody would see it starve then
    resting: AtomicBool,
}

impl Post {
    fn yields(&self) -> bool {
        !self.firm.load(Ordering::Relaxed)
            && !self.held.load(Ordering::Relaxed)
            && !self.resting.load(Ordering::Relaxed)
    }

    fn rest(&self) {
        self.resting.store(true, Ordering::SeqCst);
        self.class();
        // a request came meanwhile, and `rise` was first
        if !self.resting.load(Ordering::SeqCst) {
            self.class();
        }
    }

    fn rise(&self) {
        if self.resting.load(Ordering::Relaxed) {
            self.resting.store(false, Ordering::SeqCst);
            self.class();
        }
    }

    fn class(&self) {
        let policy = match self.yields() {
            true => libc::SCHED_IDLE,
            false => libc::SCHED_OTHER,
        };
        match self.tid.load(Ordering::Relaxed) {
            0 => {}
            tid => classed(tid, policy),
        }
    }
}

/// of every queue thread, once there are any
#[derive(Default)]
pub(crate) struct Posts(OnceLock<Vec<Arc<Post>>>);

impl Posts {
    fn hold(&self, held: bool) {
        for post in self.0.get().into_iter().flatten() {
            post.held.store(held, Ordering::Relaxed);
            post.class();
        }
    }
}

/// see `Kernel::long_work`
pub struct LongWork(Arc<Posts>);

impl LongWork {
    pub(crate) fn begin(posts: Arc<Posts>) -> LongWork {
        posts.hold(true);
        LongWork(posts)
    }
}

impl Drop for LongWork {
    fn drop(&mut self) {
        self.0.hold(false);
    }
}

/// how often the watchdog looks at a queue thread that serves requests
const PERIOD: Duration = Duration::from_millis(25);
/// periods without a request served before it stops looking
const QUIET: u32 = 40;
/// shortest and longest stay in the normal class
const FIRM: (Duration, Duration) = (Duration::from_millis(200), Duration::from_secs(64));
/// yielding this long without starving: the next stay is the shortest
const CALM: Duration = Duration::from_secs(1);

/// (nanoseconds spent waiting for the core, times given it)
fn waited(tid: libc::pid_t) -> Option<(u64, u64)> {
    let text = fs::read_to_string(format!("/proc/self/task/{tid}/schedstat")).ok()?;
    let mut fields = text.split_whitespace().skip(1).map(str::parse::<u64>);
    Some((fields.next()?.ok()?, fields.next()?.ok()?))
}

fn runnable(tid: libc::pid_t) -> bool {
    let stat = fs::read_to_string(format!("/proc/self/task/{tid}/stat")).unwrap_or_default();
    (stat.rsplit(')').next()).is_some_and(|rest| rest.trim_start().starts_with('R'))
}

enum Standing {
    /// idle class. what `waited` said a period ago
    Yielding(Option<(u64, u64)>),
    /// normal class until then
    Firm(Instant),
}

struct Watched {
    standing: Standing,
    since: Instant,
    stay: Duration,
    served: u64,
    quiet: u32,
}

impl Watched {
    fn look(&mut self, post: &Post) {
        let tid = post.tid.load(Ordering::Relaxed);
        let served = post.served.load(Ordering::Relaxed);
        self.quiet = if served == self.served {
            self.quiet.saturating_add(1)
        } else {
            0
        };
        self.served = served;
        match &mut self.standing {
            Standing::Firm(until) if Instant::now() >= *until => {
                post.firm.store(false, Ordering::Relaxed);
                post.class();
                (self.standing, self.since) = (Standing::Yielding(None), Instant::now());
            }
            Standing::Firm(_) => {}
            Standing::Yielding(_) if tid == 0 => {}
            Standing::Yielding(seen) if self.quiet >= QUIET => {
                *seen = None;
                if !post.resting.load(Ordering::Relaxed) {
                    post.rest();
                }
            }
            Standing::Yielding(seen) => {
                let now = waited(tid);
                let starved = match (*seen, now) {
                    // never given the core: no wait was counted yet
                    (Some((_, turns)), Some((_, again))) if turns == again => runnable(tid),
                    // half of the time is normal: the caller has the core
                    (Some((before, _)), Some((after, _))) => {
                        after - before > PERIOD.as_nanos() as u64 * 4 / 5
                    }
                    _ => false,
                };
                *seen = now;
                if starved {
                    post.firm.store(true, Ordering::Relaxed);
                    classed(tid, libc::SCHED_OTHER);
                    let calm = self.since.elapsed() > CALM;
                    self.stay = if calm {
                        FIRM.0
                    } else {
                        (2 * self.stay).min(FIRM.1)
                    };
                    self.standing = Standing::Firm(Instant::now() + self.stay);
                }
            }
        }
    }
}

/// queue threads yield their core to any other task: a caller then
/// wakes where its reply was written. one that starves stops yielding
fn watch(posts: Vec<Arc<Post>>) {
    let fresh = || Watched {
        standing: Standing::Yielding(None),
        since: Instant::now(),
        stay: FIRM.0,
        served: 0,
        quiet: 0,
    };
    let mut all: Vec<Watched> = posts.iter().map(|_| fresh()).collect();
    while !posts.iter().all(|post| post.gone.load(Ordering::Relaxed)) {
        thread::sleep(PERIOD);
        (posts.iter().zip(&mut all)).for_each(|(post, watched)| watched.look(post));
    }
}

/// unmounted. what a command returns then depends on how far that is
fn gone(dev: RawFd) -> bool {
    let mut poll = libc::pollfd {
        fd: dev,
        events: 0,
        revents: 0,
    };
    // SAFETY: one live entry
    unsafe { libc::poll(&mut poll, 1, 0) == 1 && poll.revents & libc::POLLERR != 0 }
}

/// what every queue thread works with
pub(crate) struct Line<'a, S> {
    pub dev: RawFd,
    pub server: &'a S,
    pub lanes: &'a Lanes,
    pub gate: &'a Gate,
    /// set once a request came by a queue
    pub carries: &'a AtomicBool,
}

/// returns when connection is gone: count, and error if any
fn work<S: Serve>(line: &Line<S>, lane: usize, post: &Post) -> (u64, io::Result<()>) {
    let qid = (lane / LANES) as u16;
    let mut served = 0;
    let mut run = || -> io::Result<()> {
        // unpinnable CPU still gets its queue served
        pin(qid as usize);
        let mut ring = Ring::open(2)?;
        // leaving the idle class takes the privilege that weight takes
        if outweigh() {
            // SAFETY: plain call
            post.tid.store(unsafe { libc::gettid() }, Ordering::Relaxed);
            classed(0, libc::SCHED_IDLE);
        }
        // SAFETY: a lane has one thread, and `lanes` is there after it
        let mut slot = unsafe { line.lanes.slot(lane) };
        let mut aside = Box::new([0u8; ASIDE]);
        // left by the process before this one: the kernel has the slot
        let mut inherited = slot.held();
        if !inherited {
            let command = UringCmdReq {
                qid,
                ..Default::default()
            };
            ring.push(line.dev, URING_CMD_REGISTER, &slot.iov, command);
        }
        loop {
            if !inherited {
                ring.enter()?;
                match ring.pop().map(|cqe| -cqe.res) {
                    None => continue,
                    Some(0) => {}
                    Some(_) if gone(line.dev) => return Ok(()),
                    Some(errno) => return Err(io::Error::from_raw_os_error(errno)),
                }
                if line.gate.is_shut() {
                    slot.hold(true);
                    line.gate.pass(lane);
                }
            }
            if slot.held() {
                slot.hold(false);
            }
            inherited = false;
            let yields = post.tid.load(Ordering::Relaxed) != 0;
            let heavy = yields && slot.heavy();
            if heavy {
                classed(0, libc::SCHED_OTHER);
            }
            slot.answer(line.server, &mut aside);
            // back before the reply: the caller wakes in place
            if heavy && post.yields() {
                classed(0, libc::SCHED_IDLE);
            }
            line.carries.store(true, Ordering::Relaxed);
            served += 1;
            post.served.store(served, Ordering::Relaxed);
            post.rise();
            slot.commit(&mut ring, line.dev, qid);
        }
    };
    let done = run();
    (served, done)
}

/// one queue per possible CPU, not online
pub(crate) fn lanes() -> usize {
    LANES * possible_cpus()
}

/// as the kernel lists them: "0-3,8-11"
fn listed(which: &str) -> Option<Vec<(usize, usize)>> {
    let text = fs::read_to_string(format!("/sys/devices/system/cpu/{which}")).ok()?;
    (text.trim().split(','))
        .map(|range| {
            let (first, last) = range.split_once('-').unwrap_or((range, range));
            Some((first.parse().ok()?, last.parse().ok()?))
        })
        .collect()
}

/// no request can come by its lane
pub(crate) fn offline(lane: usize) -> bool {
    let cpu = lane / LANES;
    listed("online").is_some_and(|on| {
        !on.iter()
            .any(|(first, last)| (*first..=*last).contains(&cpu))
    })
}

fn possible_cpus() -> usize {
    let last = listed("possible").and_then(|all| all.last().copied());
    last.map_or_else(
        || thread::available_parallelism().map_or(1, |n| n.get()),
        |(_, last)| last + 1,
    )
}

/// kernel holds every request until all queues stand. `queues` end with
/// the connection
pub(crate) fn spawn<'a, S: Serve>(
    queues: &'a thread::Scope<'a, '_>,
    line: &'a Line<'a, S>,
    all: &Posts,
) {
    let posts: Vec<Arc<Post>> = (0..line.lanes.count()).map(|_| Arc::default()).collect();
    for (lane, post) in posts.iter().enumerate() {
        let post = Arc::clone(post);
        queues.spawn(move || {
            let done = work(line, lane, &post);
            post.gone.store(true, Ordering::Relaxed);
            let qid = lane / LANES;
            if let (_, Err(e)) = done {
                // kernel has no other path to this queue
                line.server.say(&format!(
                    "io_uring queue {qid} failed, and its requests have no other way here: {e}"
                ));
                std::process::abort();
            }
        });
    }
    let _ = all.0.set(posts.clone());
    thread::spawn(move || watch(posts));
}
