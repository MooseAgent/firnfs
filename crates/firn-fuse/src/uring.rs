//! one queue per CPU, one pinned thread each

use crate::abi::*;
use crate::request::{fixed_len, read};
use crate::session::{answer, Serve, MAX_IO};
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
const LANES: usize = 4;

/// requests a thread holds
const DEPTH: usize = 1;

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

    /// moves this much data: the work outweighs where the caller wakes
    fn heavy(&self) -> bool {
        let header: InHeader = read(&self.header.in_out).expect("header fits");
        let asked = match header.opcode {
            READ => read::<ReadIn>(&self.header.op_in).map_or(0, |args| args.size),
            _ => self.header.ent.payload_sz,
        };
        asked as usize >= HEAVY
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

/// returns when connection is gone: count, and error if any
fn work<S: Serve>(
    dev: RawFd,
    qid: u16,
    server: &S,
    carries: &AtomicBool,
    post: &Post,
) -> (u64, io::Result<()>) {
    let mut served = 0;
    let mut run = || -> io::Result<()> {
        pin(qid as usize);
        let mut ring = Ring::open(2 * DEPTH as u32)?;
        // leaving the idle class takes the privilege that weight takes
        if outweigh() {
            // SAFETY: plain call
            post.tid.store(unsafe { libc::gettid() }, Ordering::Relaxed);
            classed(0, libc::SCHED_IDLE);
        }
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
                    _ if gone(dev) => return Ok(()),
                    errno => return Err(io::Error::from_raw_os_error(errno)),
                }
                let entry = &mut entries[cqe.user_data as usize];
                let yields = post.tid.load(Ordering::Relaxed) != 0;
                let heavy = yields && entry.heavy();
                if heavy {
                    classed(0, libc::SCHED_OTHER);
                }
                entry.answer(server, &mut aside);
                // back before the reply: the caller wakes in place
                if heavy && post.yields() {
                    classed(0, libc::SCHED_IDLE);
                }
                carries.store(true, Ordering::Relaxed);
                served += 1;
                post.served.store(served, Ordering::Relaxed);
                post.rise();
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

/// kernel uses `/dev/fuse` until every queue registers. `carries`: set
/// once a request came by a queue. `queues` end with the connection
pub(crate) fn spawn<'a, S: Serve>(
    queues: &'a thread::Scope<'a, '_>,
    dev: RawFd,
    server: &'a S,
    carries: &'a AtomicBool,
    all: &Posts,
    required: bool,
) {
    let posts: Vec<Arc<Post>> = (0..LANES * possible_cpus())
        .map(|_| Arc::default())
        .collect();
    for (lane, post) in posts.iter().enumerate() {
        let post = Arc::clone(post);
        let qid = (lane / LANES) as u16;
        queues.spawn(move || {
            let done = work(dev, qid, server, carries, &post);
            post.gone.store(true, Ordering::Relaxed);
            match done {
                (_, Ok(())) => {}
                (0, Err(e)) if !required => {
                    server.say(&format!(
                        "requests go over /dev/fuse: io_uring queue {qid} did not start: {e}"
                    ));
                }
                (_, Err(e)) => {
                    // kernel has no other path to this queue
                    server.say(&format!(
                        "io_uring queue {qid} failed, and its requests have no other way here: {e}"
                    ));
                    std::process::abort();
                }
            }
        });
    }
    let _ = all.0.set(posts.clone());
    thread::spawn(move || watch(posts));
}
