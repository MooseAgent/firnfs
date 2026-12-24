//! handshake, and `/dev/fuse` transport

use crate::abi::*;
use crate::gate::Gate;
use crate::lanes::Lanes;
use crate::later::Later;
use crate::request::{decode, fixed_len, read, Errno, Op, Out, LATER};
use crate::uring::{self, Line, LongWork, Posts};
use std::cell::Cell;
use std::collections::VecDeque;
use std::fmt::{self, Display, Formatter};
use std::io;
use std::mem::{self, size_of, zeroed};
use std::os::fd::{AsRawFd, OwnedFd, RawFd};
use std::panic::{catch_unwind, AssertUnwindSafe};
use std::sync::atomic::{AtomicBool, AtomicI32, Ordering};
use std::sync::{Arc, Mutex, OnceLock};
use std::thread;
use std::time::{Duration, Instant};

pub const MAX_IO: usize = 1 << 20;

/// requests in flight that no program waits for: writeback, readahead
pub(crate) const MAX_BACKGROUND: u16 = 16;

#[derive(Clone, Copy, Default)]
pub struct Options {
    /// fail if io_uring unavailable
    pub require_io_uring: bool,
}

pub trait Serve: Send + Sync + 'static {
    /// reply body is what went into `out`
    fn serve(&self, header: &InHeader, op: Op<'_>, out: &mut Out<'_>) -> Result<(), Errno>;

    /// before `serve`, with the length of what the request carries.
    /// false: not yet, and it is asked again. so many wait `before` it
    fn admits(&self, _opcode: u32, _len: usize, _before: usize) -> bool {
        true
    }

    /// waits until it does
    fn admit(&self, _opcode: u32, _len: usize) {}

    /// once, before first request
    fn attach(&self, _kernel: Kernel) {}

    /// every request, unknown opcodes too
    fn served(&self, _opcode: u32, _took: Duration) {}

    /// a request ended in a panic, and fails with EIO
    fn panicked(&self) {}

    /// for whoever runs the server
    fn say(&self, text: &str) {
        eprintln!("{text}");
    }
}

/// the server's end of a mount. another process can go on with it, see
/// `Kernel::hold`
pub struct Connection {
    device: OwnedFd,
    /// Some: a process before this one began, and had these if requests
    /// come by io_uring
    begun: Option<Option<Lanes>>,
}

/// of a new mount
impl From<OwnedFd> for Connection {
    fn from(device: OwnedFd) -> Connection {
        let begun = None;
        Connection { device, begun }
    }
}

impl Connection {
    /// with what `Held` had, in the process that follows
    pub fn inherit(device: OwnedFd, requests: Option<OwnedFd>) -> io::Result<Connection> {
        let begun = Some(requests.map(Lanes::inherit).transpose()?);
        Ok(Connection { device, begun })
    }
}

/// how to stop the threads that serve
#[derive(Default)]
struct Stopping {
    gate: Gate,
    /// queue threads come first at the gate
    lanes: OnceLock<usize>,
    /// None: another process could not use it
    requests: OnceLock<Option<RawFd>>,
    /// thread ids, for a signal that ends their wait for a request
    readers: [AtomicI32; READERS],
}

/// for what the server says unasked
#[derive(Clone)]
pub struct Kernel {
    dev: RawFd,
    posts: Arc<Posts>,
    stopping: Arc<Stopping>,
}

/// nobody serves, and every request waits where the next process finds
/// it. dropped: this process goes on
pub struct Held {
    stopping: Arc<Stopping>,
    pub device: RawFd,
    /// memory the kernel puts requests into, for io_uring
    pub requests: Option<RawFd>,
}

impl Drop for Held {
    fn drop(&mut self) {
        self.stopping.gate.shut(false);
    }
}

/// between two looks at who has not stopped yet
const GLANCE: Duration = Duration::from_millis(1);

impl Kernel {
    /// stops serving, between requests. an idle queue has a place free,
    /// and the kernel would give it a request whose server is gone:
    /// `fill` makes requests from every CPU, as many as `LANES`, and
    /// does not wait for them
    pub fn hold(
        &self,
        fill: impl FnOnce() -> io::Result<()>,
        patience: Duration,
    ) -> io::Result<Held> {
        let Stopping {
            gate,
            lanes,
            requests,
            readers,
        } = &*self.stopping;
        let (Some(lanes), Some(requests)) = (lanes.get(), requests.get()) else {
            return Err(io::Error::other("nothing is served yet"));
        };
        if *lanes > 0 && requests.is_none() {
            return Err(io::Error::other("no other process can have its requests"));
        }
        gate.shut(true);
        let held = Held {
            stopping: self.stopping.clone(),
            device: self.dev,
            requests: *requests,
        };
        if *lanes > 0 {
            fill()?;
        }
        let start = Instant::now();
        loop {
            let mut late = gate.missing(GLANCE);
            late.retain(|who| who >= lanes || !uring::offline(*who));
            if late.is_empty() {
                return Ok(held);
            }
            if start.elapsed() > patience {
                return Err(io::Error::from(io::ErrorKind::TimedOut));
            }
            for reader in late.iter().filter_map(|who| who.checked_sub(*lanes)) {
                // SAFETY: plain call. a thread that is gone gets nothing
                unsafe {
                    let tid = readers[reader].load(Ordering::Relaxed);
                    libc::syscall(libc::SYS_tgkill, libc::getpid(), tid, WAKE);
                }
            }
        }
    }

    /// queue threads yield their core to any other task. not to the
    /// server's own long work, while the guard is there
    pub fn long_work(&self) -> LongWork {
        LongWork::begin(self.posts.clone())
    }

    /// kernel drops the name and all below
    pub fn forget_name(&self, parent: u64, name: &[u8]) -> io::Result<()> {
        let head = NotifyInvalEntryOut {
            parent,
            namelen: name.len() as u32,
            flags: 0,
        };
        let mut body = vec![0u8; size_of::<NotifyInvalEntryOut>()];
        Out::new(&mut body)
            .put(&head)
            .map_err(io::Error::from_raw_os_error)?;
        body.extend_from_slice(name);
        body.push(0);
        self.notify(NOTIFY_INVAL_ENTRY, &body)
    }

    /// kernel asks attributes again. pages stay
    pub fn forget_attr(&self, ino: u64) -> io::Result<()> {
        let head = NotifyInvalInodeOut {
            ino,
            off: -1,
            len: 0,
        };
        let mut body = [0u8; size_of::<NotifyInvalInodeOut>()];
        Out::new(&mut body)
            .put(&head)
            .map_err(io::Error::from_raw_os_error)?;
        self.notify(NOTIFY_INVAL_INODE, &body)
    }

    fn notify(&self, code: i32, body: &[u8]) -> io::Result<()> {
        match send(self.dev, 0, code, body) {
            // nothing was cached
            Err(e) if e.raw_os_error() == Some(libc::ENOENT) => Ok(()),
            done => done,
        }
    }
}

thread_local! {
    /// a request, that came so long ago
    static SERVES: Cell<Option<Duration>> = const { Cell::new(None) };
}

/// a panic on this thread is one request's, see `Serve::panicked`
pub fn serves() -> bool {
    SERVES.get().is_some()
}

/// the request that this thread serves, for `LATER`
pub fn waited() -> Duration {
    SERVES.get().unwrap_or_default()
}

pub(crate) enum Answer {
    /// error field, and length of the body
    Reply(i32, usize),
    /// none is wanted
    Silence,
    Later,
}

pub(crate) fn answer<S: Serve>(
    server: &S,
    header: &InHeader,
    fixed: &[u8],
    rest: &[u8],
    reply: &mut [u8],
    waited: Duration,
) -> Answer {
    let Some(op) = decode(header.opcode, fixed, rest) else {
        return Answer::Reply(-libc::EIO, 0);
    };
    let start = Instant::now();
    SERVES.set(Some(waited));
    let answered = match op {
        Op::Other if header.opcode == INTERRUPT => Answer::Silence,
        Op::Other => Answer::Reply(-libc::ENOSYS, 0),
        op => {
            let wants_reply = op.wants_reply();
            let mut out = Out::new(reply);
            // what it may leave half done is the server's to judge
            let serve = AssertUnwindSafe(|| server.serve(header, op, &mut out));
            let done = catch_unwind(serve).unwrap_or_else(|_| {
                server.panicked();
                Err(libc::EIO)
            });
            match done {
                Err(LATER) => Answer::Later,
                _ if !wants_reply => Answer::Silence,
                Ok(()) => Answer::Reply(0, out.len()),
                Err(errno) => Answer::Reply(-errno, 0),
            }
        }
    };
    SERVES.set(None);
    if !matches!(answered, Answer::Later) {
        server.served(header.opcode, start.elapsed());
    }
    answered
}

fn send(dev: RawFd, unique: u64, error: i32, body: &[u8]) -> io::Result<()> {
    let header = OutHeader {
        len: (size_of::<OutHeader>() + body.len()) as u32,
        error,
        unique,
    };
    let iov = [
        libc::iovec {
            iov_base: (&header as *const OutHeader as *mut OutHeader).cast(),
            iov_len: size_of::<OutHeader>(),
        },
        libc::iovec {
            iov_base: body.as_ptr() as *mut _,
            iov_len: body.len(),
        },
    ];
    // SAFETY: live buffers of stated lengths, read only
    match unsafe { libc::writev(dev, iov.as_ptr(), 2) } {
        // ENOENT: interrupted, kernel no longer wants it
        -1 if io::Error::last_os_error().raw_os_error() != Some(libc::ENOENT) => {
            Err(io::Error::last_os_error())
        }
        _ => Ok(()),
    }
}

/// why requests stay on `/dev/fuse`
enum Stays {
    NotOffered,
    Refused(io::Error),
}

const SLOWER: &str =
    "requests go over /dev/fuse, which makes small files several times slower than io_uring";

impl Display for Stays {
    fn fmt(&self, out: &mut Formatter) -> fmt::Result {
        match self {
            Stays::NotOffered => write!(out, "{SLOWER}; on Linux 6.14 or later, before mounting: echo Y > /sys/module/fuse/parameters/enable_uring"),
            Stays::Refused(e) => write!(out, "{SLOWER}: this process may not use io_uring ({e}); see the sysctl kernel.io_uring_disabled, and in a container its seccomp profile"),
        }
    }
}

/// Ok: requests move to io_uring
fn init(
    dev: RawFd,
    header: &InHeader,
    body: &[u8],
    options: Options,
) -> io::Result<Result<(), Stays>> {
    let asked = read::<InitIn>(body)
        .filter(|asked| asked.major == KERNEL_VERSION && asked.minor >= MIN_MINOR_VERSION);
    let Some(asked) = asked else {
        send(dev, header.unique, -libc::EPROTO, &[])?;
        return Err(io::Error::other("kernel FUSE protocol is older than 7.36"));
    };
    let offered = asked.flags as u64 | (asked.flags2 as u64) << 32;
    // kernel owns size and times; listings checked by mtime
    let wanted = ASYNC_READ
        | BIG_WRITES
        | AUTO_INVAL_DATA
        | DO_READDIRPLUS
        | READDIRPLUS_AUTO
        | WRITEBACK_CACHE
        | PARALLEL_DIROPS
        | MAX_PAGES
        | CACHE_SYMLINKS
        | HANDLE_KILLPRIV_V2
        | INIT_EXT
        | OVER_IO_URING;
    let mut flags = offered & wanted;
    if flags & WRITEBACK_CACHE == 0 || flags & AUTO_INVAL_DATA == 0 {
        send(dev, header.unique, -libc::EPROTO, &[])?;
        return Err(io::Error::other("the kernel offers no writeback cache"));
    }
    // found out now: once accepted, the kernel holds every request
    // until all queues stand, and has no way back
    let way = match flags & OVER_IO_URING {
        0 => Err(Stays::NotOffered),
        _ => uring::allowed().map_err(Stays::Refused),
    };
    if let Err(stays) = &way {
        flags &= !OVER_IO_URING;
        if options.require_io_uring {
            send(dev, header.unique, -libc::EPROTO, &[])?;
            return Err(io::Error::other(match stays {
                Stays::NotOffered => "the kernel does not offer FUSE over io_uring; see /sys/module/fuse/parameters/enable_uring".into(),
                Stays::Refused(e) => format!("this process may not use io_uring: {e}"),
            }));
        }
    }
    // SAFETY: no preconditions
    let page = unsafe { libc::sysconf(libc::_SC_PAGESIZE) } as usize;
    let reply = InitOut {
        major: KERNEL_VERSION,
        minor: asked.minor.min(KERNEL_MINOR_VERSION),
        max_readahead: MAX_IO as u32,
        flags: flags as u32,
        flags2: (flags >> 32) as u32,
        max_background: MAX_BACKGROUND,
        congestion_threshold: 12,
        max_write: MAX_IO as u32,
        time_gran: 1,
        max_pages: (MAX_IO / page) as u16,
        ..Default::default()
    };
    let mut body = [0; size_of::<InitOut>()];
    Out::new(&mut body).put(&reply).expect("reply fits");
    send(dev, header.unique, 0, &body)?;
    Ok(way)
}

/// more than CPUs: fsyncs that wait together commit together
const READERS: usize = 8;

/// ends a reader's wait
const WAKE: libc::c_int = libc::SIGUSR1;

extern "C" fn wakes(_: libc::c_int) {}

fn heed_wake() {
    // SAFETY: a handler that does nothing, and no restart of calls
    unsafe {
        let mut action: libc::sigaction = zeroed();
        action.sa_sigaction = wakes as extern "C" fn(libc::c_int) as usize;
        libc::sigaction(WAKE, &action, std::ptr::null_mut());
    }
}

/// None: unmounted. 0 bytes: woken
fn receive(dev: RawFd, request: &mut [u8]) -> io::Result<Option<usize>> {
    loop {
        // SAFETY: live buffer of stated length
        let got = unsafe { libc::read(dev, request.as_mut_ptr().cast(), request.len()) };
        if got >= 0 {
            return Ok(Some(got as usize));
        }
        match io::Error::last_os_error().raw_os_error() {
            Some(libc::EINTR) => return Ok(Some(0)),
            Some(libc::ENOENT | libc::EAGAIN) => continue,
            // ECONNABORTED: it had a request in hand as the mount went
            Some(libc::ENODEV | libc::ECONNABORTED) => return Ok(None),
            _ => return Err(io::Error::last_os_error()),
        }
    }
}

fn header(request: &[u8]) -> io::Result<(InHeader, &[u8])> {
    let header = read::<InHeader>(request)
        .ok_or_else(|| io::Error::other("short request from the kernel"))?;
    Ok((header, &request[size_of::<InHeader>()..]))
}

fn buffer() -> Vec<u8> {
    vec![0u8; size_of::<InHeader>() + size_of::<ReadIn>() + MAX_IO]
}

/// forgets wait this long for company
const LINGER: Duration = Duration::from_millis(1);

/// under queues `/dev/fuse` brings only forgets: read lazily
#[derive(Default)]
struct Leftovers {
    carries: AtomicBool,
    turn: Mutex<()>,
}

fn parts(request: &[u8]) -> io::Result<(InHeader, &[u8], &[u8])> {
    let (header, body) = header(request)?;
    let (fixed, rest) = body.split_at(fixed_len(header.opcode).min(body.len()));
    Ok((header, fixed, rest))
}

/// those that had to wait, again and again. goes on after an error:
/// readers may be waiting to add one
fn answer_later<S: Serve>(dev: RawFd, server: &S, later: &Later) -> io::Result<()> {
    let (mut reply, mut waiting) = (vec![0u8; MAX_IO], VecDeque::new());
    let mut done = Ok(());
    while later.look(&mut waiting) {
        let mut admits = true;
        for mut one in mem::take(&mut waiting) {
            let (header, fixed, rest) = parts(&one.request[..one.len])?;
            if !one.admitted && admits && server.admits(header.opcode, rest.len(), 0) {
                one.admitted = true;
                later.admitted();
            }
            // the next ones stay behind it
            admits &= one.admitted;
            if !one.admitted {
                waiting.push_back(one);
                continue;
            }
            match answer(server, &header, fixed, rest, &mut reply, one.came.elapsed()) {
                Answer::Later => {
                    waiting.push_back(one);
                    continue;
                }
                Answer::Reply(error, len) => {
                    done = done.and(send(dev, header.unique, error, &reply[..len]));
                }
                Answer::Silence => {}
            }
            later.served(one.request);
        }
    }
    done
}

fn read_and_answer<S: Serve>(
    dev: RawFd,
    server: &S,
    rest: &Leftovers,
    later: &Later,
    gate: &Gate,
    who: usize,
) -> io::Result<()> {
    let (mut request, mut reply) = (buffer(), vec![0u8; MAX_IO]);
    loop {
        if gate.is_shut() {
            later.empties();
            gate.pass(who);
        }
        let queued = rest.carries.load(Ordering::Relaxed);
        // one reader, pausing between reads: forgets batch
        let turn = queued.then(|| {
            rest.turn
                .lock()
                .unwrap_or_else(|poisoned| poisoned.into_inner())
        });
        // shut while it waited for its turn: that one's not to be held
        if gate.is_shut() {
            continue;
        }
        let got = match receive(dev, &mut request)? {
            None => return Ok(()),
            Some(0) => continue,
            Some(got) => got,
        };
        let (header, fixed, tail) = parts(&request[..got])?;
        if !server.admits(header.opcode, tail.len(), later.before()) {
            later.add(&mut request, got, false);
            continue;
        }
        match answer(server, &header, fixed, tail, &mut reply, Duration::ZERO) {
            Answer::Reply(error, len) => send(dev, header.unique, error, &reply[..len])?,
            Answer::Later => later.add(&mut request, got, true),
            Answer::Silence if turn.is_some() => thread::sleep(LINGER),
            Answer::Silence => {}
        }
    }
}

/// the kernel's INIT. None: unmounted already. true: requests move to
/// io_uring
fn begin(dev: RawFd, options: Options) -> io::Result<Option<Result<(), Stays>>> {
    let mut request = buffer();
    let got = loop {
        match receive(dev, &mut request)? {
            None => return Ok(None),
            Some(0) => {}
            Some(got) => break got,
        }
    };
    let (first, body) = header(&request[..got])?;
    if first.opcode != INIT {
        return Err(io::Error::other("the kernel did not start with INIT"));
    }
    init(dev, &first, body, options).map(Some)
}

/// until unmounted. no request is being answered after it, and the
/// device was open for the last of them
pub fn serve<S: Serve>(
    connection: impl Into<Connection>,
    server: Arc<S>,
    options: Options,
) -> io::Result<()> {
    let Connection { device, begun } = connection.into();
    let dev = device.as_raw_fd();
    let posts = Arc::<Posts>::default();
    let stopping = Arc::<Stopping>::default();
    server.attach(Kernel {
        dev,
        posts: posts.clone(),
        stopping: stopping.clone(),
    });
    heed_wake();
    let (rest, later) = (Leftovers::default(), Later::default());
    let lanes = match begun {
        Some(lanes) => {
            rest.carries.store(lanes.is_some(), Ordering::Relaxed);
            lanes
        }
        None => match begin(dev, options)? {
            None => return Ok(()),
            Some(Ok(())) => Some(Lanes::new(uring::lanes())?),
            Some(Err(stays)) => {
                server.say(&stays.to_string());
                None
            }
        },
    };
    let queues = lanes.as_ref().map_or(0, Lanes::count);
    stopping.gate.expects(queues + READERS);
    let memory = lanes.as_ref().and_then(Lanes::memory);
    let _ = stopping.requests.set(memory.map(AsRawFd::as_raw_fd));
    let _ = stopping.lanes.set(queues);
    let line = lanes.as_ref().map(|lanes| Line {
        dev,
        server: &*server,
        lanes,
        gate: &stopping.gate,
        carries: &rest.carries,
    });
    thread::scope(|threads| {
        if let Some(line) = &line {
            uring::spawn(threads, line, &posts);
        }
        // what io_uring does not carry still comes here
        let readers: Vec<_> = (stopping.readers.iter().enumerate())
            .map(|(reader, tid)| {
                let (server, gate) = (&*server, &stopping.gate);
                let (rest, later) = (&rest, &later);
                threads.spawn(move || {
                    // SAFETY: plain call
                    tid.store(unsafe { libc::gettid() }, Ordering::Relaxed);
                    read_and_answer(dev, server, rest, later, gate, queues + reader)
                })
            })
            .collect();
        let last = threads.spawn(|| answer_later(dev, &*server, &later));
        let ended = |reader: thread::ScopedJoinHandle<_>| reader.join().expect("reader panicked");
        let done: Vec<io::Result<()>> = readers.into_iter().map(ended).collect();
        later.close();
        done.into_iter().chain([ended(last)]).collect()
    })
}
