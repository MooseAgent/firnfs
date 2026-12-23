//! handshake, and `/dev/fuse` transport

use crate::abi::*;
use crate::request::{decode, fixed_len, read, Errno, Op, Out};
use crate::uring::{self, LongWork, Posts};
use std::io;
use std::mem::size_of;
use std::os::fd::{AsRawFd, OwnedFd, RawFd};
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::{Arc, Mutex};
use std::thread;
use std::time::{Duration, Instant};

pub const MAX_IO: usize = 1 << 20;

#[derive(Clone, Copy, Default)]
pub struct Options {
    /// fail if io_uring unavailable
    pub require_io_uring: bool,
}

pub trait Serve: Send + Sync + 'static {
    /// reply body is what went into `out`
    fn serve(&self, header: &InHeader, op: Op<'_>, out: &mut Out<'_>) -> Result<(), Errno>;

    /// once, before first request
    fn attach(&self, _kernel: Kernel) {}

    /// every request, unknown opcodes too
    fn served(&self, _opcode: u32, _took: Duration) {}

    /// for whoever runs the server
    fn say(&self, text: &str) {
        eprintln!("{text}");
    }
}

/// for what the server says unasked
#[derive(Clone)]
pub struct Kernel {
    dev: RawFd,
    posts: Arc<Posts>,
}

impl Kernel {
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

/// None: no reply wanted. else error field, body length
pub(crate) fn answer<S: Serve>(
    server: &S,
    header: &InHeader,
    fixed: &[u8],
    rest: &[u8],
    reply: &mut [u8],
) -> Option<(i32, usize)> {
    let Some(op) = decode(header.opcode, fixed, rest) else {
        return Some((-libc::EIO, 0));
    };
    let start = Instant::now();
    let answered = match op {
        Op::Other => (header.opcode != INTERRUPT).then_some((-libc::ENOSYS, 0)),
        op => {
            let wants_reply = op.wants_reply();
            let mut out = Out::new(reply);
            let done = server.serve(header, op, &mut out);
            wants_reply.then(|| match done {
                Ok(()) => (0, out.len()),
                Err(errno) => (-errno, 0),
            })
        }
    };
    server.served(header.opcode, start.elapsed());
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

/// true: requests move to io_uring
fn init(dev: RawFd, header: &InHeader, body: &[u8], options: Options) -> io::Result<bool> {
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
    let flags = offered & wanted;
    if flags & WRITEBACK_CACHE == 0 || flags & AUTO_INVAL_DATA == 0 {
        send(dev, header.unique, -libc::EPROTO, &[])?;
        return Err(io::Error::other("the kernel offers no writeback cache"));
    }
    if options.require_io_uring && flags & OVER_IO_URING == 0 {
        send(dev, header.unique, -libc::EPROTO, &[])?;
        return Err(io::Error::other(
            "the kernel does not offer FUSE over io_uring; see /sys/module/fuse/parameters/enable_uring",
        ));
    }
    // SAFETY: no preconditions
    let page = unsafe { libc::sysconf(libc::_SC_PAGESIZE) } as usize;
    let reply = InitOut {
        major: KERNEL_VERSION,
        minor: asked.minor.min(KERNEL_MINOR_VERSION),
        max_readahead: MAX_IO as u32,
        flags: flags as u32,
        flags2: (flags >> 32) as u32,
        max_background: 16,
        congestion_threshold: 12,
        max_write: MAX_IO as u32,
        time_gran: 1,
        max_pages: (MAX_IO / page) as u16,
        ..Default::default()
    };
    let mut body = [0; size_of::<InitOut>()];
    Out::new(&mut body).put(&reply).expect("reply fits");
    send(dev, header.unique, 0, &body)?;
    Ok(flags & OVER_IO_URING != 0)
}

/// more than CPUs: fsyncs that wait together commit together
const READERS: usize = 8;

/// None: unmounted
fn receive(dev: RawFd, request: &mut [u8]) -> io::Result<Option<usize>> {
    loop {
        // SAFETY: live buffer of stated length
        let got = unsafe { libc::read(dev, request.as_mut_ptr().cast(), request.len()) };
        if got >= 0 {
            return Ok(Some(got as usize));
        }
        match io::Error::last_os_error().raw_os_error() {
            Some(libc::ENOENT | libc::EINTR | libc::EAGAIN) => continue,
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

fn read_and_answer<S: Serve>(dev: RawFd, server: &S, rest: &Leftovers) -> io::Result<()> {
    let (mut request, mut reply) = (buffer(), vec![0u8; MAX_IO]);
    loop {
        let queued = rest.carries.load(Ordering::Relaxed);
        // one reader, pausing between reads: forgets batch
        let turn = queued.then(|| {
            rest.turn
                .lock()
                .unwrap_or_else(|poisoned| poisoned.into_inner())
        });
        let Some(got) = receive(dev, &mut request)? else {
            return Ok(());
        };
        let (header, body) = header(&request[..got])?;
        let (fixed, tail) = body.split_at(fixed_len(header.opcode).min(body.len()));
        if let Some((error, len)) = answer(server, &header, fixed, tail, &mut reply) {
            send(dev, header.unique, error, &reply[..len])?;
        } else if turn.is_some() {
            thread::sleep(LINGER);
        }
    }
}

/// until unmounted. no request is being answered after it, and `device`
/// was open for the last of them
pub fn serve<S: Serve>(device: OwnedFd, server: Arc<S>, options: Options) -> io::Result<()> {
    let dev = device.as_raw_fd();
    let posts = Arc::<Posts>::default();
    server.attach(Kernel {
        dev,
        posts: posts.clone(),
    });
    // kernel sends INIT first
    let mut request = buffer();
    let Some(got) = receive(dev, &mut request)? else {
        return Ok(());
    };
    let (first, body) = header(&request[..got])?;
    if first.opcode != INIT {
        return Err(io::Error::other("the kernel did not start with INIT"));
    }
    let offered = init(dev, &first, body, options)?;
    if !offered {
        server.say("requests go over /dev/fuse, which makes small files several times slower than io_uring; on Linux 6.14 or later, before mounting: echo Y > /sys/module/fuse/parameters/enable_uring");
    }
    let rest = Leftovers::default();
    drop(request);
    thread::scope(|threads| {
        if offered {
            let required = options.require_io_uring;
            uring::spawn(threads, dev, &*server, &rest.carries, &posts, required);
        }
        // what io_uring does not carry still comes here
        let readers: Vec<_> = (0..READERS)
            .map(|_| threads.spawn(|| read_and_answer(dev, &*server, &rest)))
            .collect();
        (readers.into_iter())
            .map(|reader| reader.join().expect("reader panicked"))
            .collect()
    })
}
