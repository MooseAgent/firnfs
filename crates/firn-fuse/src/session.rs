//! The connection to the kernel: the handshake, and requests in and
//! replies out over `/dev/fuse`.

use crate::abi::*;
use crate::request::{decode, fixed_len, read, Errno, Op, Out};
use crate::uring;
use std::io;
use std::mem::size_of;
use std::os::fd::{AsRawFd, OwnedFd, RawFd};
use std::sync::Arc;
use std::thread;
use std::time::{Duration, Instant};

/// Largest read or write the kernel sends in one request.
pub const MAX_IO: usize = 1 << 20;

#[derive(Clone, Copy, Default)]
pub struct Options {
    /// Let the kernel hold written pages and send them later in large
    /// requests. It then also owns file times and sends them separately,
    /// which costs requests on create, unlink and fsync.
    pub writeback_cache: bool,
    /// Fail instead of staying on `/dev/fuse` when io_uring cannot be used.
    pub require_io_uring: bool,
}

pub trait Serve: Send + Sync + 'static {
    /// Handles one request. On `Ok` the reply body is what was written to
    /// `out`. Requests that take no reply ignore both.
    fn serve(&self, header: &InHeader, op: Op<'_>, out: &mut Out<'_>) -> Result<(), Errno>;

    /// Called once, before the first request, with the way to tell the
    /// kernel of changes it did not ask for.
    fn attach(&self, _kernel: Kernel) {}

    /// Called after each request, known to this crate or not, with how
    /// long its handler took.
    fn served(&self, _opcode: u32, _took: Duration) {}
}

/// The kernel's end of the connection, for what the server has to say
/// unasked.
#[derive(Clone, Copy)]
pub struct Kernel(RawFd);

impl Kernel {
    /// Makes the kernel drop what it cached under `name` in directory
    /// `parent`, and everything below it.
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
        match send(self.0, 0, NOTIFY_INVAL_ENTRY, &body) {
            // The kernel had nothing cached under the name.
            Err(e) if e.raw_os_error() == Some(libc::ENOENT) => Ok(()),
            done => done,
        }
    }
}

/// Runs the handler. Returns the reply's error field and body length, or
/// `None` when the request takes no reply.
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
    // SAFETY: both buffers are live and as long as stated; writev only
    // reads them.
    match unsafe { libc::writev(dev, iov.as_ptr(), 2) } {
        // The request was interrupted and the kernel no longer wants it.
        -1 if io::Error::last_os_error().raw_os_error() != Some(libc::ENOENT) => {
            Err(io::Error::last_os_error())
        }
        _ => Ok(()),
    }
}

/// Answers `INIT`. Returns whether requests will move to io_uring.
fn init(dev: RawFd, header: &InHeader, body: &[u8], options: Options) -> io::Result<bool> {
    let asked = read::<InitIn>(body)
        .filter(|asked| asked.major == KERNEL_VERSION && asked.minor >= MIN_MINOR_VERSION);
    let Some(asked) = asked else {
        send(dev, header.unique, -libc::EPROTO, &[])?;
        return Err(io::Error::other("kernel FUSE protocol is older than 7.36"));
    };
    let offered = asked.flags as u64 | (asked.flags2 as u64) << 32;
    let mut wanted = ASYNC_READ
        | BIG_WRITES
        | MAX_PAGES
        | CACHE_SYMLINKS
        | HANDLE_KILLPRIV_V2
        | INIT_EXT
        | OVER_IO_URING;
    if options.writeback_cache {
        wanted |= WRITEBACK_CACHE;
    }
    let flags = offered & wanted;
    if options.require_io_uring && flags & OVER_IO_URING == 0 {
        send(dev, header.unique, -libc::EPROTO, &[])?;
        return Err(io::Error::other(
            "the kernel does not offer FUSE over io_uring; see /sys/module/fuse/parameters/enable_uring",
        ));
    }
    // SAFETY: sysconf has no preconditions.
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

/// Threads that read requests from `/dev/fuse`. More than there are
/// processors, because a request such as `fsync` waits for the device, and
/// those that wait together are made durable together.
const READERS: usize = 8;

/// Reads one request, into `request`. `None` once the filesystem is
/// unmounted.
fn receive(dev: RawFd, request: &mut [u8]) -> io::Result<Option<usize>> {
    loop {
        // SAFETY: the buffer is live and as long as stated.
        let got = unsafe { libc::read(dev, request.as_mut_ptr().cast(), request.len()) };
        if got >= 0 {
            return Ok(Some(got as usize));
        }
        match io::Error::last_os_error().raw_os_error() {
            Some(libc::ENOENT | libc::EINTR | libc::EAGAIN) => continue,
            Some(libc::ENODEV) => return Ok(None),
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

/// Answers requests from `/dev/fuse` until the filesystem is unmounted.
fn read_and_answer<S: Serve>(dev: RawFd, server: &S) -> io::Result<()> {
    let (mut request, mut reply) = (buffer(), vec![0u8; MAX_IO]);
    while let Some(got) = receive(dev, &mut request)? {
        let (header, body) = header(&request[..got])?;
        let (fixed, rest) = body.split_at(fixed_len(header.opcode).min(body.len()));
        if let Some((error, len)) = answer(server, &header, fixed, rest, &mut reply) {
            send(dev, header.unique, error, &reply[..len])?;
        }
    }
    Ok(())
}

/// Serves requests until the filesystem is unmounted.
pub fn serve<S: Serve>(dev: OwnedFd, server: Arc<S>, options: Options) -> io::Result<()> {
    let dev = dev.as_raw_fd();
    server.attach(Kernel(dev));
    // The kernel says nothing else until `INIT` is answered.
    let mut request = buffer();
    let Some(got) = receive(dev, &mut request)? else {
        return Ok(());
    };
    let (first, body) = header(&request[..got])?;
    if first.opcode != INIT {
        return Err(io::Error::other("the kernel did not start with INIT"));
    }
    if init(dev, &first, body, options)? {
        uring::spawn(dev, &server, options.require_io_uring);
    }
    drop(request);
    // What does not travel over io_uring still comes here.
    thread::scope(|readers| {
        let readers: Vec<_> = (0..READERS)
            .map(|_| readers.spawn(|| read_and_answer(dev, &*server)))
            .collect();
        (readers.into_iter())
            .map(|reader| reader.join().expect("reader panicked"))
            .collect()
    })
}
