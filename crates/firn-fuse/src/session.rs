use crate::abi::*;
use crate::request::{decode, fixed_len, read, Errno, Op, Out};
use crate::uring;
use std::io;
use std::mem::size_of;
use std::os::fd::{AsRawFd, OwnedFd, RawFd};
use std::sync::Arc;

/// Largest read or write the kernel sends in one request.
pub const MAX_IO: usize = 1 << 20;

pub trait Serve: Send + Sync + 'static {
    /// Handles one request. On `Ok` the reply body is what was written to
    /// `out`. Requests that take no reply ignore both.
    fn serve(&self, header: &InHeader, op: Op<'_>, out: &mut Out<'_>) -> Result<(), Errno>;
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
    if matches!(op, Op::Other) {
        return (header.opcode != INTERRUPT).then_some((-libc::ENOSYS, 0));
    }
    let wants_reply = op.wants_reply();
    let mut out = Out::new(reply);
    let done = server.serve(header, op, &mut out);
    wants_reply.then(|| match done {
        Ok(()) => (0, out.len()),
        Err(errno) => (-errno, 0),
    })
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
fn init(dev: RawFd, header: &InHeader, body: &[u8]) -> io::Result<bool> {
    let asked = read::<InitIn>(body)
        .filter(|asked| asked.major == KERNEL_VERSION && asked.minor >= MIN_MINOR_VERSION);
    let Some(asked) = asked else {
        send(dev, header.unique, -libc::EPROTO, &[])?;
        return Err(io::Error::other("kernel FUSE protocol is older than 7.36"));
    };
    let offered = asked.flags as u64 | (asked.flags2 as u64) << 32;
    let flags = offered
        & (ASYNC_READ
            | BIG_WRITES
            | WRITEBACK_CACHE
            | MAX_PAGES
            | CACHE_SYMLINKS
            | INIT_EXT
            | OVER_IO_URING);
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

/// Serves requests until the filesystem is unmounted.
pub fn serve<S: Serve>(dev: OwnedFd, server: Arc<S>) -> io::Result<()> {
    let dev = dev.as_raw_fd();
    let mut request = vec![0u8; size_of::<InHeader>() + size_of::<ReadIn>() + MAX_IO];
    let mut reply = vec![0u8; MAX_IO];
    loop {
        // SAFETY: the buffer is live and as long as stated.
        let got = unsafe { libc::read(dev, request.as_mut_ptr().cast(), request.len()) };
        if got < 0 {
            match io::Error::last_os_error().raw_os_error() {
                Some(libc::ENOENT | libc::EINTR | libc::EAGAIN) => continue,
                Some(libc::ENODEV) => return Ok(()),
                _ => return Err(io::Error::last_os_error()),
            }
        }
        let request = &request[..got as usize];
        let Some(header) = read::<InHeader>(request) else {
            return Err(io::Error::other("short request from the kernel"));
        };
        let body = &request[size_of::<InHeader>()..];
        if header.opcode == INIT {
            if init(dev, &header, body)? {
                uring::spawn(dev, &server);
            }
            continue;
        }
        let (fixed, rest) = body.split_at(fixed_len(header.opcode).min(body.len()));
        if let Some((error, len)) = answer(&*server, &header, fixed, rest, &mut reply) {
            send(dev, header.unique, error, &reply[..len])?;
        }
    }
}
