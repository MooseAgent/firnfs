//! what the server says to whoever runs it: standard error, or syslog
//! once it has none. nobody has to listen: a message that cannot go out
//! at once is dropped

use std::os::unix::net::UnixDatagram;
use std::process;
use std::sync::atomic::{AtomicBool, Ordering};

static SYSLOG: AtomicBool = AtomicBool::new(false);

pub fn to_syslog() {
    SYSLOG.store(true, Ordering::Relaxed);
}

pub fn say(text: &str) {
    match SYSLOG.load(Ordering::Relaxed) {
        true => drop(to_daemon(text)),
        false => to_stderr(&format!("firnfs: {text}\n")),
    }
}

fn to_stderr(line: &str) {
    let mut stderr = libc::pollfd {
        fd: libc::STDERR_FILENO,
        events: libc::POLLOUT,
        revents: 0,
    };
    // `eprintln` panics if this fails, and waits for a slow reader.
    // SAFETY: one live entry, a live buffer of stated length
    unsafe {
        if libc::poll(&mut stderr, 1, 0) == 1 {
            libc::write(stderr.fd, line.as_ptr().cast(), line.len());
        }
    }
}

/// each opens its own: the daemon may have been started anew
fn to_daemon(text: &str) -> Option<usize> {
    let socket = UnixDatagram::unbound().ok()?;
    socket.set_nonblocking(true).ok()?;
    let priority = libc::LOG_DAEMON | libc::LOG_WARNING;
    let line = format!("<{priority}>firnfs[{}]: {text}", process::id());
    socket.send_to(line.as_bytes(), "/dev/log").ok()
}
