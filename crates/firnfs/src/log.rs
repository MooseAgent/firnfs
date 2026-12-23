//! what the server says to whoever runs it: standard error, or syslog
//! once it has none

use std::ffi::CString;
use std::sync::atomic::{AtomicBool, Ordering};

static SYSLOG: AtomicBool = AtomicBool::new(false);

pub fn to_syslog() {
    SYSLOG.store(true, Ordering::Relaxed);
}

pub fn say(text: &str) {
    if !SYSLOG.load(Ordering::Relaxed) {
        eprintln!("firnfs: {text}");
        return;
    }
    if let Ok(line) = CString::new(format!("firnfs: {text}")) {
        // SAFETY: both strings are terminated. the format takes one
        unsafe {
            libc::syslog(
                libc::LOG_DAEMON | libc::LOG_WARNING,
                c"%s".as_ptr(),
                line.as_ptr(),
            )
        };
    }
}
