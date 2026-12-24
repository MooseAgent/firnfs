//! another server under the same mount: this process stops between two
//! requests, commits, and becomes the new program. programs on the
//! mount wait meanwhile

use super::Mount;
use crate::control::Upgraded;
use crate::handover::{Handover, Start, VERSION};
use crate::log::say;
use crate::Failure;
use firn_core::digest;
use firn_fuse::LANES;
use std::convert::Infallible;
use std::ffi::CString;
use std::fs::{self, File};
use std::io;
use std::mem::{take, zeroed};
use std::os::fd::{AsRawFd, RawFd};
use std::os::unix::ffi::OsStrExt;
use std::os::unix::fs::MetadataExt;
use std::path::Path;
use std::process::{Child, Command, Stdio};
use std::sync::atomic::Ordering;
use std::sync::mpsc::{sync_channel, SyncSender};
use std::sync::{Arc, Mutex, OnceLock};
use std::thread;
use std::time::{Duration, Instant};

/// what whoever asks for an upgrade is told
#[derive(Default)]
pub(super) struct Upgrades {
    ask: OnceLock<SyncSender<()>>,
    /// last one that nobody asked for
    unasked: Mutex<Option<Instant>>,
    before: OnceLock<u64>,
    /// how often it came to nothing, and why the last time
    failed: Mutex<(u64, String)>,
}

/// longest wait for a request that is being served
const PATIENCE: Duration = Duration::from_secs(10);

impl Upgrades {
    pub fn told(&self) -> Upgraded {
        let failed = (self.failed.lock()).unwrap_or_else(|poisoned| poisoned.into_inner());
        Upgraded {
            before: self.before.get().copied().unwrap_or(0),
            failed: failed.0,
            why: failed.1.clone(),
        }
    }

    /// what the server counts beside the store may be wrong now. the
    /// next one counts anew, and one a minute is enough
    pub fn ask_after_a_bug(&self) {
        let mut last = (self.unasked.lock()).unwrap_or_else(|poisoned| poisoned.into_inner());
        if last.is_none_or(|last| last.elapsed() > Duration::from_secs(60)) {
            *last = Some(Instant::now());
            self.ask();
        }
    }

    pub fn ask(&self) {
        // asked already: that one is on its way
        let _ = self.ask.get().map(|ask| ask.try_send(()));
    }
}

impl Mount {
    /// on a thread of its own: one that serves would wait for itself
    pub fn upgrade_when_asked(self: &Arc<Self>, start: Start) {
        let (ask, asked) = sync_channel(1);
        let _ = self.upgrades.before.set(start.upgrades);
        let _ = self.upgrades.ask.set(ask);
        let mount = self.clone();
        thread::spawn(move || {
            for () in asked {
                let Err(e) = mount.upgrade(&start);
                say(&format!("no upgrade, it goes on as it is: {e}"));
                let mut failed =
                    (mount.upgrades.failed.lock()).unwrap_or_else(|poisoned| poisoned.into_inner());
                *failed = (failed.0 + 1, e.to_string());
            }
        });
    }

    /// returns only if it came to nothing, and then all is as before
    fn upgrade(&self, start: &Start) -> Result<Infallible, Failure> {
        let program = &start.program;
        // a program that knows nothing of this must not take over
        let known = VERSION.to_string_lossy();
        let knows = Command::new(program).args(["resume", &known]).output();
        let named = |e: &dyn std::fmt::Display| format!("{}: {e}", program.display());
        if !knows.map_err(|e| named(&e))?.status.success() {
            return Err(named(&"it cannot go on from this version, only mount anew").into());
        }
        if stands_on(&start.at, program)? {
            return Err("it runs from the filesystem it serves".into());
        }
        // no path is looked up later: it may lead over the mount
        let next = File::open(program).map_err(|e| named(&e))?;
        self.engine.leave(true);
        let done = self.hand_over(start, &next);
        self.stale.go_on();
        self.engine.leave(false);
        done
    }

    fn hand_over(&self, start: &Start, next: &File) -> Result<Infallible, Failure> {
        // before requests stop: the kernel may make it wait for one
        if !self.stale.stop(PATIENCE) {
            return Err("the kernel does not take what it is told".into());
        }
        let kernel = self.kernel.get().ok_or("nothing is served yet")?;
        let mut knocking = Knocking(None);
        let held = kernel.hold(|| knocking.begin(&start.at), PATIENCE);
        let held = held.map_err(|e| format!("requests do not stop: {e}"))?;
        // a stream is known to this process alone
        if self.taking.load(Ordering::Relaxed) != 0 {
            return Err("a volume is taking a tar stream: try again after it".into());
        }
        self.engine.rest()?;
        // nobody serves: what these guard is at rest, and stays so
        let _turn = self.engine.turn();
        let state = self.engine.lock();
        let (next_ino, next_vol, dropped) = state.given();
        let handover = Handover {
            start: Start {
                upgrades: start.upgrades + 1,
                ..start.clone()
            },
            device: held.device,
            requests: held.requests,
            hash_key: digest::key(),
            child: knocking.0.as_ref().map_or(0, Child::id),
            listed: self.listed.load(Ordering::Relaxed),
            next_ino,
            next_vol,
            dropped,
            handles: take(&mut *self.engine.handles()),
            stale: self.stale.take(),
        };
        let done = handover.write().and_then(|memory| {
            let kept = [Some(held.device), held.requests, Some(memory.as_raw_fd())];
            become_next(next, &start.program, &memory, kept.into_iter().flatten())
        });
        // still this one
        *self.engine.handles() = handover.handles;
        (handover.stale.into_iter()).for_each(|stale| self.stale.add(stale));
        let Err(e) = done;
        Err(format!("{}: {e}", start.program.display()).into())
    }
}

/// starting the program would be a request to a server that has stopped
fn stands_on(mount: &Path, program: &Path) -> io::Result<bool> {
    let served = fs::metadata(mount)?.dev();
    let place = format!("{:02x}:{:02x}", libc::major(served), libc::minor(served));
    // libraries too: the next one needs the same, and how to find them
    let maps = fs::read_to_string("/proc/self/maps")?;
    let mapped = (maps.lines()).any(|line| line.split_whitespace().nth(3) == Some(&place));
    let found = Path::new("/etc/ld.so.cache");
    let there = |path| fs::metadata(path).is_ok_and(|meta| meta.dev() == served);
    Ok(mapped || there(program) || there(found))
}

/// a process that makes requests of its own, see `Kernel::hold`. it
/// ends when they are answered, by whoever serves then
struct Knocking(Option<Child>);

impl Knocking {
    fn begin(&mut self, at: &Path) -> io::Result<()> {
        // this program, though another may be at its path by now
        let mut knock = Command::new("/proc/self/exe");
        self.0 = Some(knock.arg("knock").arg(at).stdin(Stdio::null()).spawn()?);
        Ok(())
    }
}

impl Drop for Knocking {
    fn drop(&mut self) {
        if let Some(mut child) = self.0.take() {
            thread::spawn(move || child.wait());
        }
    }
}

/// in a process of its own: a request from every CPU for each queue
/// thread there
pub fn knock(at: &Path) -> Result<(), Failure> {
    let at = CString::new(at.as_os_str().as_bytes())?;
    // SAFETY: plain call
    let cpus = unsafe { libc::sysconf(libc::_SC_NPROCESSORS_CONF) }.max(1) as usize;
    thread::scope(|threads| {
        for nth in 0..cpus * LANES {
            let at = &at;
            threads.spawn(move || {
                if firn_fuse::pin(nth / LANES) {
                    // SAFETY: a live string, and room for the answer.
                    // the kernel asks whatever it has cached
                    unsafe {
                        let mut found: libc::statx = zeroed();
                        let flags = libc::AT_STATX_FORCE_SYNC | libc::AT_NO_AUTOMOUNT;
                        libc::statx(
                            libc::AT_FDCWD,
                            at.as_ptr(),
                            flags,
                            libc::STATX_MODE,
                            &mut found,
                        );
                    }
                }
            });
        }
    });
    Ok(())
}

extern "C" {
    /// environ(7)
    static environ: *const *const libc::c_char;
}

/// this process with another program in it. signals that wait stay for
/// it, which `Command` would let through
fn become_next(
    next: &File,
    program: &Path,
    handover: &File,
    kept: impl Iterator<Item = RawFd> + Clone,
) -> io::Result<Infallible> {
    let program = CString::new(program.as_os_str().as_bytes())?;
    let handover = CString::new(handover.as_raw_fd().to_string())?;
    let args = [
        program.as_ptr(),
        c"resume".as_ptr(),
        VERSION.as_ptr(),
        handover.as_ptr(),
        std::ptr::null(),
    ];
    let closing = |flag: libc::c_int| {
        for fd in kept.clone() {
            // SAFETY: plain call on an open descriptor
            unsafe { libc::fcntl(fd, libc::F_SETFD, flag) };
        }
    };
    closing(0);
    // SAFETY: strings and their lists end with a zero, and live
    unsafe { libc::fexecve(next.as_raw_fd(), args.as_ptr(), environ) };
    let failed = io::Error::last_os_error();
    closing(libc::FD_CLOEXEC);
    Err(failed)
}
