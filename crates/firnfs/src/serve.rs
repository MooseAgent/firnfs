//! the mount command: its options, and how the server lives beside the host

use crate::claim::Claim;
use crate::engine::{Durability, Engine, Given, Tuning};
use crate::fuse::Mount;
use crate::handover::{Handover, Start, VERSION};
use crate::log::{say, to_syslog};
use crate::{parse_size, volume, Failure, USAGE};
use firn_core::digest;
use firn_core::disk::FileDisk;
use firn_core::model::{Vol, BLOCK};
use firn_fuse::Connection;
use std::env;
use std::fs::{self, OpenOptions};
use std::io::{self, ErrorKind, Read, Write};
use std::mem::zeroed;
use std::os::fd::{AsRawFd, FromRawFd, OwnedFd};
use std::os::linux::net::SocketAddrExt;
use std::os::unix::net::{SocketAddr, UnixDatagram, UnixStream};
use std::panic;
use std::path::{Path, PathBuf};
use std::process::{self, Command};
use std::sync::Arc;
use std::thread;
use std::time::{Duration, Instant};

#[derive(Default)]
struct Options {
    durability: Durability,
    unshared: bool,
    tuning: Tuning,
    transport: firn_fuse::Options,
    /// None: the directory of volumes
    volume: Option<Vol>,
    background: bool,
    /// for `fusermount3`
    flags: Vec<String>,
}

/// what mount(8) and fstab say about any filesystem, passed on
const FLAGS: &[&str] = &[
    "ro",
    "rw",
    "suid",
    "nosuid",
    "dev",
    "nodev",
    "exec",
    "noexec",
    "sync",
    "async",
    "dirsync",
    "atime",
    "noatime",
    "nodiratime",
    "relatime",
];

/// theirs alone
const IGNORED: &[&str] = &[
    "defaults",
    "auto",
    "noauto",
    "nofail",
    "_netdev",
    "user",
    "users",
    "nouser",
    // reads move no access time, whatever is asked
    "strictatime",
    "lazytime",
    "nolazytime",
];

impl Options {
    /// true: `value` was used
    fn set(&mut self, name: &str, value: Option<&str>) -> Result<bool, Failure> {
        let given = || value.ok_or_else(|| format!("option {name} needs a value"));
        match name {
            "relaxed" => self.durability = Durability::Relaxed,
            "unshared" => self.unshared = true,
            "io-uring" => self.transport.require_io_uring = true,
            "background" => self.background = true,
            "volume" => {
                self.volume = Some(volume(given()?)?);
                return Ok(true);
            }
            "commit-ms" => {
                let millis = (given()?.parse()).map_err(|_| "option commit-ms needs a number")?;
                self.tuning.commit_every = Duration::from_millis(millis);
                return Ok(true);
            }
            "hash-budget" => {
                self.tuning.hash_budget = parse_size(given()?)?;
                return Ok(true);
            }
            name if FLAGS.contains(&name) => self.flags.push(name.to_string()),
            name if IGNORED.contains(&name) || name.starts_with("x-") => {}
            name => return Err(format!("unknown mount option: {name}\n\n{USAGE}").into()),
        }
        Ok(false)
    }

    /// for the next server, as `parse` takes them. the mount has its
    /// flags already
    fn again(&self) -> Vec<String> {
        let mut options = vec![
            format!("commit-ms={}", self.tuning.commit_every.as_millis()),
            format!("hash-budget={}", self.tuning.hash_budget),
        ];
        options.extend((self.durability == Durability::Relaxed).then(|| "relaxed".into()));
        options.extend(self.unshared.then(|| "unshared".into()));
        options.extend(self.volume.map(|vol| format!("volume={vol}")));
        vec!["-o".into(), options.join(",")]
    }

    /// `--name value` and `-o name=value` say the same
    fn parse(args: &[&str]) -> Result<Options, Failure> {
        let mut options = Options::default();
        let mut args = args.iter().copied();
        while let Some(arg) = args.next() {
            match arg.strip_prefix("--") {
                Some(name) => {
                    let next = args.clone().next();
                    if options.set(name, next)? {
                        args.next();
                    }
                }
                None if arg == "-o" => {
                    for option in args.next().ok_or("-o needs options")?.split(',') {
                        match option.split_once('=') {
                            Some((name, value)) => options.set(name, Some(value))?,
                            None => options.set(option, None)?,
                        };
                    }
                }
                None => return Err(format!("unexpected argument: {arg}\n\n{USAGE}").into()),
            }
        }
        Ok(options)
    }
}

/// `/sbin/mount.fuse.firnfs`, a link to this program: mount(8) and
/// fstab call it as `<image> <mountpoint> [-sfnv] [-o options]`
pub fn helper(args: &[&str]) -> Result<(), Failure> {
    let [image, mountpoint, rest @ ..] = args else {
        return Err("usage: mount.fuse.firnfs <image> <mountpoint> [-o options]".into());
    };
    let rest: Vec<&str> = (rest.iter().copied())
        .filter(|arg| !matches!(*arg, "-s" | "-n" | "-v"))
        .collect();
    let remount = (rest.iter()).any(|arg| arg.split(',').any(|option| option == "remount"));
    if remount {
        // flags of a live mount are the kernel's
        let done = Command::new("mount")
            .arg("-i")
            .args(&rest)
            .arg(mountpoint)
            .status()?;
        return match done.success() {
            true => Ok(()),
            false => Err(format!("remounting {mountpoint} failed").into()),
        };
    }
    let mut options = Options::parse(&rest)?;
    options.background = true;
    options.volume = options.volume.or(Some(crate::FIRST));
    run(Path::new(image), Path::new(mountpoint), options)
}

pub fn mount(image: &Path, mountpoint: &Path, args: &[&str]) -> Result<(), Failure> {
    run(image, mountpoint, Options::parse(args)?)
}

fn run(image: &Path, mountpoint: &Path, options: Options) -> Result<(), Failure> {
    // before any thread: a fork copies one
    let starter = match options.background {
        true => Some(detach()?),
        false => None,
    };
    let signals = prepare();
    let named = |e: &dyn std::fmt::Display| format!("cannot mount {}: {e}", image.display());
    let claim = released(|| Claim::on(image)).map_err(|e| named(&e))?;
    let engine = open(image, &options, Given::default()).map_err(|e| named(&e))?;
    if let Some(vol) = options.volume {
        if engine.view().volume(vol).is_none() {
            return Err(named(&format!("it has no volume {vol}")).into());
        }
    }
    // SAFETY: cannot fail
    let privileged = unsafe { libc::geteuid() } == 0;
    // the kernel makes the device its own then: it tells of sync and
    // syncfs, and umount waits for the last commit
    let backed = privileged && claim.is_device();
    let flags = mount_flags(image, privileged, backed, &options.flags);
    // resolved first: a path below the mount is a request to us
    let at = (mountpoint.canonicalize()).map_err(|e| format!("{}: {e}", mountpoint.display()))?;
    let start = Start {
        image: image.canonicalize().unwrap_or_else(|_| image.to_path_buf()),
        at,
        program: env::current_exe()?,
        options: options.again(),
        syslog: starter.is_some(),
        backed,
        upgrades: 0,
    };
    let _claim = (!backed).then_some(claim);
    let dev = firn_fuse::mount(&start.at, &flags)?;
    let mount = Mount::new(engine.clone(), options.volume);
    signals.watch(engine.clone(), start.at.clone());
    ready(starter);
    host(engine, mount, dev.into(), start, &options)
}

/// in the place of a server that wrote `handover`, in its process. none:
/// only whether this one could be
pub fn resume(version: &str, handover: &[&str]) -> Result<(), Failure> {
    if version.as_bytes() != VERSION.to_bytes() {
        return Err("this version does not know what the running one would leave".into());
    }
    let [handover] = handover else {
        return Ok(());
    };
    let signals = prepare();
    let own = |fd| {
        // SAFETY: left open for this process, which has no other use for
        // the number
        unsafe {
            libc::fcntl(fd, libc::F_SETFD, libc::FD_CLOEXEC);
            OwnedFd::from_raw_fd(fd)
        }
    };
    let Handover {
        start,
        device,
        requests,
        hash_key,
        child,
        listed,
        next_ino,
        next_vol,
        dropped,
        handles,
        stale,
    } = Handover::read(own(handover.parse()?))?;
    if start.syslog {
        to_syslog();
    }
    digest::set_key(hash_key);
    let given = Given {
        next_ino,
        next_vol,
        dropped,
        handles,
    };
    let go_on = || -> Result<(), Failure> {
        let connection = Connection::inherit(own(device), requests.map(own))?;
        let options: Vec<&str> = start.options.iter().map(String::as_str).collect();
        let options = Options::parse(&options)?;
        let claim = match start.backed {
            true => None,
            false => Some(released(|| Claim::on(&start.image))?),
        };
        let engine = open(&start.image, &options, given)?;
        let mount = Mount::resumed(engine.clone(), listed, stale);
        signals.watch(engine.clone(), start.at.clone());
        thread::spawn(move || {
            // SAFETY: plain call. it asked for something, and is answered
            unsafe { libc::waitpid(child as libc::pid_t, std::ptr::null_mut(), 0) }
        });
        let _claim = claim;
        host(engine, mount, connection, start, &options)
    };
    go_on().inspect_err(|e| {
        // whoever started it reads nothing from it any more
        say(&format!("the filesystem is gone, mount it again: {e}"));
    })
}

/// before anything else in a server
fn prepare() -> Signals {
    panic::set_hook(Box::new(|info| {
        // one inside the core may leave a change half made there
        let outside = (info.location()).is_some_and(|at| at.file().starts_with("crates/firnfs/"));
        if firn_fuse::serves() && outside {
            say(&format!("bug, one request fails: {info}"));
            return;
        }
        // a dead thread would leave its callers waiting for good
        say(&format!("bug, stopping: {info}"));
        process::abort();
    }));
    let signals = Signals::block();
    // SAFETY: cannot fail
    if unsafe { libc::geteuid() } == 0 {
        depended_on();
    }
    signals
}

fn open(image: &Path, options: &Options, given: Given) -> Result<Arc<Engine>, Failure> {
    Engine::open(
        || released(|| FileDisk::open(image)),
        options.durability,
        !options.unshared,
        options.tuning,
        given,
    )
}

/// until it is unmounted, or upgraded
fn host(
    engine: Arc<Engine>,
    mount: Mount,
    connection: Connection,
    start: Start,
    options: &Options,
) -> Result<(), Failure> {
    let image = start.image.clone();
    let mount = Arc::new(mount);
    mount.upgrade_when_asked(start);
    let served = firn_fuse::serve(connection, mount, options.transport);
    (engine.rest())
        .map_err(|e| format!("last commit of {}: {}", image.display(), engine.cause(&e)))?;
    Ok(served?)
}

/// the filesystem of an image that is not mounted
pub fn engine(image: &Path) -> Result<(Arc<Engine>, Claim), Failure> {
    let options = Options::default();
    let failed = |e: &dyn std::fmt::Display| format!("cannot open {}: {e}", image.display());
    let claim = released(|| Claim::on(image)).map_err(|e| failed(&e))?;
    let engine = Engine::open(
        || released(|| FileDisk::open(image)),
        options.durability,
        true,
        options.tuning,
        Given::default(),
    );
    Ok((engine.map_err(|e| failed(&e))?, claim))
}

/// umount(8) returns before the server's last commit
const LEAVING: Duration = Duration::from_secs(10);

/// an image is locked by its server, a device is claimed
pub fn released<T>(open: impl Fn() -> io::Result<T>) -> io::Result<T> {
    let start = Instant::now();
    loop {
        match open() {
            Err(e)
                if matches!(e.kind(), ErrorKind::WouldBlock | ErrorKind::ResourceBusy)
                    && start.elapsed() < LEAVING =>
            {
                thread::sleep(Duration::from_millis(5));
            }
            done => return done,
        }
    }
}

/// kernel checks permissions. root's mount serves container roots
fn mount_flags(image: &Path, privileged: bool, backed: bool, asked: &[String]) -> String {
    let source = image.canonicalize().unwrap_or_else(|_| image.to_path_buf());
    let source = source
        .to_string_lossy()
        .replace('\\', "\\\\")
        .replace(',', "\\,");
    let rights = match privileged {
        true => "allow_other,suid,dev",
        false => "nosuid,nodev",
    };
    let mut flags = format!("fsname={source},subtype=firnfs,default_permissions,{rights}");
    if backed {
        flags.push_str(&format!(",blkdev,blksize={BLOCK}"));
    }
    for flag in asked {
        flags.push(',');
        flags.push_str(flag);
    }
    flags
}

/// linux/prctl.h
const PR_SET_IO_FLUSHER: libc::c_int = 57;

/// other processes wait on this one to free memory, and lose their
/// files with it
fn depended_on() {
    // our own writes and allocations then never wait on dirty pages of
    // ours. SAFETY: plain call. older kernel: refused, nothing changes
    unsafe { libc::prctl(PR_SET_IO_FLUSHER, 1, 0, 0, 0) };
    let choice = Path::new("/proc/self/oom_score_adj");
    if fs::read_to_string(choice).is_ok_and(|now| now.trim() == "0") {
        let _ = fs::write(choice, "-1000");
    }
}

/// the caller's process waits in here and exits; its child returns
fn detach() -> io::Result<UnixStream> {
    let (mut ours, theirs) = UnixStream::pair()?;
    // SAFETY: no other thread yet
    match unsafe { libc::fork() } {
        -1 => Err(io::Error::last_os_error()),
        0 => {
            // SAFETY: plain call. a new child leads no group
            unsafe { libc::setsid() };
            Ok(theirs)
        }
        _ => {
            drop(theirs);
            // end without a byte: the child said why on stderr
            let up = ours.read_exact(&mut [0]).is_ok();
            process::exit(if up { 0 } else { 1 })
        }
    }
}

/// tells who waits for the mount: our starter, and systemd
fn ready(starter: Option<UnixStream>) {
    if let Some(mut starter) = starter {
        to_syslog();
        if let Ok(null) = OpenOptions::new().read(true).write(true).open("/dev/null") {
            for fd in 0..3 {
                // SAFETY: plain call. whoever reads our output sees its end
                unsafe { libc::dup2(null.as_raw_fd(), fd) };
            }
        }
        let _ = starter.write_all(&[0]);
    }
    let _ = notify_systemd();
}

fn notify_systemd() -> Option<()> {
    let path = std::env::var_os("NOTIFY_SOCKET")?;
    let to = match path.as_encoded_bytes().strip_prefix(b"@") {
        Some(name) => SocketAddr::from_abstract_name(name),
        None => SocketAddr::from_pathname(&path),
    };
    let socket = UnixDatagram::unbound().ok()?;
    socket.send_to_addr(b"READY=1", &to.ok()?).ok()?;
    Some(())
}

/// blocked in every thread, taken by one
struct Signals(libc::sigset_t);

impl Signals {
    fn block() -> Signals {
        // SAFETY: plain data, filled before use. threads inherit the mask
        unsafe {
            let mut set: libc::sigset_t = zeroed();
            libc::sigemptyset(&mut set);
            for signal in [libc::SIGTERM, libc::SIGINT, libc::SIGHUP] {
                libc::sigaddset(&mut set, signal);
            }
            libc::pthread_sigmask(libc::SIG_BLOCK, &set, std::ptr::null_mut());
            Signals(set)
        }
    }

    fn wait(&self) {
        let mut signal = 0;
        // SAFETY: set and result outlive the call
        while unsafe { libc::sigwait(&self.0, &mut signal) } != 0 {}
    }

    /// first: no new users, those there are keep their files. second: leave
    fn watch(self, engine: Arc<Engine>, at: PathBuf) {
        thread::spawn(move || {
            self.wait();
            say(&format!(
                "asked to stop: {} is unmounted, and served until its last user is gone",
                at.display()
            ));
            let _ = engine.commit();
            let _ = Command::new("fusermount3")
                .args(["-u", "-z", "--"])
                .arg(&at)
                .status();
            self.wait();
            let _ = engine.commit();
            say("asked again to stop: users still there lose the filesystem");
            process::exit(1);
        });
    }
}
