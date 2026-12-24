//! an image, its mount, and a plain directory beside it

// each test binary uses its part
#![allow(dead_code)]

pub mod device;

use std::fs::{self, OpenOptions};
use std::os::unix::fs::MetadataExt;
use std::os::unix::process::CommandExt;
use std::path::{Path, PathBuf};
use std::process::{Child, Command};
use std::time::{Duration, Instant};

pub struct Rng(pub u64);

impl Rng {
    pub fn next(&mut self) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0
    }

    pub fn below(&mut self, n: u64) -> u64 {
        self.next() % n
    }
}

/// compile-time: CI runs once per transport
const MOUNT_OPTIONS: Option<&str> = option_env!("FIRNFS_MOUNT_OPTIONS");

/// image, mountpoint, reference tree. cleaned on drop
pub struct Bench {
    pub root: PathBuf,
    pub image: PathBuf,
    pub server: Option<Child>,
    pub options: &'static [&'static str],
    /// where the server's messages go, if not to a file beside the image
    pub said: Option<PathBuf>,
    /// the server runs in this one
    pub group: Option<Group>,
    /// the server's
    pub program: PathBuf,
    /// a system call the server is refused, as a container's seccomp
    /// profile refuses some
    pub denied: Option<libc::c_long>,
}

/// EPERM for `call` in what the command starts
fn deny(command: &mut Command, call: libc::c_long) {
    let step = |code: u32, jf, k| libc::sock_filter {
        code: code as u16,
        jt: 0,
        jf,
        k,
    };
    // the number of the call is the first word the filter sees
    let filter = [
        step(libc::BPF_LD | libc::BPF_W | libc::BPF_ABS, 0, 0),
        step(libc::BPF_JMP | libc::BPF_JEQ | libc::BPF_K, 1, call as u32),
        step(
            libc::BPF_RET | libc::BPF_K,
            0,
            libc::SECCOMP_RET_ERRNO | libc::EPERM as u32,
        ),
        step(libc::BPF_RET | libc::BPF_K, 0, libc::SECCOMP_RET_ALLOW),
    ];
    let install = move || {
        let program = libc::sock_fprog {
            len: filter.len() as u16,
            filter: filter.as_ptr().cast_mut(),
        };
        // SAFETY: the filter outlives both calls
        let done = unsafe {
            libc::prctl(libc::PR_SET_NO_NEW_PRIVS, 1, 0, 0, 0) == 0
                && libc::prctl(libc::PR_SET_SECCOMP, libc::SECCOMP_MODE_FILTER, &program) == 0
        };
        done.then_some(()).ok_or_else(std::io::Error::last_os_error)
    };
    // SAFETY: two plain system calls between fork and exec
    unsafe { command.pre_exec(install) };
}

/// a control group with a limit on memory
pub struct Group(PathBuf);

impl Group {
    /// None: not root, or this machine has none
    pub fn limited(name: &str, bytes: u64) -> Option<Group> {
        let name = format!("firnfs-{name}-{}", std::process::id());
        let own = fs::read_to_string("/proc/self/cgroup").ok()?;
        let old = own.lines().find_map(|line| line.split_once(":memory:"));
        let (group, limit) = match old {
            Some((_, path)) => {
                let above = Path::new("/sys/fs/cgroup/memory").join(path.trim_start_matches('/'));
                (above.join(name), "memory.limit_in_bytes")
            }
            None => (Path::new("/sys/fs/cgroup").join(name), "memory.max"),
        };
        fs::create_dir(&group).ok()?;
        let group = Group(group);
        fs::write(group.0.join(limit), bytes.to_string()).ok()?;
        Some(group)
    }

    pub fn command(&self, program: &str) -> Command {
        let mut inside = Command::new("sh");
        inside
            .args(["-c", "echo $$ > \"$0\" && exec \"$@\""])
            .arg(self.0.join("cgroup.procs"))
            .arg(program);
        inside
    }
}

impl Drop for Group {
    fn drop(&mut self) {
        let _ = fs::remove_dir(&self.0);
    }
}

impl Bench {
    pub fn new(name: &str) -> Option<Bench> {
        Bench::sized(name, "64M")
    }

    pub fn sized(name: &str, size: &str) -> Option<Bench> {
        if !Path::new("/dev/fuse").exists() {
            eprintln!("skipped: no /dev/fuse");
            return None;
        }
        let root = std::env::temp_dir().join(format!("firnfs-{name}-{}", std::process::id()));
        fs::create_dir_all(root.join("mnt")).unwrap();
        fs::create_dir_all(root.join("ref")).unwrap();
        let mkfs = Command::new(env!("CARGO_BIN_EXE_firnfs"))
            .arg("mkfs")
            .arg(root.join("img"))
            .arg(size)
            .status();
        assert!(mkfs.unwrap().success());
        Some(Bench {
            image: root.join("img"),
            root,
            server: None,
            options: &[],
            said: None,
            group: None,
            program: env!("CARGO_BIN_EXE_firnfs").into(),
            denied: None,
        })
    }

    /// directory of volumes
    pub fn top(&self) -> PathBuf {
        self.root.join("mnt")
    }

    /// volume `mkfs` made
    pub fn mnt(&self) -> PathBuf {
        self.vol(1)
    }

    pub fn vol(&self, vol: u64) -> PathBuf {
        self.top().join(vol.to_string())
    }

    pub fn reference(&self) -> PathBuf {
        self.root.join("ref")
    }

    pub fn control(&self, verb: &str, vol: u64) -> Result<String, String> {
        self.ask(&[verb], &[&vol.to_string()])
    }

    /// another server under the same mount
    pub fn upgrade(&self) -> Result<String, String> {
        self.ask(&["upgrade"], &[])
    }

    fn ask(&self, verb: &[&str], args: &[&str]) -> Result<String, String> {
        let done = Command::new(env!("CARGO_BIN_EXE_firnfs"))
            .args(verb)
            .arg(self.top())
            .args(args)
            .output()
            .unwrap();
        let text = |bytes: &[u8]| String::from_utf8_lossy(bytes).trim().to_string();
        match done.status.success() {
            true => Ok(text(&done.stdout)),
            false => Err(text(&done.stderr)),
        }
    }

    pub fn fork(&self, from: u64) -> u64 {
        self.control("fork", from).unwrap().parse().unwrap()
    }

    pub fn seal(&self, vol: u64) {
        self.control("seal", vol).unwrap();
    }

    pub fn mount(&mut self) {
        let said = OpenOptions::new()
            .create(true)
            .append(true)
            .open(self.said.as_deref().unwrap_or(&self.root.join("said")))
            .unwrap();
        let mut server = match &self.group {
            Some(group) => group.command(&self.program.to_string_lossy()),
            None => Command::new(&self.program),
        };
        server
            .arg("mount")
            .arg(&self.image)
            .arg(self.top())
            .args(MOUNT_OPTIONS.unwrap_or_default().split_whitespace())
            .args(self.options)
            .stderr(said);
        if let Some(call) = self.denied {
            deny(&mut server, call);
        }
        self.server = Some(server.spawn().unwrap());
        let device = fs::metadata(&self.root).unwrap().dev();
        let deadline = Instant::now() + Duration::from_secs(10);
        // not to be asked at all: the mount of a server that was killed
        while fs::metadata(self.top()).is_ok_and(|on| on.dev() == device) {
            assert!(Instant::now() < deadline, "mount did not appear");
            std::thread::sleep(Duration::from_millis(10));
        }
    }

    /// retried: a sibling test's forked child may hold fds briefly
    pub fn unmount(&mut self) {
        let deadline = Instant::now() + Duration::from_secs(10);
        let unmount = || {
            Command::new("fusermount3")
                .arg("-u")
                .arg(self.top())
                .status()
        };
        while !unmount().unwrap().success() {
            assert!(Instant::now() < deadline, "mount stayed busy");
            std::thread::sleep(Duration::from_millis(50));
        }
        if let Some(mut server) = self.server.take() {
            let _ = server.wait();
        }
    }

    pub fn kill(&mut self) {
        if let Some(mut server) = self.server.take() {
            server.kill().unwrap();
            server.wait().unwrap();
        }
        // lazy: a sibling's child may hold it. not mounted: fine too
        let _ = Command::new("fusermount3")
            .arg("-uz")
            .arg(self.top())
            .output();
    }
}

impl Drop for Bench {
    fn drop(&mut self) {
        self.kill();
        if std::thread::panicking() {
            let said = fs::read_to_string(self.root.join("said"));
            eprintln!("the server said:\n{}", said.unwrap_or_default());
        }
        let _ = fs::remove_dir_all(&self.root);
    }
}
