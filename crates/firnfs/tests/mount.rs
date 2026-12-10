//! Drives a real mount and a plain directory with the same random
//! operations and compares the two trees, across a clean remount and a
//! `kill -9`. This is the test for the unverified shell.
//!
//! Skipped where FUSE is unavailable.

use std::fs::{self, File, Permissions};
use std::io::ErrorKind;
use std::io::Write;
use std::os::fd::AsRawFd;
use std::os::unix::fs::{symlink, FileExt, MetadataExt, PermissionsExt};
use std::path::{Path, PathBuf};
use std::process::{Child, Command};
use std::time::{Duration, Instant};

struct Rng(u64);

impl Rng {
    fn next(&mut self) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0
    }

    fn below(&mut self, n: u64) -> u64 {
        self.next() % n
    }
}

/// Extra `firnfs mount` options, so CI can run the suite once per transport.
const MOUNT_OPTIONS: Option<&str> = option_env!("FIRNFS_MOUNT_OPTIONS");

/// A scratch directory holding the image, the mountpoint and the reference
/// tree. Unmounts and removes everything on drop.
struct Bench {
    root: PathBuf,
    server: Option<Child>,
    /// Further `firnfs mount` options.
    options: &'static [&'static str],
}

impl Bench {
    fn new(name: &str) -> Option<Bench> {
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
            .arg("64M")
            .status();
        assert!(mkfs.unwrap().success());
        Some(Bench {
            root,
            server: None,
            options: &[],
        })
    }

    /// Where the filesystem is mounted: the directory of its volumes.
    fn top(&self) -> PathBuf {
        self.root.join("mnt")
    }

    /// The volume `mkfs` made.
    fn mnt(&self) -> PathBuf {
        self.vol(1)
    }

    fn vol(&self, vol: u64) -> PathBuf {
        self.top().join(vol.to_string())
    }

    fn reference(&self) -> PathBuf {
        self.root.join("ref")
    }

    fn control(&self, verb: &str, vol: u64) -> Result<String, String> {
        let done = Command::new(env!("CARGO_BIN_EXE_firnfs"))
            .arg(verb)
            .arg(self.top())
            .arg(vol.to_string())
            .output()
            .unwrap();
        let text = |bytes: &[u8]| String::from_utf8_lossy(bytes).trim().to_string();
        match done.status.success() {
            true => Ok(text(&done.stdout)),
            false => Err(text(&done.stderr)),
        }
    }

    fn fork(&self, from: u64) -> u64 {
        self.control("fork", from).unwrap().parse().unwrap()
    }

    fn seal(&self, vol: u64) {
        self.control("seal", vol).unwrap();
    }

    fn mount(&mut self) {
        let mut server = Command::new(env!("CARGO_BIN_EXE_firnfs"));
        server
            .arg("mount")
            .arg(self.root.join("img"))
            .arg(self.top())
            .args(MOUNT_OPTIONS.unwrap_or_default().split_whitespace())
            .args(self.options);
        self.server = Some(server.spawn().unwrap());
        let device = fs::metadata(&self.root).unwrap().dev();
        let deadline = Instant::now() + Duration::from_secs(10);
        while fs::metadata(self.top()).unwrap().dev() == device {
            assert!(Instant::now() < deadline, "mount did not appear");
            std::thread::sleep(Duration::from_millis(10));
        }
    }

    fn unmount(&mut self) {
        let _ = Command::new("fusermount3")
            .arg("-u")
            .arg(self.top())
            .status();
        if let Some(mut server) = self.server.take() {
            let _ = server.wait();
        }
    }

    fn kill(&mut self) {
        if let Some(mut server) = self.server.take() {
            server.kill().unwrap();
            server.wait().unwrap();
        }
        let _ = Command::new("fusermount3")
            .arg("-u")
            .arg(self.top())
            .status();
    }
}

impl Drop for Bench {
    fn drop(&mut self) {
        self.kill();
        let _ = fs::remove_dir_all(&self.root);
    }
}

/// One random operation, applied identically under `root`. Returns the
/// outcome in a form two filesystems should agree on.
fn step(rng: &mut Rng, root: &Path) -> String {
    let mut path = || {
        let depth = 1 + rng.below(3);
        (0..depth).fold(root.to_path_buf(), |path, _| {
            path.join(format!("n{}", rng.below(4)))
        })
    };
    let (a, b) = (path(), path());
    let bytes: Vec<u8> = (0..rng.below(5000)).map(|_| rng.next() as u8).collect();
    let offset = rng.below(8000);
    let outcome = match rng.below(10) {
        9 => fs::hard_link(&a, &b),
        0 => fs::create_dir(&a),
        1 => File::create(&a).and_then(|mut file| file.write_all(&bytes)),
        2 => File::options()
            .write(true)
            .open(&a)
            .and_then(|file| file.write_all_at(&bytes, offset)),
        3 => File::options()
            .write(true)
            .open(&a)
            .and_then(|file| file.set_len(offset)),
        4 => fs::remove_file(&a),
        5 => fs::remove_dir(&a),
        6 => fs::rename(&a, &b),
        7 => symlink(format!("n{}", rng.below(4)), &a),
        _ => fs::read(&a).map(drop),
    };
    format!("{:?}", outcome.map_err(|e| e.kind()))
}

fn snapshot(root: &Path) -> Vec<(PathBuf, String)> {
    fn walk(root: &Path, dir: &Path, out: &mut Vec<(PathBuf, String)>) {
        let mut entries: Vec<_> = fs::read_dir(dir)
            .unwrap()
            .map(|entry| entry.unwrap().path())
            .collect();
        entries.sort();
        for path in entries {
            let meta = fs::symlink_metadata(&path).unwrap();
            let content = if meta.is_symlink() {
                format!("-> {:?}", fs::read_link(&path).unwrap())
            } else if meta.is_dir() {
                // Link counts of directories are not compared.
                out.push((
                    path.strip_prefix(root).unwrap().to_path_buf(),
                    format!("{:o} dir", meta.mode()),
                ));
                walk(root, &path, out);
                continue;
            } else {
                format!("{:?}", fs::read(&path).unwrap())
            };
            out.push((
                path.strip_prefix(root).unwrap().to_path_buf(),
                format!("{:o} {} {content}", meta.mode(), meta.nlink()),
            ));
            if meta.is_dir() {
                walk(root, &path, out);
            }
        }
    }
    let mut out = Vec::new();
    walk(root, root, &mut out);
    out
}

/// A copy of the tree at `from`, modes and links kept, at `to`.
fn copy(from: &Path, to: &Path) {
    let done = Command::new("cp").arg("-a").arg(from).arg(to).status();
    assert!(done.unwrap().success());
}

fn sync(dir: &Path) {
    File::open(dir).unwrap().sync_all().unwrap();
}

#[test]
fn mount_agrees_with_a_plain_directory() {
    let Some(mut bench) = Bench::new("agree") else {
        return;
    };
    bench.mount();
    let (mut ours, mut theirs) = (Rng(42), Rng(42));
    for round in 0..3000 {
        assert_eq!(
            step(&mut ours, &bench.mnt()),
            step(&mut theirs, &bench.reference()),
            "round {round}"
        );
    }
    let expected = snapshot(&bench.reference());
    assert_eq!(snapshot(&bench.mnt()), expected);

    bench.unmount();
    bench.mount();
    assert_eq!(snapshot(&bench.mnt()), expected, "after remount");

    sync(&bench.mnt());
    bench.kill();
    bench.mount();
    assert_eq!(snapshot(&bench.mnt()), expected, "after kill");
}

#[test]
fn space_comes_back_after_overwrites() {
    let Some(mut bench) = Bench::new("space") else {
        return;
    };
    bench.mount();
    let block = vec![7u8; 4 << 20];
    // 64 MiB image, 32 MiB usable: forty rewrites only fit if old data is
    // reclaimed.
    for _ in 0..40 {
        fs::write(bench.mnt().join("big"), &block).unwrap();
    }
    assert_eq!(fs::read(bench.mnt().join("big")).unwrap(), block);
}

/// Forks start as their parent and then go their own way, each matching a
/// plain copy that got the same operations. The sealed parent stays as it
/// was through all of it.
#[test]
fn forks_agree_with_plain_copies() {
    forks_agree("forks", &[]);
}

/// The same with every volume's files its own to the kernel.
#[test]
fn unshared_forks_agree_with_plain_copies() {
    forks_agree("unshared", &["--unshared"]);
}

fn forks_agree(name: &str, options: &'static [&'static str]) {
    let Some(mut bench) = Bench::new(name) else {
        return;
    };
    bench.options = options;
    bench.mount();
    let plain = |vol: u64| bench.reference().join(vol.to_string());
    fs::create_dir(plain(1)).unwrap();
    let (mut ours, mut theirs) = (Rng(7), Rng(7));
    let mut work = |vol: u64, rounds: usize| {
        for round in 0..rounds {
            assert_eq!(
                step(&mut ours, &bench.vol(vol)),
                step(&mut theirs, &plain(vol)),
                "volume {vol}, round {round}"
            );
        }
    };
    work(1, 600);
    bench.seal(1);
    let (a, b) = (bench.fork(1), bench.fork(1));
    copy(&plain(1), &plain(a));
    copy(&plain(1), &plain(b));
    work(a, 600);
    work(b, 600);
    bench.seal(a);
    let c = bench.fork(a);
    copy(&plain(a), &plain(c));
    work(c, 600);
    work(b, 300);

    let all = [1, a, b, c];
    let expected: Vec<_> = all.iter().map(|vol| snapshot(&plain(*vol))).collect();
    let check = |bench: &Bench, when: &str| {
        for (vol, expected) in all.iter().zip(&expected) {
            assert_eq!(&snapshot(&bench.vol(*vol)), expected, "volume {vol} {when}");
        }
    };
    check(&bench, "at once");
    bench.unmount();
    bench.mount();
    check(&bench, "after remount");
    sync(&bench.top());
    bench.kill();
    bench.mount();
    check(&bench, "after kill");
}

/// Whether the first page of `file` is in the kernel's page cache.
fn cached(file: &File) -> bool {
    // SAFETY: maps one page read-only, asks about it, and unmaps it.
    unsafe {
        let page = libc::mmap(
            std::ptr::null_mut(),
            4096,
            libc::PROT_READ,
            libc::MAP_SHARED,
            file.as_raw_fd(),
            0,
        );
        assert_ne!(page, libc::MAP_FAILED);
        let mut resident = 0u8;
        assert_eq!(libc::mincore(page, 4096, &mut resident), 0);
        libc::munmap(page, 4096);
        resident & 1 == 1
    }
}

/// A file no fork has changed is one inode to the kernel, so reading it
/// in one volume fills the cache for all. The first change through a fork
/// gives that fork its own file and leaves the others alone.
#[test]
fn forks_share_cached_pages_until_one_writes() {
    let Some(mut bench) = Bench::new("share") else {
        return;
    };
    bench.mount();
    let text = vec![b'x'; 3 * 4096];
    fs::write(bench.mnt().join("lib"), &text).unwrap();
    bench.seal(1);
    let (a, b) = (bench.fork(1), bench.fork(1));
    // A fresh mount, so nothing is cached yet.
    bench.unmount();
    bench.mount();
    let (in_a, in_b) = (bench.vol(a).join("lib"), bench.vol(b).join("lib"));
    assert!(!cached(&File::open(&in_b).unwrap()));
    assert_eq!(fs::read(&in_a).unwrap(), text);
    assert!(cached(&File::open(&in_b).unwrap()), "pages are not shared");

    let mut file = File::options().append(true).open(&in_a).unwrap();
    file.write_all(b"mine").unwrap();
    drop(file);
    assert_eq!(fs::read(&in_a).unwrap().len(), text.len() + 4);
    assert_eq!(fs::read(&in_b).unwrap(), text);
    assert_eq!(fs::read(bench.mnt().join("lib")).unwrap(), text);
    // The inode number stays: it is the file's place in its volume.
    let ino = |path: &Path| fs::metadata(path).unwrap().ino();
    assert_eq!(ino(&in_a), ino(&in_b));

    fs::set_permissions(&in_b, Permissions::from_mode(0o600)).unwrap();
    let mode = |path: &Path| fs::metadata(path).unwrap().mode() & 0o777;
    assert_eq!((mode(&in_b), mode(&in_a)), (0o600, 0o644));
    assert_eq!(mode(&bench.mnt().join("lib")), 0o644);
}

#[test]
fn a_sealed_volume_refuses_every_change() {
    let Some(mut bench) = Bench::new("sealed") else {
        return;
    };
    bench.mount();
    let file = bench.mnt().join("file");
    fs::write(&file, b"kept").unwrap();
    fs::create_dir(bench.mnt().join("dir")).unwrap();
    bench.seal(1);
    let refused = |done: std::io::Result<()>| {
        assert_eq!(done.unwrap_err().kind(), ErrorKind::ReadOnlyFilesystem);
    };
    refused(fs::write(&file, b"lost"));
    refused(File::options().append(true).open(&file).map(drop));
    refused(fs::write(bench.mnt().join("new"), b""));
    refused(fs::remove_file(&file));
    refused(fs::rename(&file, bench.mnt().join("moved")));
    refused(fs::set_permissions(&file, Permissions::from_mode(0o600)));
    refused(fs::set_permissions(
        bench.mnt().join("dir"),
        Permissions::from_mode(0o700),
    ));
    assert_eq!(fs::read(&file).unwrap(), b"kept");

    let fork = bench.fork(1);
    assert!(bench.control("drop", 1).is_err(), "dropped under a fork");
    bench.control("drop", fork).unwrap();
    bench.control("drop", 1).unwrap();
    assert!(!bench.vol(1).exists());
    assert!(
        bench.control("drop", 0).is_err(),
        "dropped the empty volume"
    );
}

/// Two names of one file stay one file in a fork: a write through either
/// shows through the other, though the kernel first knew both as the
/// parent's shared inode.
#[test]
fn hard_links_in_a_fork_stay_one_file() {
    let Some(mut bench) = Bench::new("links") else {
        return;
    };
    bench.mount();
    let (one, two) = (bench.mnt().join("one"), bench.mnt().join("two"));
    fs::write(&one, b"base").unwrap();
    fs::hard_link(&one, &two).unwrap();
    assert_eq!(fs::metadata(&one).unwrap().nlink(), 2);
    bench.seal(1);
    let fork = bench.fork(1);
    let (one, two) = (bench.vol(fork).join("one"), bench.vol(fork).join("two"));
    assert_eq!(fs::read(&two).unwrap(), b"base");
    assert_eq!(fs::read(&one).unwrap(), b"base");
    fs::write(&one, b"changed").unwrap();
    let deadline = Instant::now() + Duration::from_secs(5);
    while fs::read(&two).unwrap() != b"changed" {
        assert!(
            Instant::now() < deadline,
            "the other name kept the old file"
        );
        std::thread::sleep(Duration::from_millis(1));
    }
    fs::remove_file(&one).unwrap();
    assert_eq!(fs::metadata(&two).unwrap().nlink(), 1);
    assert_eq!(fs::read(bench.mnt().join("two")).unwrap(), b"base");

    let pipe = bench.vol(fork).join("pipe");
    let made = Command::new("mkfifo").arg(&pipe).status().unwrap();
    assert!(made.success());
    assert_eq!(
        fs::metadata(&pipe).unwrap().mode() & libc::S_IFMT,
        libc::S_IFIFO
    );
}

/// Many threads make their first change to the same inherited files at
/// once, some in a fork of their own and some sharing one. Each fork must
/// end with exactly what was written through it, and the parent with what
/// it was sealed with.
#[test]
fn concurrent_first_writes_stay_in_their_forks() {
    let Some(mut bench) = Bench::new("race") else {
        return;
    };
    bench.mount();
    const FILES: usize = 40;
    for n in 0..FILES {
        fs::write(bench.mnt().join(format!("f{n}")), format!("base{n}")).unwrap();
    }
    bench.seal(1);
    let forks: Vec<u64> = (0..4).map(|_| bench.fork(1)).collect();
    // Two writers per fork, each taking every other file.
    std::thread::scope(|scope| {
        for (at, fork) in forks.iter().enumerate() {
            for half in 0..2 {
                let dir = bench.vol(*fork);
                scope.spawn(move || {
                    for n in (half..FILES).step_by(2) {
                        let path = dir.join(format!("f{n}"));
                        match (n + at) % 3 {
                            0 => {
                                let mut file = File::options().append(true).open(&path).unwrap();
                                file.write_all(format!("+{at}").as_bytes()).unwrap();
                            }
                            1 => fs::write(&path, format!("new{at}")).unwrap(),
                            _ => fs::set_permissions(&path, Permissions::from_mode(0o600)).unwrap(),
                        }
                    }
                });
            }
        }
    });
    let check = |bench: &Bench| {
        for n in 0..FILES {
            let name = format!("f{n}");
            assert_eq!(
                fs::read(bench.mnt().join(&name)).unwrap(),
                format!("base{n}").as_bytes()
            );
            for (at, fork) in forks.iter().enumerate() {
                let path = bench.vol(*fork).join(&name);
                let (text, mode) = match (n + at) % 3 {
                    0 => (format!("base{n}+{at}"), 0o644),
                    1 => (format!("new{at}"), 0o644),
                    _ => (format!("base{n}"), 0o600),
                };
                assert_eq!(fs::read(&path).unwrap(), text.as_bytes(), "{path:?}");
                assert_eq!(
                    fs::metadata(&path).unwrap().mode() & 0o777,
                    mode,
                    "{path:?}"
                );
            }
        }
    };
    check(&bench);
    bench.unmount();
    bench.mount();
    check(&bench);
}
