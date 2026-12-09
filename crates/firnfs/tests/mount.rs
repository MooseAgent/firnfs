//! Drives a real mount and a plain directory with the same random
//! operations and compares the two trees, across a clean remount and a
//! `kill -9`. This is the test for the unverified shell.
//!
//! Skipped where FUSE is unavailable.

use std::fs::{self, File};
use std::io::Write;
use std::os::unix::fs::{symlink, FileExt, MetadataExt};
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
        Some(Bench { root, server: None })
    }

    fn mnt(&self) -> PathBuf {
        self.root.join("mnt")
    }

    fn reference(&self) -> PathBuf {
        self.root.join("ref")
    }

    fn mount(&mut self) {
        let mut server = Command::new(env!("CARGO_BIN_EXE_firnfs"));
        server
            .arg("mount")
            .arg(self.root.join("img"))
            .arg(self.mnt())
            .args(MOUNT_OPTIONS.unwrap_or_default().split_whitespace());
        self.server = Some(server.spawn().unwrap());
        let device = fs::metadata(&self.root).unwrap().dev();
        let deadline = Instant::now() + Duration::from_secs(10);
        while fs::metadata(self.mnt()).unwrap().dev() == device {
            assert!(Instant::now() < deadline, "mount did not appear");
            std::thread::sleep(Duration::from_millis(10));
        }
    }

    fn unmount(&mut self) {
        let _ = Command::new("fusermount3")
            .arg("-u")
            .arg(self.mnt())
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
            .arg(self.mnt())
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
    let outcome = match rng.below(9) {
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
                "dir".to_string()
            } else {
                format!("{:?}", fs::read(&path).unwrap())
            };
            out.push((
                path.strip_prefix(root).unwrap().to_path_buf(),
                format!("{:o} {content}", meta.mode()),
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
