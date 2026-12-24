//! another server in the place of a running one: nobody on the mount
//! may notice

mod bench;

use bench::{Bench, Rng};
use std::collections::BTreeMap;
use std::fs::{self, File, OpenOptions};
use std::io::{self, Read, Write};
use std::os::unix::fs::{FileExt, OpenOptionsExt, PermissionsExt};
use std::path::Path;
use std::process::Command;
use std::sync::atomic::{AtomicBool, Ordering};
use std::thread;
use std::time::Duration;

/// names come, move and go, and are what a map says
fn names(dir: &Path, stop: &AtomicBool) -> io::Result<u64> {
    let (mut rng, mut there, mut n) = (Rng(3), BTreeMap::new(), 0);
    while !stop.load(Ordering::Relaxed) {
        n += 1;
        let name = rng.below(100);
        let path = |name: u64| dir.join(name.to_string());
        match (rng.below(4), there.contains_key(&name)) {
            (0, false) => {
                let mut file = File::create_new(path(name))?;
                file.write_all(n.to_string().as_bytes())?;
                there.insert(name, n);
            }
            (0, true) => {
                fs::remove_file(path(name))?;
                there.remove(&name);
            }
            (1, true) => {
                let to = rng.below(100);
                fs::rename(path(name), path(to))?;
                let n = there.remove(&name).unwrap();
                there.insert(to, n);
            }
            (_, true) => {
                let kept = fs::read_to_string(path(name))?;
                assert_eq!(kept, there[&name].to_string());
            }
            (_, false) => assert!(!path(name).exists()),
        }
    }
    let mut listed: Vec<u64> = fs::read_dir(dir)?
        .map(|entry| Ok(entry?.file_name().to_string_lossy().parse().unwrap()))
        .collect::<io::Result<_>>()?;
    listed.sort();
    assert!(there.keys().copied().eq(listed));
    Ok(n)
}

/// a file without a name, held by one descriptor
fn unnamed(dir: &Path, stop: &AtomicBool) -> io::Result<u64> {
    let path = dir.join("unnamed");
    let file = (OpenOptions::new().read(true).write(true))
        .create_new(true)
        .open(&path)?;
    fs::remove_file(&path)?;
    let mut n = 0u64;
    while !stop.load(Ordering::Relaxed) {
        n += 1;
        let (at, mut got) = (n * 12_345 % 1_000_000, [0; 8]);
        file.write_all_at(&n.to_le_bytes(), at)?;
        if n % 7 == 0 {
            file.sync_all()?;
        }
        file.read_exact_at(&mut got, at)?;
        assert_eq!(got, n.to_le_bytes());
    }
    Ok(n)
}

const LISTED: usize = 3000;

/// a listing goes on where it stopped, however long ago
fn listing(dir: &Path, stop: &AtomicBool) -> io::Result<u64> {
    let mut n = 0;
    while !stop.load(Ordering::Relaxed) {
        n += 1;
        let mut names = Vec::new();
        for entry in fs::read_dir(dir)? {
            names.push(entry?.file_name());
            if names.len().is_multiple_of(500) {
                thread::sleep(Duration::from_millis(20));
            }
        }
        names.sort();
        names.dedup();
        assert_eq!(names.len(), LISTED);
    }
    Ok(n)
}

/// first changes in forks, through names and descriptors
fn forks(bench: &Bench, stop: &AtomicBool) -> io::Result<u64> {
    let mut n = 0;
    while !stop.load(Ordering::Relaxed) {
        n += 1;
        let vol = bench.fork(1);
        let file = |k: u64| bench.vol(vol).join(format!("base/{k}"));
        (OpenOptions::new().append(true))
            .open(file(1))?
            .write_all(b" more")?;
        fs::set_permissions(file(2), fs::Permissions::from_mode(0o600))?;
        fs::rename(file(3), file(4))?;
        assert_eq!(fs::read_to_string(file(1))?, "1 more");
        assert_eq!(fs::read_to_string(file(4))?, "3");
        assert_eq!(fs::read_to_string(bench.vol(1).join("base/1"))?, "1");
        bench.control("drop", vol).unwrap();
    }
    Ok(n)
}

fn upgrades(name: &str, options: &'static [&'static str]) {
    let Some(mut bench) = Bench::sized(name, "256M") else {
        return;
    };
    bench.options = options;
    bench.mount();
    let base = bench.mnt();
    fs::create_dir(base.join("base")).unwrap();
    for k in 0..5 {
        fs::write(base.join(format!("base/{k}")), k.to_string()).unwrap();
    }
    bench.seal(1);
    let work = bench.vol(bench.fork(1));
    for dir in ["names", "listing"] {
        fs::create_dir(work.join(dir)).unwrap();
    }
    for k in 0..LISTED {
        File::create(work.join(format!("listing/a name of some length {k}"))).unwrap();
    }
    let stop = AtomicBool::new(false);
    let server = bench.server.as_ref().unwrap().id();
    thread::scope(|threads| {
        let (stop, bench, work) = (&stop, &bench, &work);
        let workers = [
            threads.spawn(|| names(&work.join("names"), stop)),
            threads.spawn(|| unnamed(work, stop)),
            threads.spawn(|| listing(&work.join("listing"), stop)),
            threads.spawn(|| forks(bench, stop)),
        ];
        for _ in 0..40 {
            thread::sleep(Duration::from_millis(30));
            bench.upgrade().unwrap();
        }
        stop.store(true, Ordering::Relaxed);
        for worker in workers {
            assert!(worker.join().unwrap().unwrap() > 0);
        }
    });
    // the same process
    let running = fs::read_link(format!("/proc/{server}/exe")).unwrap();
    assert_eq!(running, bench.program);
    let used = |bench: &Bench| bench.control("usage", 1).unwrap();
    let before = used(&bench);
    bench.unmount();
    bench.mount();
    assert_eq!(used(&bench), before);
    bench.unmount();
}

#[test]
fn programs_go_on_over_upgrades() {
    upgrades("upgrades", &[]);
}

#[test]
fn programs_go_on_over_upgrades_unshared() {
    upgrades("upgrades-unshared", &["--unshared"]);
}

/// by a process of its own: one that another test starts meanwhile would
/// have the copy open for writing, and nobody can run it then
fn copy(from: &Path, to: &Path) {
    let done = Command::new("cp").arg(from).arg(to).status().unwrap();
    assert!(done.success());
}

/// what cannot take its place leaves the server as it is
#[test]
fn an_upgrade_that_cannot_be_changes_nothing() {
    let Some(mut bench) = Bench::new("refused") else {
        return;
    };
    let real = bench.program.clone();
    bench.program = bench.root.join("firnfs");
    copy(&real, &bench.program);
    bench.mount();
    let kept = bench.mnt().join("kept");
    let mut open = File::create(&kept).unwrap();
    let there = |bench: &Bench, open: &mut File, n: usize| {
        open.write_all(b"x").unwrap();
        assert_eq!(fs::read(&kept).unwrap().len(), n);
        assert!(bench.fork(0) > 0);
    };
    bench.upgrade().unwrap();
    there(&bench, &mut open, 1);
    // one of another version, and none
    fs::remove_file(&bench.program).unwrap();
    let mut other = (OpenOptions::new().create_new(true).write(true))
        .mode(0o755)
        .open(&bench.program)
        .unwrap();
    other.write_all(b"#!/bin/sh\nexit 1\n").unwrap();
    drop(other);
    let refused = bench.upgrade().unwrap_err();
    assert!(refused.contains("only mount anew"), "{refused}");
    there(&bench, &mut open, 2);
    fs::remove_file(&bench.program).unwrap();
    let refused = bench.upgrade().unwrap_err();
    assert!(refused.contains("No such file"), "{refused}");
    there(&bench, &mut open, 3);
    // a stream would be lost with the process
    copy(&real, &bench.program);
    let vol = bench.fork(0);
    let mut stream = (OpenOptions::new().write(true))
        .custom_flags(libc::O_DIRECT)
        .open(bench.top().join(format!("{vol}.tar")))
        .unwrap();
    stream.write_all(&[0; 512]).unwrap();
    let refused = bench.upgrade().unwrap_err();
    assert!(refused.contains("tar stream"), "{refused}");
    stream.write_all(&[0; 512]).unwrap();
    stream.sync_all().unwrap();
    bench.upgrade().unwrap();
    there(&bench, &mut open, 4);
    let mut said = String::new();
    File::open(bench.root.join("said"))
        .and_then(|mut file| file.read_to_string(&mut said))
        .unwrap();
    assert_eq!(said.matches("no upgrade").count(), 3, "{said}");
    drop((open, stream));
    bench.unmount();
}

/// it would wait for itself
#[test]
fn no_upgrade_to_a_program_on_the_mount() {
    let Some(mut bench) = Bench::new("within") else {
        return;
    };
    let real = bench.program.clone();
    bench.program = bench.top().join("firnfs");
    copy(&real, &bench.program);
    bench.options = &["--volume", "1"];
    bench.mount();
    // the mount covers the one it came from
    assert!(!bench.program.exists());
    copy(&real, &bench.program);
    let refused = bench.upgrade().unwrap_err();
    assert!(refused.contains("filesystem it serves"), "{refused}");
    assert_eq!(fs::read(&bench.program).unwrap(), fs::read(&real).unwrap());
    bench.unmount();
}

/// a bug in the server costs one request, and the server starts anew
#[test]
#[cfg(debug_assertions)]
fn a_panic_fails_one_request() {
    let Some(mut bench) = Bench::new("panic") else {
        return;
    };
    bench.mount();
    let mut open = File::create(bench.mnt().join("open")).unwrap();
    let failed = fs::metadata(bench.mnt().join("a name that panics")).unwrap_err();
    assert_eq!(failed.raw_os_error(), Some(libc::EIO));
    // the process is the same, its program another
    let server = bench.server.as_ref().unwrap().id();
    let resumed = || fs::read_to_string(format!("/proc/{server}/cmdline")).unwrap();
    let said = || fs::read_to_string(bench.root.join("said")).unwrap();
    // the server allows itself 10 s to stop its requests, and says if
    // it gave up
    for _ in 0..3000 {
        if resumed().contains("resume") || said().contains("no upgrade") {
            break;
        }
        thread::sleep(Duration::from_millis(10));
    }
    // on one line: CI shows the first
    assert!(
        resumed().contains("resume"),
        "{}",
        said().replace('\n', " | ")
    );
    open.write_all(b"written").unwrap();
    open.sync_all().unwrap();
    assert_eq!(
        fs::read(bench.mnt().join("open")).unwrap(),
        b"written".as_slice()
    );
    drop(open);
    assert!(said().contains("bug, one request fails"), "{}", said());
    bench.unmount();
}
