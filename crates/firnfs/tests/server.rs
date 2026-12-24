//! the server as the host sees it: started, asked to stop, in fstab

mod bench;

use bench::{Bench, Group};
use std::fs::{self, File};
use std::io::{Read, Write};
use std::os::unix::fs::{symlink, MetadataExt};
use std::path::Path;
use std::process::Command;
use std::time::{Duration, Instant};

fn eventually(what: &str, mut done: impl FnMut() -> bool) {
    let deadline = Instant::now() + Duration::from_secs(10);
    while !done() {
        assert!(Instant::now() < deadline, "{what}");
        std::thread::sleep(Duration::from_millis(10));
    }
}

fn mounted(at: &Path) -> bool {
    let above = at.parent().unwrap();
    fs::metadata(at).is_ok_and(|on| on.dev() != fs::metadata(above).unwrap().dev())
}

#[test]
fn sigterm_unmounts_and_keeps_what_was_written() {
    let Some(mut bench) = Bench::new("sigterm") else {
        return;
    };
    bench.mount();
    fs::write(bench.mnt().join("before"), "kept").unwrap();
    // its last user outlives the request
    let mut open = File::create(bench.mnt().join("open")).unwrap();
    let mut server = bench.server.take().unwrap();
    // SAFETY: plain call on our own child
    unsafe { libc::kill(server.id() as i32, libc::SIGTERM) };
    eventually("still mounted", || !mounted(&bench.top()));
    open.write_all(b"kept too").unwrap();
    assert!(server.try_wait().unwrap().is_none(), "left its last user");
    drop(open);
    assert!(server.wait().unwrap().success());
    bench.mount();
    assert_eq!(
        fs::read_to_string(bench.mnt().join("before")).unwrap(),
        "kept"
    );
    assert_eq!(
        fs::read_to_string(bench.mnt().join("open")).unwrap(),
        "kept too"
    );
}

/// their reader is gone, or the disk with the log is full
#[test]
fn messages_that_cannot_go_out_do_not_stop_it() {
    let Some(mut bench) = Bench::new("unheard") else {
        return;
    };
    bench.said = Some("/dev/full".into());
    bench.mount();
    fs::write(bench.mnt().join("f"), "there").unwrap();
    let mut open = File::open(bench.mnt().join("f")).unwrap();
    let mut server = bench.server.take().unwrap();
    // SAFETY: plain call on our own child. it says that it was asked to stop
    unsafe { libc::kill(server.id() as i32, libc::SIGTERM) };
    eventually("still mounted", || !mounted(&bench.top()));
    let mut there = String::new();
    open.read_to_string(&mut there).unwrap();
    assert_eq!(there, "there");
    drop(open);
    assert!(server.wait().unwrap().success());
}

/// dirty pages could fill it, and to write them back the server needs
/// some of it
#[test]
fn a_program_under_one_memory_limit_with_the_server_gets_done() {
    let Some(mut bench) = Bench::sized("limit", "512M") else {
        return;
    };
    bench.group = Group::limited("limit", 96 << 20);
    let Some(_) = &bench.group else {
        eprintln!("skipped: no control group to be had");
        return;
    };
    bench.mount();
    let mut writer = (bench.group.as_ref().unwrap().command("dd"))
        .args(["if=/dev/zero", "bs=1M", "count=400", "conv=fsync"])
        .arg(format!("of={}", bench.mnt().join("f").display()))
        .spawn()
        .unwrap();
    let deadline = Instant::now() + Duration::from_secs(60);
    let done = loop {
        if let Some(done) = writer.try_wait().unwrap() {
            break done;
        }
        assert!(Instant::now() < deadline, "the writer hangs");
        std::thread::sleep(Duration::from_millis(50));
    };
    assert!(done.success());
    bench.unmount();
}

/// as mount(8) calls it for a line in fstab
#[test]
fn one_volume_mounts_as_a_filesystem_of_its_own() {
    let Some(bench) = Bench::new("fstab") else {
        return;
    };
    let helper = bench.root.join("mount.fuse.firnfs");
    symlink(env!("CARGO_BIN_EXE_firnfs"), &helper).unwrap();
    let mount = |image: &str, options: &str| {
        Command::new(&helper)
            .arg(bench.root.join(image))
            .arg(bench.top())
            .args(["-o", options])
            .output()
            .unwrap()
    };
    // returns once it serves. twice: the second waits for the first's last commit
    for round in 0..2 {
        let done = mount("img", "rw,noatime,nofail,x-systemd.automount,volume=1");
        assert!(done.status.success(), "{done:?}");
        assert!(mounted(&bench.top()));
        let file = bench.top().join("file");
        match round {
            0 => fs::write(&file, "kept").unwrap(),
            _ => assert_eq!(fs::read_to_string(&file).unwrap(), "kept"),
        }
        let undone = Command::new("fusermount3")
            .arg("-u")
            .arg(bench.top())
            .status();
        assert!(undone.unwrap().success());
    }
    for (image, options, why) in [
        ("img", "volume=7", "no volume 7"),
        ("img", "volum=1", "unknown mount option: volum"),
        ("none", "volume=1", "No such file"),
    ] {
        let failed = mount(image, options);
        assert!(!failed.status.success());
        let said = String::from_utf8(failed.stderr).unwrap();
        assert!(said.contains(why), "{said}");
    }
}

/// a process told to keep others alive says so to the kernel
#[test]
fn a_privileged_server_is_the_last_to_be_killed_for_memory() {
    let Some(mut bench) = Bench::new("oom") else {
        return;
    };
    // needs CAP_SYS_RESOURCE, which root in a sandbox may lack
    let mine = fs::read_to_string("/proc/self/oom_score_adj").unwrap();
    let mut probe = Command::new("sh");
    probe.args(["-c", "echo -1000 > /proc/self/oom_score_adj"]);
    if mine.trim() != "0" || !probe.output().unwrap().status.success() {
        return;
    }
    bench.mount();
    let mut adjusted = String::new();
    let server = bench.server.as_ref().unwrap().id();
    File::open(format!("/proc/{server}/oom_score_adj"))
        .and_then(|mut file| file.read_to_string(&mut adjusted))
        .unwrap();
    assert_eq!(adjusted.trim(), "-1000");
}

/// a loop device, given back on drop
struct Loop(String);

impl Loop {
    /// None: not allowed to
    fn over(image: &Path) -> Option<Loop> {
        let made = Command::new("losetup")
            .args(["--show", "-f"])
            .arg(image)
            .output()
            .ok()
            .filter(|made| made.status.success())?;
        let name = String::from_utf8(made.stdout).unwrap();
        Some(Loop(name.trim().to_string()))
    }
}

impl Drop for Loop {
    fn drop(&mut self) {
        let _ = Command::new("losetup").args(["-d", &self.0]).status();
    }
}

#[test]
fn a_block_device_is_taken_whole_and_not_by_accident() {
    let Some(mut bench) = Bench::new("device") else {
        return;
    };
    let backing = bench.root.join("backing");
    File::create(&backing).unwrap().set_len(96 << 20).unwrap();
    let Some(device) = Loop::over(&backing) else {
        return;
    };
    let firnfs = |args: &[&str]| {
        let done = Command::new(env!("CARGO_BIN_EXE_firnfs"))
            .args(args)
            .output()
            .unwrap();
        (
            done.status.success(),
            String::from_utf8(done.stderr).unwrap(),
        )
    };
    let name = device.0.as_str();
    assert_eq!(firnfs(&["mkfs", name]), (true, String::new()));
    let (done, said) = firnfs(&["mkfs", name]);
    assert!(!done && said.contains("it holds data; --force"), "{said}");
    assert!(firnfs(&["mkfs", name, "--force"]).0);
    bench.image = name.into();
    bench.mount();
    let mounts = fs::read_to_string("/proc/self/mountinfo").unwrap();
    assert!(mounts.contains(" - fuseblk.firnfs "), "{mounts}");
    fs::write(bench.mnt().join("file"), vec![7; 1 << 20]).unwrap();
    // the server is told, and what follows is a crash
    assert!(Command::new("sync").status().unwrap().success());
    bench.kill();
    bench.mount();
    assert_eq!(
        fs::read(bench.mnt().join("file")).unwrap(),
        vec![7; 1 << 20]
    );
    let (done, said) = firnfs(&["mkfs", name, "--force"]);
    assert!(!done && said.contains("busy"), "{said}");
    // umount waits for the last commit: whoever opens the device next has it
    fs::write(bench.mnt().join("last"), "x").unwrap();
    bench.unmount();
    bench.mount();
    assert_eq!(fs::read(bench.mnt().join("last")).unwrap(), b"x");
    let kept = fs::read(bench.mnt().join("file")).unwrap();
    assert_eq!(kept, vec![7; 1 << 20]);
    bench.unmount();
}

/// a container's seccomp profile does this, and a sysctl. the kernel
/// offers the rings all the same, and waits for them once accepted
#[test]
fn a_server_refused_io_uring_serves_all_the_same() {
    // SAFETY: cannot fail
    if unsafe { libc::geteuid() } != 0 {
        eprintln!("skipped: a filter takes fusermount3 its set-id");
        return;
    }
    let Some(mut bench) = Bench::new("ringless") else {
        return;
    };
    bench.denied = Some(libc::SYS_io_uring_setup);
    bench.mount();
    let file = bench.mnt().join("file");
    let (done, served) = std::sync::mpsc::channel();
    std::thread::spawn(move || {
        done.send(fs::write(&file, "served").and_then(|()| fs::read(&file)))
    });
    let read = served.recv_timeout(Duration::from_secs(10));
    assert_eq!(read.expect("no answer").unwrap(), b"served");
    bench.unmount();
}

/// its mount stays, dead. the next server takes the place, not a place
/// on top of it
#[test]
fn a_killed_server_is_followed_by_the_next() {
    let Some(mut bench) = Bench::new("followed") else {
        return;
    };
    bench.mount();
    fs::write(bench.mnt().join("file"), "kept").unwrap();
    File::open(bench.mnt()).unwrap().sync_all().unwrap();
    let mut server = bench.server.take().unwrap();
    server.kill().unwrap();
    server.wait().unwrap();
    assert!(mounted(&bench.top()));
    // as the next server asks. on one line: CI shows the first
    let asked = fs::read_dir(bench.top()).and_then(|mut all| all.next().transpose());
    bench.mount();
    let file = bench.mnt().join("file");
    eventually("nobody serves", || {
        fs::read_to_string(&file).is_ok_and(|read| read == "kept")
    });
    bench.unmount();
    let said = fs::read_to_string(bench.root.join("said")).unwrap();
    assert!(
        !mounted(&bench.top()),
        "the dead mount is still below. asked after the kill, it said {asked:?}. the server said: {}",
        said.replace('\n', " | ")
    );
}
