//! a full device and a full log: what still works, and the way out

mod bench;

use bench::Bench;
use std::fs::{self, File};
use std::io::{self, Write};
use std::os::fd::AsRawFd;
use std::os::unix::fs::FileExt;
use std::path::Path;
use std::process::Command;
use std::thread;
use std::time::Duration;

const PIECE: usize = 64 << 10;

/// until the device takes no more, not a block
fn fill(path: &Path) {
    let file = File::create(path).unwrap();
    let mut at = 0;
    let mut put = |piece: usize| {
        let done = (file.write_all_at(&vec![0xaa; piece], at)).and_then(|()| file.sync_all());
        at += if done.is_ok() { piece as u64 } else { 0 };
        done.is_ok()
    };
    while put(PIECE) {}
    // once more is told of the piece that did not fit
    while put(4096) || put(4096) {}
}

fn no_space(done: io::Result<()>) -> bool {
    done.is_err_and(|e| e.raw_os_error() == Some(libc::ENOSPC))
}

fn checkpoints(bench: &Bench) -> u64 {
    let stats = Command::new(env!("CARGO_BIN_EXE_firnfs"))
        .arg("stats")
        .arg(bench.top())
        .output()
        .unwrap();
    let text = String::from_utf8(stats.stdout).unwrap();
    (text.lines())
        .find_map(|line| line.strip_prefix("checkpoint"))
        .map_or(0, |rest| {
            rest.split_whitespace().next().unwrap().parse().unwrap()
        })
}

/// until the log takes no more. how many
fn crowd(dir: &Path) -> usize {
    let name = "n".repeat(120);
    let made = (0..).take_while(|i| {
        let file = File::create(dir.join(format!("{name}{i}")));
        assert!(*i < 1_000_000, "the log never filled");
        file.is_ok()
    });
    made.count()
}

#[test]
fn a_full_log_can_be_emptied() {
    let Some(mut bench) = Bench::new("crowded") else {
        return;
    };
    bench.mount();
    let made = crowd(&bench.mnt());
    let names: Vec<_> = (fs::read_dir(bench.mnt()).unwrap())
        .map(|entry| entry.unwrap().path())
        .collect();
    assert_eq!(names.len(), made);
    for path in &names {
        fs::remove_file(path).expect("a file can be removed when the log is full");
    }
    assert!(crowd(&bench.mnt()) > made / 2, "the room did not come back");
    // and it is still a filesystem after a remount
    bench.unmount();
    bench.mount();
    assert!(fs::read_dir(bench.mnt()).unwrap().count() > made / 2);
}

/// in a fork a removal is a record of its own
#[test]
fn a_volume_can_be_dropped_when_the_log_is_full() {
    let Some(mut bench) = Bench::new("crowded-fork") else {
        return;
    };
    bench.mount();
    let made = crowd(&bench.mnt());
    let names: Vec<_> = (fs::read_dir(bench.mnt()).unwrap())
        .map(|entry| entry.unwrap().file_name())
        .collect();
    for name in names.iter().take(made / 2) {
        fs::remove_file(bench.mnt().join(name)).unwrap();
    }
    bench.seal(1);
    let fork = bench.fork(1);
    let removed = (names.iter().skip(made / 2))
        .take_while(|name| fs::remove_file(bench.vol(fork).join(name)).is_ok())
        .count();
    assert!(removed > 0);
    crowd(&bench.vol(fork));
    bench.control("drop", fork).unwrap();
    let fork = bench.fork(1);
    File::create(bench.vol(fork).join("room again")).unwrap();
}

#[test]
fn data_already_there_can_be_written_over_on_a_full_device() {
    let Some(mut bench) = Bench::new("brimful") else {
        return;
    };
    bench.mount();
    let table = bench.mnt().join("table");
    let was: Vec<u8> = (0..40 * PIECE).map(|i| (i % 241) as u8).collect();
    fs::write(&table, &was).unwrap();
    fill(&bench.mnt().join("fill"));
    let more = File::create(bench.mnt().join("more")).unwrap();
    assert!(no_space(
        more.write_all_at(&[1; PIECE], 0)
            .and_then(|()| more.sync_all())
    ));
    let file = File::options().read(true).write(true).open(&table).unwrap();
    let before = checkpoints(&bench);
    for round in 0..400u64 {
        let at = round * 7 % 40 * PIECE as u64;
        file.write_all_at(&[round as u8; PIECE], at).unwrap();
        file.sync_all().expect("no space for a block already owned");
    }
    // 6400 blocks went by, the reserve is some 60
    assert!(checkpoints(&bench) - before < 400);
}

/// their blocks are named by the log until a checkpoint
#[test]
fn space_of_removed_files_is_there_after_a_remount() {
    let Some(mut bench) = Bench::new("removed") else {
        return;
    };
    bench.mount();
    let before = free(&bench);
    for name in ["a", "b", "c"] {
        let path = bench.mnt().join(name);
        fs::write(&path, vec![1; 12 << 20]).unwrap();
        File::open(&path).unwrap().sync_all().unwrap();
        fs::remove_file(&path).unwrap();
    }
    bench.unmount();
    bench.mount();
    assert_eq!(free(&bench), before);
    let whole = bench.mnt().join("whole");
    fs::write(&whole, vec![2; 48 << 20]).unwrap();
    File::open(&whole).unwrap().sync_all().unwrap();
}

fn free(bench: &Bench) -> u64 {
    let text = Command::new("stat")
        .args(["-f", "-c", "%f"])
        .arg(bench.top())
        .output()
        .unwrap()
        .stdout;
    String::from_utf8(text).unwrap().trim().parse().unwrap()
}

/// what `posix_fallocate` is for
#[test]
fn an_allocated_range_can_be_written_on_a_full_device() {
    let Some(mut bench) = Bench::new("allocated") else {
        return;
    };
    bench.mount();
    let blocks = 2000;
    let allocate = |path: &Path, blocks: i64| {
        let file = File::options()
            .create(true)
            .append(true)
            .open(path)
            .unwrap();
        // SAFETY: open descriptor
        unsafe { libc::posix_fallocate(file.as_raw_fd(), 0, blocks * 4096) }
    };
    let before = free(&bench);
    let table = bench.mnt().join("table");
    assert_eq!(allocate(&table, blocks), 0);
    assert_eq!(before - free(&bench), blocks as u64);
    // more than there is: refused whole
    assert_eq!(allocate(&bench.mnt().join("huge"), 1 << 20), libc::ENOSPC);
    assert_eq!(before - free(&bench), blocks as u64);
    fill(&bench.mnt().join("fill"));

    // the promise is on the device, and goes with a fork's parent
    bench.unmount();
    bench.mount();
    assert!(free(&bench) < 100);
    let file = File::options().write(true).open(&table).unwrap();
    for at in 0..blocks as u64 / 16 {
        file.write_all_at(&[at as u8; PIECE], at * PIECE as u64)
            .unwrap();
        file.sync_all()
            .expect("no space for a block allocated before");
    }
    drop(file);
    let written = fs::read(&table).unwrap();
    assert!((written.chunks(PIECE).enumerate()).all(|(at, piece)| piece == [at as u8; PIECE]));
    fs::remove_file(bench.mnt().join("fill")).unwrap();
    fs::remove_file(&table).unwrap();
    let spare = |bench: &Bench| {
        // removed files give their blocks back a moment later
        (0..100).any(|_| {
            thread::sleep(Duration::from_millis(20));
            free(bench) == before
        })
    };
    assert!(spare(&bench), "{} of {before} blocks free", free(&bench));

    // sealed: nobody writes there again
    assert_eq!(allocate(&table, blocks), 0);
    bench.seal(1);
    assert_eq!(free(&bench), before);
    let fork = bench.fork(1);
    assert_eq!(allocate(&bench.vol(fork).join("own"), blocks), 0);
    assert_eq!(before - free(&bench), blocks as u64);
    bench.control("drop", fork).unwrap();
    assert_eq!(free(&bench), before);
}

/// the kernel takes a write before anyone knows if there is room
#[test]
fn a_writer_that_never_syncs_is_told_of_a_full_device() {
    for (name, options) in [("runaway", &[][..]), ("runaway-unshared", &["--unshared"])] {
        let Some(mut bench) = Bench::new(name) else {
            return;
        };
        bench.options = options;
        bench.mount();
        let log = bench.mnt().join("log");
        let mut file = File::options()
            .create(true)
            .append(true)
            .open(&log)
            .unwrap();
        let written = (0..64 << 10)
            .take_while(|_| file.write_all(&[1; PIECE]).is_ok())
            .count();
        assert!(written < 64 << 10, "4 GiB went into 64 MiB");
        let size = || fs::metadata(&log).unwrap().len();
        assert!(size() > 0);
        // told of the device, or that the last ones were lost
        assert!(no_space(file.sync_all()) || file.sync_all().is_ok());
        fill(&bench.mnt().join("fill"));

        // an empty file: the first write is refused, close is not needed
        let new = bench.mnt().join("new");
        let refused = File::create(&new).unwrap().write(b"x");
        assert_eq!(refused.unwrap_err().raw_os_error(), Some(libc::ENOSPC));
        assert_eq!(fs::read(&new).unwrap(), b"");
        fs::remove_file(bench.mnt().join("fill")).unwrap();
        drop(file);
        fs::remove_file(&log).unwrap();
        fs::write(&new, "x").unwrap();
        File::open(&new).unwrap().sync_all().unwrap();
        assert_eq!(fs::read(&new).unwrap(), b"x");
    }
}

/// every request waits for a checkpoint
#[test]
fn a_write_refused_for_space_stalls_nobody() {
    let Some(mut bench) = Bench::new("refused") else {
        return;
    };
    bench.mount();
    fill(&bench.mnt().join("fill"));
    let more = File::create(bench.mnt().join("more")).unwrap();
    let before = checkpoints(&bench);
    for _ in 0..200 {
        let written = more.write_all_at(&[1; PIECE], 0);
        assert!(no_space(written.and_then(|()| more.sync_all())));
    }
    assert!(checkpoints(&bench) - before <= 1);
    fs::remove_file(bench.mnt().join("fill")).unwrap();
    more.write_all_at(&[1; PIECE], 0).unwrap();
    more.sync_all().unwrap();
}
