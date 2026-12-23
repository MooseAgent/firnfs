//! a full device and a full log: what still works, and the way out

mod bench;

use bench::Bench;
use std::fs::{self, File};
use std::io;
use std::os::unix::fs::FileExt;
use std::path::Path;
use std::process::Command;

const PIECE: usize = 64 << 10;

/// until the device takes no more
fn fill(path: &Path) {
    let file = File::create(path).unwrap();
    let mut at = 0;
    while file.write_all_at(&[0xaa; PIECE], at).is_ok() && file.sync_all().is_ok() {
        at += PIECE as u64;
    }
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
