//! real programs' ways of saving data, over a device that loses power
//! or breaks

mod bench;

use bench::device::{Attached, Broken};
use bench::{Bench, Rng};
use std::alloc::{alloc_zeroed, dealloc, Layout};
use std::fs::{self, File, OpenOptions};
use std::io::{Read, Seek, SeekFrom, Write};
use std::os::fd::AsRawFd;
use std::os::unix::fs::OpenOptionsExt;
use std::path::Path;
use std::sync::atomic::{AtomicBool, AtomicU64, Ordering};
use std::sync::Arc;
use std::thread;
use std::time::{Duration, Instant};

const PAGE: usize = 4096;

/// every page says which file, version and place it is of
fn pages(file: u64, version: u64, len: usize) -> Vec<u8> {
    let mut bytes = Vec::with_capacity(len + PAGE);
    while bytes.len() < len {
        let page = (bytes.len() / PAGE) as u64;
        let tag = [file, version, page]
            .map(|n| (n + 1).to_le_bytes())
            .concat();
        bytes.extend(tag.iter().cycle().take(PAGE));
    }
    bytes.truncate(len);
    bytes
}

fn length(version: u64) -> usize {
    (version * 7919 % 30_000) as usize + 24
}

/// highest number an fsync confirmed
#[derive(Default)]
struct Confirmed {
    records: AtomicU64,
    document: AtomicU64,
}

const RECORD: usize = 60;

/// a database's log, an editor's save, and a careless program
fn work(dir: &Path, id: u64, confirmed: &Confirmed, stop: &AtomicBool) -> std::io::Result<()> {
    let mut log = (OpenOptions::new().create(true).append(true)).open(dir.join("log"))?;
    File::open(dir)?.sync_all()?;
    for n in 1.. {
        if stop.load(Ordering::Relaxed) {
            break;
        }
        log.write_all(&pages(id, n, RECORD))?;
        log.sync_data()?;
        confirmed.records.store(n, Ordering::SeqCst);

        let fresh = dir.join("new");
        let mut file = File::create(&fresh)?;
        file.write_all(&pages(id, n, length(n)))?;
        file.sync_all()?;
        fs::rename(&fresh, dir.join("document"))?;
        File::open(dir)?.sync_all()?;
        confirmed.document.store(n, Ordering::SeqCst);

        let loose = dir.join(format!("loose{}", n % 7));
        fs::write(&loose, pages(n % 7, n, length(n)))?;
        if n % 5 == 0 {
            fs::remove_file(&loose)?;
        }
    }
    Ok(())
}

/// more at a time than a commit hashes, so that flushes leave some out
fn stream(path: &Path, id: u64, stop: &AtomicBool) -> std::io::Result<()> {
    let mut file = (OpenOptions::new().create(true).write(true).truncate(false)).open(path)?;
    for n in 0.. {
        if stop.load(Ordering::Relaxed) {
            break;
        }
        file.seek(SeekFrom::Start(0))?;
        file.write_all(&pages(id, n, 1 << 20))?;
        // to the server, and no fsync
        // SAFETY: plain call on an open descriptor
        unsafe { libc::sync_file_range(file.as_raw_fd(), 0, 0, 7) };
    }
    Ok(())
}

fn number(page: &[u8], at: usize) -> u64 {
    u64::from_le_bytes(page[at..at + 8].try_into().unwrap()) - 1
}

fn check(dir: &Path, id: u64, records: u64, document: u64) {
    let log = fs::read(dir.join("log")).unwrap_or_default();
    for n in 1..=records {
        let at = (n as usize - 1) * RECORD;
        let kept = log.get(at..at + RECORD);
        assert!(
            kept == Some(&pages(id, n, RECORD)[..]),
            "record {n} of {records}"
        );
    }
    if document > 0 {
        let kept = fs::read(dir.join("document")).unwrap();
        let version = number(&kept, 8);
        assert!(
            version >= document,
            "{version}, but {document} was confirmed"
        );
        assert!(
            kept == pages(id, version, length(version)),
            "a document half saved"
        );
    }
    for n in 0..7 {
        let Ok(kept) = fs::read(dir.join(format!("loose{n}"))) else {
            continue;
        };
        for (k, page) in kept.chunks(PAGE).enumerate() {
            if page.iter().all(|byte| *byte == 0) || page.len() < 24 {
                continue;
            }
            // not written yet is fine. someone else's bytes are not
            assert_eq!((number(page, 0), number(page, 16)), (n, k as u64));
            assert!(pages(n, number(page, 8), (k + 1) * PAGE)[k * PAGE..][..page.len()] == *page);
        }
    }
}

const WORKERS: u64 = 4;

#[test]
fn what_an_fsync_confirmed_survives_a_power_cut_at_any_time() {
    let Some(mut bench) = Bench::sized("power", "32M") else {
        return;
    };
    let Some(mut after) = Bench::sized("after", "32M") else {
        return;
    };
    let attached = Attached::new(fs::read(&bench.image).unwrap(), &bench.root.join("dev"));
    bench.image = attached.image();
    bench.mount();
    let stop = Arc::new(AtomicBool::new(false));
    let workers: Vec<_> = (0..WORKERS)
        .map(|id| {
            let dir = bench.mnt().join(id.to_string());
            fs::create_dir(&dir).unwrap();
            File::open(bench.mnt()).unwrap().sync_all().unwrap();
            let confirmed = Arc::new(Confirmed::default());
            let (stop, seen) = (stop.clone(), confirmed.clone());
            let worker = thread::spawn(move || work(&dir, id, &seen, &stop));
            (worker, confirmed)
        })
        .collect();
    let streams: Vec<_> = (0..2)
        .map(|id| {
            let (path, stop) = (bench.mnt().join(format!("stream{id}")), stop.clone());
            thread::spawn(move || stream(&path, id, &stop))
        })
        .collect();
    let mut rng = Rng(41);
    let mut most = 0;
    for cut in 0..60 {
        thread::sleep(Duration::from_millis(rng.below(50)));
        let confirmed: Vec<(u64, u64)> = (workers.iter())
            .map(|(_, seen)| {
                let count = |n: &AtomicU64| n.load(Ordering::SeqCst);
                (count(&seen.records), count(&seen.document))
            })
            .collect();
        fs::write(&after.image, attached.device.cut(&mut rng)).unwrap();
        after.mount();
        for (id, (records, document)) in confirmed.iter().enumerate() {
            check(
                &after.mnt().join(id.to_string()),
                id as u64,
                *records,
                *document,
            );
            most = most.max(*records);
        }
        // and it goes on from there
        fs::write(after.mnt().join("more"), cut.to_string()).unwrap();
        after.unmount();
    }
    stop.store(true, Ordering::Relaxed);
    for (worker, _) in workers {
        worker.join().unwrap().unwrap();
    }
    for stream in streams {
        stream.join().unwrap().unwrap();
    }
    assert!(most > 20, "the workers hardly ran: {most} records");
    bench.unmount();
    drop(attached);
}

/// past the kernel's cache
fn read_direct(path: &Path) -> Vec<u8> {
    let layout = Layout::from_size_align(1 << 20, PAGE).unwrap();
    let mut file = (OpenOptions::new().read(true))
        .custom_flags(libc::O_DIRECT)
        .open(path)
        .unwrap();
    // SAFETY: size is not 0. zeroed bytes, freed below, used in between
    unsafe {
        let start = alloc_zeroed(layout);
        let len = file.read(std::slice::from_raw_parts_mut(start, layout.size()));
        let got = std::slice::from_raw_parts(start, *len.as_ref().unwrap_or(&0)).to_vec();
        dealloc(start, layout);
        len.unwrap();
        got
    }
}

/// an fsync that did not reach the device never says it did, every file
/// can still be read, and the image keeps what earlier ones confirmed
#[test]
fn a_device_that_breaks_confirms_nothing_more() {
    for (kind, broken) in [
        (
            "writes",
            Broken {
                writes: true,
                ..Default::default()
            },
        ),
        (
            "flushes",
            Broken {
                flushes: true,
                ..Default::default()
            },
        ),
    ] {
        let Some(mut bench) = Bench::new(kind) else {
            return;
        };
        let attached = Attached::new(fs::read(&bench.image).unwrap(), &bench.root.join("dev"));
        bench.image = attached.image();
        bench.mount();
        let file = |n: u64| bench.mnt().join(format!("f{n}"));
        let save = |n: u64| -> std::io::Result<()> {
            let mut file = File::create(file(n))?;
            file.write_all(&pages(n, n, length(n)))?;
            file.sync_all()
        };
        for n in 0..20 {
            save(n).unwrap();
        }
        attached.device.breaks(broken);
        for n in 20..25 {
            assert!(save(n).is_err(), "{kind} fail, and an fsync succeeds");
        }
        let readable = || {
            for n in 0..20 {
                assert_eq!(read_direct(&file(n)), pages(n, n, length(n)));
            }
            assert!(fs::read_dir(bench.mnt()).unwrap().count() >= 20);
        };
        readable();
        // the device works again. what it missed is unknown: no more changes
        attached.device.breaks(Broken::default());
        assert!(save(25).is_err());
        readable();
        // the interval's thread says so
        let start = Instant::now();
        let said = || fs::read_to_string(bench.root.join("said")).unwrap();
        while !said().contains("Input/output error") {
            assert!(start.elapsed() < Duration::from_secs(10), "{}", said());
            thread::sleep(Duration::from_millis(10));
        }
        let start = Instant::now();
        bench.kill();
        assert!(start.elapsed() < Duration::from_secs(5));
        bench.mount();
        for n in 0..20 {
            let kept = fs::read(bench.mnt().join(format!("f{n}"))).unwrap();
            assert_eq!(kept, pages(n, n, length(n)));
        }
        fs::write(bench.mnt().join("works"), "again").unwrap();
        bench.unmount();
    }
}
