//! store on a real file, no FUSE.
//! cargo run --release --example bench -- <scratch image path>

use firn_core::disk::FileDisk;
use firn_core::model::{Edit, Ino, Link, Meta, Op, Vol, ROOT, SCRATCH};
use firn_core::store::Store;
use firn_core::store::StoreError;
use std::path::Path;
use std::time::{Duration, Instant};

const IMAGE: u64 = 2 << 30;
const VOL: Vol = 1;
const META: Meta = Meta {
    mode: 0o100644,
    rdev: 0,
    uid: 0,
    gid: 0,
    mtime: 0,
    ctime: 0,
};

fn create(store: &mut Store<FileDisk>, dir: Ino, name: &str, ino: Ino, is_dir: bool) {
    let at = Link {
        dir,
        name: name.as_bytes().to_vec(),
    };
    let create = Edit::Create {
        at,
        ino,
        dir: is_dir,
        meta: META,
    };
    edit(store, create).unwrap();
}

fn edit(
    store: &mut Store<FileDisk>,
    edit: Edit<Vec<u8>, firn_core::disk::Extent>,
) -> Result<(), StoreError> {
    store.mutate(&Op::Edit { vol: VOL, edit })
}

fn timed<T>(work: impl FnOnce() -> T) -> (T, Duration) {
    let start = Instant::now();
    (work(), start.elapsed())
}

fn report(what: &str, count: u64, unit: &str, took: Duration) {
    println!(
        "{what:<34} {:>12.0} {unit}/s",
        count as f64 / took.as_secs_f64()
    );
}

fn main() {
    let path = std::env::args()
        .nth(1)
        .expect("usage: bench <scratch image path>");
    let path = Path::new(&path);
    let mut store = Store::format(FileDisk::create(path, IMAGE, false).unwrap()).unwrap();
    let fork = Op::Fork {
        from: SCRATCH,
        to: VOL,
    };
    store.mutate(&fork).unwrap();
    let mut ino = ROOT;
    let mut fresh = || {
        ino += 1;
        ino
    };

    let file = fresh();
    create(&mut store, ROOT, "seq", file, false);
    let block = vec![0xa5u8; 128 << 10];
    let blocks = 2048u64;
    let ((), took) = timed(|| {
        for n in 0..blocks {
            let (off, mut done) = (n * block.len() as u64, 0);
            while done < block.len() {
                done += store
                    .write_run(VOL, file, off + done as u64, &block[done..], 0)
                    .unwrap();
            }
            if n % 64 == 63 {
                store.commit().unwrap();
            }
        }
        store.commit().unwrap();
    });
    report(
        "append 128 KiB, commit per 8 MiB",
        blocks * block.len() as u64 >> 20,
        "MiB",
        took,
    );

    let size = blocks * block.len() as u64;
    let read = |store: &Store<FileDisk>, ino: Ino, step: usize| {
        timed(|| {
            for off in (0..size).step_by(step) {
                assert_eq!(store.read(VOL, ino, off, step).unwrap().len(), step);
            }
        })
        .1
    };
    report(
        "read it back, 1 MiB at a time",
        size >> 20,
        "MiB",
        read(&store, file, 1 << 20),
    );
    report(
        "read it back, 4 KiB at a time",
        size >> 20,
        "MiB",
        read(&store, file, 4096),
    );
    let hole = fresh();
    create(&mut store, ROOT, "hole", hole, false);
    let grow = Edit::Truncate {
        ino: hole,
        len: size,
        time: 0,
    };
    edit(&mut store, grow).unwrap();
    report(
        "read a hole, 1 MiB at a time",
        size >> 20,
        "MiB",
        read(&store, hole, 1 << 20),
    );

    let dir = fresh();
    create(&mut store, ROOT, "small", dir, true);
    let files = 100_000u64;
    let first = dir + 1;
    let ((), took) = timed(|| {
        for n in 0..files {
            create(&mut store, dir, &format!("f{n}"), fresh(), false);
        }
        store.commit().unwrap();
    });
    report("create empty file, one commit", files, "files", took);

    let ((), took) = timed(|| {
        for n in 0..files {
            store
                .write_run(VOL, first + n, 0, &block[..4096], 0)
                .unwrap();
        }
        store.commit().unwrap();
    });
    report("write 4 KiB file, one commit", files, "files", took);

    let ((), took) = timed(|| {
        for n in 0..files / 2 {
            let at = Link {
                dir,
                name: format!("f{n}").into_bytes(),
            };
            edit(&mut store, Edit::Unlink { at, time: 0 }).unwrap();
            edit(&mut store, Edit::Reap { ino: first + n }).unwrap();
        }
        store.commit().unwrap();
    });
    report("unlink and reap, one commit", files / 2, "files", took);

    let commits = 200u64;
    let ((), took) = timed(|| {
        for n in 0..commits {
            let meta = Meta { mtime: n, ..META };
            edit(&mut store, Edit::SetMeta { ino: file, meta }).unwrap();
            store.commit().unwrap();
        }
    });
    report("one small op, then commit", commits, "commits", took);

    let log = store.committed();
    let (done, took) = timed(|| store.checkpoint());
    done.unwrap();
    println!(
        "{:<34} {:>12.2} s  ({} -> {} MiB of log)",
        "checkpoint",
        took.as_secs_f64(),
        log >> 20,
        store.committed() >> 20
    );

    drop(store);
    let (store, took) = timed(|| Store::recover(FileDisk::open(path).unwrap()));
    println!(
        "{:<34} {:>12.2} s  ({} nodes)",
        "recover",
        took.as_secs_f64(),
        store.unwrap().vols().volume(VOL).unwrap().fs.nodes().len()
    );

    std::fs::remove_file(path).unwrap();
}
