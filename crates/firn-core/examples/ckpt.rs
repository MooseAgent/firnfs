use firn_core::disk::FileDisk;
use firn_core::model::{Edit, Link, Meta, Op, ROOT, SCRATCH};
use firn_core::store::Store;
use std::time::Instant;

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let (path, files): (&str, u64) = (&args[1], args[2].parse().unwrap());
    let _ = std::fs::remove_file(path);
    let disk = FileDisk::create(std::path::Path::new(path), 4 << 30, true).unwrap();
    let mut store = Store::format(disk).unwrap();
    store
        .mutate(&Op::Fork {
            from: SCRATCH,
            to: 1,
        })
        .unwrap();
    let meta = |mode| Meta {
        mode,
        rdev: 0,
        uid: 0,
        gid: 0,
        mtime: 1,
        ctime: 1,
    };
    let mut ino = ROOT + 1;
    let mut dir = ROOT;
    for k in 0..files {
        if k % 1000 == 0 {
            let at = Link {
                dir: ROOT,
                name: format!("d{k}").into_bytes(),
            };
            store
                .mutate(&Op::Edit {
                    vol: 1,
                    edit: Edit::Create {
                        at,
                        ino,
                        dir: true,
                        meta: meta(0o40755),
                    },
                })
                .unwrap();
            dir = ino;
            ino += 1;
        }
        let at = Link {
            dir,
            name: format!("file-number-{k}").into_bytes(),
        };
        store
            .mutate(&Op::Edit {
                vol: 1,
                edit: Edit::Create {
                    at,
                    ino,
                    dir: false,
                    meta: meta(0o100644),
                },
            })
            .unwrap();
        ino += 1;
    }
    store.commit().unwrap();
    for round in 0..3 {
        let start = Instant::now();
        store.checkpoint().unwrap();
        println!("checkpoint {round}: {:?}", start.elapsed());
    }
    std::fs::remove_file(path).unwrap();
}
