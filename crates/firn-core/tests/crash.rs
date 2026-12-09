//! Runs the store against a device that fails at a chosen call and then
//! crashes the way the model allows: the head is any head written since the
//! last sync, and every unsynced body byte is garbage.
//!
//! The proofs already cover this. The test covers what they do not: the
//! erased build, and that the model's crash states are the ones exercised.

use firn_core::disk::{Crashed, Disk, IoError};
use firn_core::model::{Ino, Link, Meta, Op, ROOT};
use firn_core::store::{Store, StoreError};
use firn_core::tree::{Body, Fs};
use std::cell::RefCell;
use std::rc::Rc;
use vstd::prelude::*;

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

/// A shared handle, so the test can still reach the device after the store
/// takes ownership of it.
#[derive(Clone)]
struct SimDisk(Rc<RefCell<Sim>>);

struct Sim {
    head: Vec<u8>,
    heads: Vec<Vec<u8>>,
    body: Vec<u8>,
    stable: Vec<u8>,
    dirty: Vec<bool>,
    /// Device calls left before every call fails.
    budget: usize,
}

impl Sim {
    fn spend(&mut self) -> Result<(), IoError> {
        self.budget = self.budget.checked_sub(1).ok_or(IoError)?;
        Ok(())
    }
}

impl SimDisk {
    fn new(size: usize) -> SimDisk {
        SimDisk::quiet(Vec::new(), vec![0; size])
    }

    fn quiet(head: Vec<u8>, body: Vec<u8>) -> SimDisk {
        SimDisk(Rc::new(RefCell::new(Sim {
            heads: vec![head.clone()],
            head,
            stable: body.clone(),
            dirty: vec![false; body.len()],
            body,
            budget: usize::MAX,
        })))
    }

    fn set_budget(&self, budget: usize) {
        self.0.borrow_mut().budget = budget;
    }

    fn crash(&self, rng: &mut Rng) -> SimDisk {
        let sim = self.0.borrow();
        let head = sim.heads[rng.below(sim.heads.len() as u64) as usize].clone();
        let torn = |(i, &stable): (usize, &u8)| {
            if sim.dirty[i] {
                rng.next() as u8
            } else {
                stable
            }
        };
        SimDisk::quiet(head, sim.stable.iter().enumerate().map(torn).collect())
    }
}

verus! {

impl Disk for SimDisk {
    uninterp spec fn model(&self) -> firn_core::disk::DiskView;

    #[verifier::external_body]
    fn capacity(&self) -> u64 {
        self.0.borrow().body.len() as u64
    }

    #[verifier::external_body]
    fn read_head(&self) -> Result<Vec<u8>, IoError> {
        Ok(self.0.borrow().head.clone())
    }

    #[verifier::external_body]
    fn read(&self, off: u64, len: usize) -> Result<Vec<u8>, IoError> {
        Ok(self.0.borrow().body[off as usize..off as usize + len].to_vec())
    }

    #[verifier::external_body]
    fn write(&mut self, off: u64, data: &[u8], Ghost(allowed): Ghost<spec_fn(Crashed) -> bool>) -> Result<
        (),
        IoError,
    > {
        let mut sim = self.0.borrow_mut();
        let range = off as usize..off as usize + data.len();
        sim.dirty[range.clone()].fill(true);
        sim.spend()?;
        sim.body[range].copy_from_slice(data);
        Ok(())
    }

    #[verifier::external_body]
    fn write_head(&mut self, head: &[u8], Ghost(allowed): Ghost<spec_fn(Crashed) -> bool>) -> Result<
        (),
        IoError,
    > {
        let mut sim = self.0.borrow_mut();
        sim.heads.push(head.to_vec());
        sim.spend()?;
        sim.head = head.to_vec();
        Ok(())
    }

    #[verifier::external_body]
    fn sync(&mut self) -> Result<(), IoError> {
        let mut sim = self.0.borrow_mut();
        sim.spend()?;
        sim.heads = vec![sim.head.clone()];
        sim.stable = sim.body.clone();
        sim.dirty.fill(false);
        Ok(())
    }
}

} // verus!
type Dump = Vec<(
    Ino,
    Meta,
    Option<(Ino, Vec<u8>)>,
    Result<Vec<u8>, Vec<(Vec<u8>, Ino)>>,
)>;

fn dump(fs: &Fs) -> Dump {
    let node = |(ino, node): (&Ino, &firn_core::tree::Node)| {
        let link = node.link.as_ref().map(|link| (link.dir, link.name.clone()));
        let body = match &node.body {
            Body::File(data) => Ok(data.clone()),
            Body::Dir(names) => {
                let mut listed: Vec<_> = names
                    .iter()
                    .map(|(name, ino)| (name.to_vec(), ino))
                    .collect();
                listed.sort();
                Err(listed)
            }
        };
        (*ino, node.meta, link, body)
    };
    fs.nodes().iter().map(node).collect()
}

fn random_op(rng: &mut Rng, fs: &Fs, next_ino: &mut Ino) -> Op<Vec<u8>> {
    let inos: Vec<Ino> = fs.nodes().keys().copied().collect();
    let mut ino = || inos[rng.below(inos.len() as u64) as usize];
    let (a, b) = (ino(), ino());
    let mut name = || vec![b'a' + rng.below(4) as u8];
    let (from, to) = (
        Link {
            dir: a,
            name: name(),
        },
        Link {
            dir: b,
            name: name(),
        },
    );
    let meta = Meta {
        mode: rng.next() as u32,
        uid: 1,
        gid: 2,
        mtime: rng.next(),
    };
    match rng.below(10) {
        0..=2 => {
            *next_ino += 1;
            Op::Create {
                at: from,
                ino: *next_ino,
                dir: rng.below(3) == 0,
                meta,
            }
        }
        3 => Op::Unlink { at: from },
        4 => Op::Rename { from, to },
        5..=6 => {
            let data = (0..rng.below(300)).map(|_| rng.next() as u8).collect();
            Op::Write {
                ino: a,
                off: rng.below(500),
                data,
                mtime: meta.mtime,
            }
        }
        7 => Op::Truncate {
            ino: a,
            len: rng.below(500),
            mtime: meta.mtime,
        },
        8 => Op::SetMeta { ino: a, meta },
        _ => Op::Reap { ino: a },
    }
}

/// Runs a seeded workload on a device that fails after `budget` calls, then
/// crashes it. Returns whether the device failed, the crashed device, and
/// the trees recovery may legally produce.
fn run(seed: u64, budget: usize) -> (bool, SimDisk, Vec<Dump>) {
    let mut rng = Rng(seed);
    let disk = SimDisk::new(1 << 16);
    let mut store = Store::format(disk.clone()).unwrap();
    let mut durable = dump(store.fs());
    let mut legal = vec![durable.clone()];
    let mut next_ino = ROOT;
    disk.set_budget(budget);
    for _ in 0..200 {
        let op = random_op(&mut rng, store.fs(), &mut next_ino);
        match store.mutate(&op) {
            Ok(()) | Err(StoreError::Fs(_)) | Err(StoreError::NoSpace) => {}
            Err(e) => panic!("mutate: {e:?}"),
        }
        if rng.below(8) == 0 {
            let target = dump(store.fs());
            legal = vec![durable.clone(), target.clone()];
            let done = if rng.below(4) == 0 {
                store.checkpoint()
            } else {
                store.commit()
            };
            match done {
                Ok(()) => durable = target,
                Err(StoreError::NoSpace) => {}
                Err(StoreError::Io) => return (true, disk.crash(&mut rng), legal),
                Err(e) => panic!("commit: {e:?}"),
            }
            legal = vec![durable.clone()];
        }
    }
    (false, disk.crash(&mut rng), legal)
}

#[test]
fn recovery_after_a_crash_at_any_device_call_is_a_committed_tree() {
    for seed in 1..=40 {
        for budget in 0.. {
            let (failed, crashed, legal) = run(seed, budget);
            let recovered = Store::recover(crashed).expect("recover");
            assert!(
                legal.contains(&dump(recovered.fs())),
                "seed {seed}, budget {budget}"
            );
            if !failed {
                break;
            }
        }
    }
}

#[test]
fn checkpoint_keeps_the_tree_and_shortens_the_log() {
    let mut rng = Rng(7);
    let disk = SimDisk::new(1 << 20);
    let mut store = Store::format(disk.clone()).unwrap();
    let mut next_ino = ROOT;
    for _ in 0..2000 {
        let op = random_op(&mut rng, store.fs(), &mut next_ino);
        let _ = store.mutate(&op);
    }
    store.commit().unwrap();
    let (before, log) = (dump(store.fs()), store.committed());
    store.checkpoint().unwrap();
    assert_eq!(dump(store.fs()), before);
    assert!(store.committed() < log);
    let recovered = Store::recover(disk.crash(&mut rng)).unwrap();
    assert_eq!(dump(recovered.fs()), before);
}
