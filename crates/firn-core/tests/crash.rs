//! store on a device that fails at a chosen call,
//! then crashes as the model allows.
//! recovery must give a state the run could legally leave
//! proofs cover this. test covers the erased build

use firn_core::disk::{Crashed, Disk, IoError, Pending};
use firn_core::model::{Edit, Ino, Link, Meta, Op, Vol, BLOCK, ROOT, SCRATCH};
use firn_core::store::{Store, StoreError};
use firn_core::tree::Body;
use firn_core::wire::get_head;
use std::cell::RefCell;
use std::rc::Rc;
use vstd::prelude::*;

const SECTOR: usize = 512;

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

/// shared: test reaches the device after the store owns it
#[derive(Clone)]
struct SimDisk(Rc<RefCell<Sim>>);

#[derive(Clone)]
struct Sim {
    head: [Vec<u8>; 2],
    stable_head: [Vec<u8>; 2],
    body: Vec<u8>,
    stable: Vec<u8>,
    dirty: Vec<bool>,
    /// written during flush in progress
    late: Option<Vec<bool>>,
    /// calls left before every call fails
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
        SimDisk::quiet([Vec::new(), Vec::new()], vec![0; size])
    }

    fn quiet(head: [Vec<u8>; 2], body: Vec<u8>) -> SimDisk {
        SimDisk(Rc::new(RefCell::new(Sim {
            stable_head: head.clone(),
            head,
            stable: body.clone(),
            dirty: vec![false; body.len()],
            late: None,
            body,
            budget: usize::MAX,
        })))
    }

    /// flips one stored bit
    fn rot(&self, pick: impl FnOnce(&mut Sim) -> &mut u8) {
        *pick(&mut self.0.borrow_mut()) ^= 1;
    }

    fn set_budget(&self, budget: usize) {
        self.0.borrow_mut().budget = budget;
    }

    fn crash(&self, rng: &mut Rng) -> SimDisk {
        let sim = self.0.borrow();
        let mut slot = |k: usize| {
            let (old, new) = (&sim.stable_head[k], &sim.head[k]);
            match rng.below(3) {
                0 => old.clone(),
                1 => new.clone(),
                _ if old.len() != new.len() => old.clone(),
                _ => (0..new.len())
                    .map(|i| if rng.below(2) == 0 { old[i] } else { new[i] })
                    .collect(),
            }
        };
        let head = [slot(0), slot(1)];
        // per sector, all or nothing: crash may keep log, lose data
        let made_it: Vec<bool> = (0..=sim.body.len() / SECTOR)
            .map(|_| rng.below(2) == 0)
            .collect();
        let torn = |(i, &stable): (usize, &u8)| match sim.dirty[i] {
            false => stable,
            true if made_it[i / SECTOR] => sim.body[i],
            true => rng.next() as u8,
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
    fn read_head(&self, slot: u64) -> Result<Vec<u8>, IoError> {
        Ok(self.0.borrow().head[slot as usize].clone())
    }

    #[verifier::external_body]
    fn read(&self, off: u64, len: usize, out: &mut [u8], at: usize) -> Result<(), IoError> {
        out[at..at + len].copy_from_slice(&self.0.borrow().body[off as usize..off as usize + len]);
        Ok(())
    }

    #[verifier::external_body]
    fn write(&mut self, off: u64, data: &[u8], Ghost(allowed): Ghost<spec_fn(Crashed) -> bool>) -> Result<
        (),
        IoError,
    > {
        let mut sim = self.0.borrow_mut();
        let range = off as usize..off as usize + data.len();
        sim.dirty[range.clone()].fill(true);
        if let Some(late) = &mut sim.late {
            late[range.clone()].fill(true);
        }
        sim.spend()?;
        sim.body[range].copy_from_slice(data);
        Ok(())
    }

    #[verifier::external_body]
    fn write_padded(
        &mut self,
        off: u64,
        data: &[u8],
        pad: usize,
        Ghost(allowed): Ghost<spec_fn(Crashed) -> bool>,
    ) -> Result<(), IoError> {
        let mut both = data.to_vec();
        both.resize(data.len() + pad, 0);
        self.write(off, &both, Ghost(allowed))
    }

    #[verifier::external_body]
    fn write_head(&mut self, slot: u64, head: &[u8], Ghost(allowed): Ghost<spec_fn(Crashed) -> bool>) -> Result<
        (),
        IoError,
    > {
        let mut sim = self.0.borrow_mut();
        assert!(sim.late.is_none() && sim.head[slot as usize] == sim.stable_head[slot as usize]);
        // failed write may still land
        sim.head[slot as usize] = head.to_vec();
        sim.spend()
    }

    #[verifier::external_body]
    fn sync(&mut self) -> Result<(), IoError> {
        let mut sim = self.0.borrow_mut();
        sim.spend()?;
        sim.stable_head = sim.head.clone();
        sim.stable = sim.body.clone();
        sim.dirty.fill(false);
        sim.late = None;
        Ok(())
    }

    #[verifier::external_body]
    fn flush_begin(&mut self) -> Pending {
        let mut sim = self.0.borrow_mut();
        sim.late = Some(vec![false; sim.body.len()]);
        let shared = self.0.clone();
        Pending::new(move || shared.borrow_mut().spend())
    }

    #[verifier::external_body]
    fn flush_end(&mut self) {
        let sim = &mut *self.0.borrow_mut();
        let late = sim.late.take().expect("a flush was begun");
        for at in (0..late.len()).filter(|at| !late[*at]) {
            sim.stable[at] = sim.body[at];
            sim.dirty[at] = false;
        }
        sim.stable_head = sim.head.clone();
    }
}

} // verus!
type Nodes = Vec<(
    Ino,
    Meta,
    Vol,
    Vec<(Ino, Vec<u8>)>,
    Vec<(Vec<u8>, Vec<u8>)>,
    Result<Vec<u8>, Vec<(Vec<u8>, Ino)>>,
)>;

/// name, sealed, parent, nodes
type Dump = Vec<(Vol, bool, Vol, Nodes)>;

fn dump(store: &Store<SimDisk>) -> Dump {
    let volume = |(vol, volume): (Vol, &firn_core::tree::Volume)| {
        let node = |(ino, node): (Ino, &firn_core::tree::Node)| {
            let mut links: Vec<_> = (node.links.iter())
                .map(|link| (link.dir, link.name.clone()))
                .collect();
            links.sort();
            let body = match &node.body {
                Body::File(_) => Ok(store.read(vol, ino, 0, usize::MAX).expect("read")),
                Body::Dir(names) => {
                    let mut listed: Vec<_> = names
                        .from(0)
                        .map(|(_, name, ino)| (name, ino))
                        .map(|(name, ino)| (name.to_vec(), ino))
                        .collect();
                    listed.sort();
                    Err(listed)
                }
            };
            let mut xattrs: Vec<_> = (node.xattrs.iter())
                .map(|(name, value)| (name.to_vec(), value.to_vec()))
                .collect();
            xattrs.sort();
            (ino, node.meta, node.owner, links, xattrs, body)
        };
        let nodes = volume.fs.nodes().iter().map(node).collect();
        (vol, volume.sealed, volume.parent, nodes)
    };
    store.vols().iter().map(volume).collect()
}

struct Fresh {
    ino: Ino,
    vol: Vol,
}

impl Fresh {
    fn new() -> Fresh {
        Fresh {
            ino: ROOT,
            vol: SCRATCH,
        }
    }
}

/// model errors and full device are expected. rest passed up
fn step(rng: &mut Rng, store: &mut Store<SimDisk>, fresh: &mut Fresh) -> Result<(), StoreError> {
    let vols: Vec<(Vol, bool)> = (store.vols().iter())
        .map(|(vol, volume)| (vol, volume.sealed))
        .collect();
    let open: Vec<Vol> = (vols.iter().filter(|v| !v.1).map(|v| v.0)).collect();
    // mostly an open volume
    let vol = if open.is_empty() || rng.below(8) == 0 {
        vols[rng.below(vols.len() as u64) as usize].0
    } else {
        open[rng.below(open.len() as u64) as usize]
    };
    let done = match rng.below(40) {
        0..=3 => {
            fresh.vol += 1;
            store.mutate(&Op::Fork {
                from: vol,
                to: fresh.vol,
            })
        }
        4..=5 => store.mutate(&Op::Seal { vol }),
        6 => store.mutate(&Op::Drop { vol }),
        _ if open.is_empty() => {
            fresh.vol += 1;
            store.mutate(&Op::Fork {
                from: SCRATCH,
                to: fresh.vol,
            })
        }
        _ => edit(rng, store, vol, fresh),
    };
    match done {
        Ok(()) | Err(StoreError::Fs(_)) | Err(StoreError::NoSpace) => Ok(()),
        Err(e) => Err(e),
    }
}

fn edit(
    rng: &mut Rng,
    store: &mut Store<SimDisk>,
    vol: Vol,
    fresh: &mut Fresh,
) -> Result<(), StoreError> {
    let Some(volume) = store.vols().volume(vol) else {
        return Ok(());
    };
    let inos: Vec<Ino> = volume.fs.nodes().iter().map(|(ino, _)| ino).collect();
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
    let key = name();
    // set-id modes and changing owners: privilege rules in play
    let mode = match rng.below(2) {
        0 => 0o100000 | rng.next() as u32 & 0o7777,
        _ => rng.next() as u32,
    };
    let meta = Meta {
        mode,
        rdev: rng.next() as u32,
        uid: rng.below(2) as u32,
        gid: rng.below(2) as u32,
        mtime: rng.next(),
        ctime: rng.next(),
        atime: rng.next(),
    };
    let time = rng.next();
    // block edges about half the time
    let ragged = |rng: &mut Rng| {
        rng.below(4) * BLOCK
            + if rng.below(2) == 0 {
                0
            } else {
                rng.below(BLOCK)
            }
    };
    let (size, off, dir) = (ragged(rng), ragged(rng), rng.below(3) == 0);
    let edit = match rng.below(15) {
        10 => Edit::Link {
            ino: a,
            at: to,
            time,
        },
        14 => return store.reserve(vol, a, off, size, meta.mtime, rng.below(2) == 0),
        13 => return store.punch(vol, a, off, size, meta.mtime, rng.below(2) == 0),
        11..=12 => Edit::SetXattr {
            ino: a,
            name: key,
            value: (rng.below(3) > 0).then(|| vec![rng.next() as u8; rng.below(3) as usize]),
            time,
        },
        0..=2 => {
            fresh.ino += 1;
            Edit::Create {
                at: from,
                ino: fresh.ino,
                dir,
                meta,
            }
        }
        3 => Edit::Unlink { at: from, time },
        4 => Edit::Rename { from, to, time },
        5..=6 => {
            let data: Vec<u8> = (0..size.max(1)).map(|_| rng.next() as u8).collect();
            return store.pwrite(vol, a, off, &data, meta.mtime, rng.below(2) == 0);
        }
        7 => return store.truncate(vol, a, size, meta.mtime, rng.below(2) == 0),
        8 => Edit::SetMeta { ino: a, meta },
        _ => Edit::Reap { ino: a },
    };
    store.mutate(&Op::Edit { vol, edit })
}

/// failed commit may have written its head
fn io(e: StoreError) {
    assert!(matches!(e, StoreError::Io), "{e:?}");
}

/// commit in steps as the shell does, ops during each flush.
/// `trail`: states a crash may recover
fn pipeline(
    rng: &mut Rng,
    store: &mut Store<SimDisk>,
    fresh: &mut Fresh,
    trail: &mut Vec<Dump>,
) -> Result<(), ()> {
    let first = trail.len() - 1;
    for round in 0..2 {
        if round > 0 {
            trail.push(dump(store));
        }
        let Some(ticket) = store.seal().map_err(io)? else {
            break;
        };
        let partial = ticket.partial();
        (0..rng.below(4))
            .try_for_each(|_| step(rng, store, fresh))
            .map_err(io)?;
        store.settle(ticket.wait()).map_err(io)?;
        if !partial {
            break;
        }
    }
    trail.drain(..first);
    Ok(())
}

/// the log's second copy complete, and no batch left to roll back
fn commit_and_rest(store: &mut Store<SimDisk>) -> Result<(), StoreError> {
    store.commit()?;
    while store.twin()? {}
    match store.rest()? {
        Some(ticket) => store.settle(ticket.wait()),
        None => Ok(()),
    }
}

/// a checkpoint built beside the store, changes and commits meanwhile
fn compact_beside(
    rng: &mut Rng,
    store: &mut Store<SimDisk>,
    fresh: &mut Fresh,
    trail: &mut Vec<Dump>,
) -> Result<bool, ()> {
    let plan = store.plan().ok_or(())?;
    let draft = match plan.build() {
        Ok(draft) => draft,
        Err(StoreError::LogFull) => return Ok(false),
        Err(e) => panic!("build: {e:?}"),
    };
    loop {
        for _ in 0..rng.below(4) {
            step(rng, store, fresh).map_err(io)?;
        }
        if rng.below(2) == 0 {
            trail.push(dump(store));
            store.commit().map_err(io)?;
            let now = dump(store);
            trail.clear();
            trail.push(now);
        }
        if !store.park(&draft).map_err(io)? {
            break;
        }
    }
    trail.push(dump(store));
    match store.adopt(draft) {
        Ok(_) => Ok(true),
        Err(StoreError::LogFull) => Ok(false),
        Err(e) => Err(io(e)),
    }
}

/// returns: device failed, crashed device, legal recoveries
fn run(seed: u64, budget: usize) -> (bool, SimDisk, Vec<Dump>) {
    let mut rng = Rng(seed);
    let disk = SimDisk::new(1 << 20);
    let mut store = Store::format(disk.clone()).unwrap();
    // vary hash budget: some batches wait for a flush
    match seed % 3 {
        0 => store.set_hash_budget(0),
        1 => store.set_hash_budget(2 * BLOCK),
        _ => {}
    }
    let mut trail = vec![dump(&store)];
    let mut fresh = Fresh::new();
    disk.set_budget(budget);
    for _ in 0..300 {
        match step(&mut rng, &mut store, &mut fresh) {
            Ok(()) => {}
            Err(StoreError::Io) => {
                // every file still reads
                dump(&store);
                return (true, disk.crash(&mut rng), trail);
            }
            Err(e) => panic!("step: {e:?}"),
        }
        if rng.below(8) == 0 {
            let target = dump(&store);
            trail.push(target.clone());
            let kind = rng.below(7);
            let outcome = match kind {
                6 => {
                    let done = compact_beside(&mut rng, &mut store, &mut fresh, &mut trail);
                    if done == Ok(true) {
                        trail = vec![dump(&store)];
                    }
                    done.map(|_| false)
                }
                0 => match store.checkpoint() {
                    Ok(()) => Ok(true),
                    Err(StoreError::LogFull) => Ok(false),
                    Err(e) => Err(io(e)),
                },
                1 => store.commit().map(|()| true).map_err(io),
                2 => commit_and_rest(&mut store).map(|()| true).map_err(io),
                _ => pipeline(&mut rng, &mut store, &mut fresh, &mut trail).map(|()| false),
            };
            match outcome {
                Ok(true) => trail = vec![target.clone()],
                Ok(false) => {}
                Err(()) => {
                    let now = dump(&store);
                    assert!(
                        kind > 2 || now == target,
                        "the device failed and a file changed"
                    );
                    return (true, disk.crash(&mut rng), trail);
                }
            }
        }
    }
    (false, disk.crash(&mut rng), trail)
}

#[test]
fn recovery_after_a_crash_at_any_device_call_is_a_committed_tree() {
    for seed in 1..=30 {
        for budget in 0.. {
            let (failed, crashed, legal) = run(seed, budget);
            let recovered = Store::recover(crashed).expect("recover");
            assert!(
                legal.contains(&dump(&recovered)),
                "seed {seed}, budget {budget}"
            );
            if !failed {
                break;
            }
        }
    }
}

/// process death keeps unsynced writes: mount reads a head
/// power loss may still undo, then checkpoints into its half
/// only the device may fail a checkpoint here
fn dies(done: Result<(), StoreError>) -> bool {
    match done {
        Ok(()) => false,
        Err(StoreError::Io) => true,
        Err(e) => panic!("checkpoint: {e:?}"),
    }
}

#[test]
fn a_power_loss_after_a_killed_checkpoint_and_a_remount_is_a_committed_tree() {
    for seed in 1..=20 {
        for killed in 0.. {
            let mut rng = Rng(seed);
            let disk = SimDisk::new(1 << 20);
            let mut store = Store::format(disk.clone()).unwrap();
            let mut fresh = Fresh::new();
            for _ in 0..50 {
                step(&mut rng, &mut store, &mut fresh).unwrap();
            }
            store.commit().unwrap();
            let tree = dump(&store);
            disk.set_budget(killed);
            let died = dies(store.checkpoint());
            drop(store);
            disk.set_budget(usize::MAX);
            for crash_at in 0.. {
                let remounted = SimDisk(Rc::new(RefCell::new(disk.0.borrow().clone())));
                let mut store = Store::recover(remounted.clone()).expect("remount");
                remounted.set_budget(crash_at);
                let failed = dies(store.checkpoint());
                drop(store);
                let recovered = Store::recover(remounted.crash(&mut rng)).unwrap_or_else(|e| {
                    panic!("seed {seed}, killed {killed}, crash {crash_at}: {e:?}")
                });
                assert_eq!(
                    dump(&recovered),
                    tree,
                    "seed {seed}, killed {killed}, crash {crash_at}"
                );
                if !failed {
                    break;
                }
            }
            if !died {
                break;
            }
        }
    }
}

#[test]
fn checkpoint_keeps_the_tree_and_shortens_the_log() {
    let mut rng = Rng(7);
    let disk = SimDisk::new(8 << 20);
    let mut store = Store::format(disk.clone()).unwrap();
    let mut fresh = Fresh::new();
    for _ in 0..2000 {
        step(&mut rng, &mut store, &mut fresh).unwrap();
    }
    store.commit().unwrap();
    let (before, log, free) = (dump(&store), store.committed(), store.free_blocks());
    store.checkpoint().unwrap();
    assert_eq!(dump(&store), before);
    assert!(store.committed() < log);
    assert!(store.free_blocks() > free);
    let recovered = Store::recover(disk.crash(&mut rng)).unwrap();
    assert_eq!(dump(&recovered), before);
}

/// wrong plan fails the checkpoint: many shapes must pass
#[test]
fn checkpoint_rebuilds_every_volume() {
    for seed in 1..=40 {
        let mut rng = Rng(seed);
        let disk = SimDisk::new(8 << 20);
        let mut store = Store::format(disk.clone()).unwrap();
        let mut fresh = Fresh::new();
        for round in 0..40 {
            for _ in 0..rng.below(40) {
                step(&mut rng, &mut store, &mut fresh).unwrap();
            }
            let before = dump(&store);
            store
                .checkpoint()
                .unwrap_or_else(|e| panic!("seed {seed}, round {round}: {e:?}"));
            assert_eq!(dump(&store), before, "seed {seed}, round {round}");
        }
        store.commit().unwrap();
        let before = dump(&store);
        drop(store);
        let recovered = Store::recover(disk.crash(&mut rng)).unwrap();
        assert_eq!(dump(&recovered), before, "seed {seed}");
    }
}

/// same serial, another store: its flush says nothing about this one's
#[test]
fn a_ticket_settles_only_its_own_store() {
    let mut stores: Vec<Store<SimDisk>> = (0..2)
        .map(|_| Store::format(SimDisk::new(8 << 20)).unwrap())
        .collect();
    let fork = Op::Fork {
        from: SCRATCH,
        to: 1,
    };
    let mut tickets = Vec::new();
    for store in &mut stores {
        store.mutate(&fork).unwrap();
        tickets.push(store.seal().unwrap().expect("a flush to wait for"));
    }
    let (theirs, own) = (tickets.remove(0), tickets.remove(0));
    let store = &mut stores[1];
    let before = store.committed();
    store.settle(theirs.wait()).unwrap();
    assert_eq!(
        store.committed(),
        before,
        "another store's flush settled this one"
    );
    store.settle(own.wait()).unwrap();
    assert!(store.committed() > before);
}

/// full device: a write that does not fit and a cut inside a block.
/// neither may leave a part behind for a retry to build on
#[test]
fn a_failed_operation_changes_nothing() {
    let disk = SimDisk::new(8 << 20);
    let mut store = Store::format(disk.clone()).unwrap();
    let meta = Meta {
        mode: 0o100644,
        rdev: 0,
        uid: 0,
        gid: 0,
        mtime: 0,
        ctime: 0,
        atime: 0,
    };
    let (vol, kept, fill) = (1, 2, 3);
    let fork = Op::Fork {
        from: SCRATCH,
        to: vol,
    };
    store.mutate(&fork).unwrap();
    for (ino, name) in [(kept, "kept"), (fill, "fill")] {
        let at = Link {
            dir: ROOT,
            name: name.as_bytes().to_vec(),
        };
        let edit = Edit::Create {
            at,
            ino,
            dir: false,
            meta,
        };
        store.mutate(&Op::Edit { vol, edit }).unwrap();
    }
    let bytes: Vec<u8> = (0..10_000u32).map(|i| (i % 251) as u8).collect();
    store.pwrite(vol, kept, 0, &bytes, 0, true).unwrap();
    let chunk = vec![0xaa; 64 << 10];
    while store.free_blocks() > 3 {
        let off = store.size(vol, fill).unwrap();
        let fits = chunk
            .len()
            .min((store.free_blocks() - 3) as usize * BLOCK as usize);
        store
            .pwrite(vol, fill, off, &chunk[..fits], 0, true)
            .unwrap();
    }
    store.commit().unwrap();

    // three blocks free, five asked: the first three must not stay
    let before = dump(&store);
    let off = store.size(vol, fill).unwrap();
    let refused = store.pwrite(vol, fill, off, &chunk[..5 * BLOCK as usize], 0, true);
    assert!(matches!(refused, Err(StoreError::NoSpace)));
    assert_eq!(dump(&store), before);
    store.checkpoint().unwrap();
    assert_eq!(
        store.free_blocks(),
        3,
        "blocks staged for the refused write stayed taken"
    );
    store
        .pwrite(vol, fill, off, &chunk[..3 * BLOCK as usize], 0, true)
        .unwrap();
    assert_eq!(store.free_blocks(), 0);

    for len in [6000u64, 4097, 100] {
        store.truncate(vol, kept, len, 0, true).unwrap();
        store.checkpoint().unwrap();
        assert_eq!(
            store.read(vol, kept, 0, usize::MAX).unwrap(),
            bytes[..len as usize]
        );
    }
    store.truncate(vol, kept, 5000, 0, true).unwrap();
    store.commit().unwrap();
    let recovered = Store::recover(disk.crash(&mut Rng(3))).unwrap();
    let grown = recovered.read(vol, kept, 0, usize::MAX).unwrap();
    assert_eq!(grown[..100], bytes[..100]);
    assert!(grown.len() == 5000 && grown[100..].iter().all(|byte| *byte == 0));

    // sealed: refused before any block is taken
    store.mutate(&Op::Seal { vol }).unwrap();
    let free = store.free_blocks();
    let sealed = store.pwrite(vol, kept, 0, &bytes, 0, true);
    assert!(matches!(sealed, Err(StoreError::Fs(_))));
    assert_eq!(store.free_blocks(), free);
}

/// multi-chunk file overwritten, cut, grown across checkpoints
/// node maps of unequal height, compared by unverified code
#[test]
fn a_fork_with_far_larger_inodes_checkpoints() {
    let mut rng = Rng(5);
    let disk = SimDisk::new(1 << 20);
    let mut store = Store::format(disk.clone()).unwrap();
    let meta = Meta {
        mode: 0o100644,
        rdev: 0,
        uid: 0,
        gid: 0,
        mtime: 0,
        ctime: 0,
        atime: 0,
    };
    let create = |store: &mut Store<SimDisk>, vol, ino: u64| {
        let at = Link {
            dir: ROOT,
            name: ino.to_string().into_bytes(),
        };
        let edit = Edit::Create {
            at,
            ino,
            dir: false,
            meta,
        };
        store.mutate(&Op::Edit { vol, edit }).unwrap();
    };
    let fork = |store: &mut Store<SimDisk>, from, to| store.mutate(&Op::Fork { from, to }).unwrap();
    fork(&mut store, SCRATCH, 1);
    create(&mut store, 1, 2);
    store.mutate(&Op::Seal { vol: 1 }).unwrap();
    fork(&mut store, 1, 2);
    fork(&mut store, 1, 3);
    for ino in [63, 64, 4096, 1 << 40, u64::MAX] {
        create(&mut store, 2, ino);
    }
    create(&mut store, 3, 70);
    store.commit().unwrap();
    let before = dump(&store);
    store.checkpoint().unwrap();
    assert_eq!(dump(&store), before);
    let recovered = Store::recover(disk.crash(&mut rng)).unwrap();
    assert_eq!(dump(&recovered), before);
}

/// planner is not verified: a plan it gets wrong fails the checkpoint
#[test]
fn a_write_into_scattered_blocks_is_one_record() {
    let mut rng = Rng(11);
    let disk = SimDisk::new(8 << 20);
    let mut store = Store::format(disk.clone()).unwrap();
    let meta = Meta {
        mode: 0o100644,
        rdev: 0,
        uid: 0,
        gid: 0,
        mtime: 0,
        ctime: 0,
        atime: 0,
    };
    let (vol, odd, even, big) = (1, 2, 3, 4);
    let fork = Op::Fork {
        from: SCRATCH,
        to: vol,
    };
    store.mutate(&fork).unwrap();
    for (ino, name) in [(odd, "odd"), (even, "even"), (big, "big")] {
        let at = Link {
            dir: ROOT,
            name: name.as_bytes().to_vec(),
        };
        let edit = Edit::Create {
            at,
            ino,
            dir: false,
            meta,
        };
        store.mutate(&Op::Edit { vol, edit }).unwrap();
    }
    let block = vec![0x55; BLOCK as usize];
    while store.free_blocks() >= 2 {
        for ino in [odd, even] {
            let off = store.size(vol, ino).unwrap();
            store.pwrite(vol, ino, off, &block, 0, true).unwrap();
        }
    }
    store.truncate(vol, even, 0, 0, true).unwrap();
    store.checkpoint().unwrap();

    // every other block is free: seventeen runs, the last short
    let log = store.committed();
    let data: Vec<u8> = (0..16 * BLOCK as u32 + 100)
        .map(|i| (i % 251) as u8)
        .collect();
    store.pwrite(vol, big, 0, &data, 0, true).unwrap();
    store.commit().unwrap();
    assert_eq!(store.committed() - log, 41 + (16 + 4) * 17);

    // a short block, a hole, then more: three stretches to restate
    store.truncate(vol, big, 6000, 0, true).unwrap();
    let tail = &data[..2 * BLOCK as usize + 7];
    store.pwrite(vol, big, 3 * BLOCK, tail, 0, true).unwrap();
    store.commit().unwrap();
    let before = dump(&store);
    store.checkpoint().unwrap();
    assert_eq!(dump(&store), before);
    let recovered = Store::recover(disk.crash(&mut rng)).unwrap();
    assert_eq!(dump(&recovered), before);
}

#[test]
fn a_checkpoint_restates_a_big_file_by_what_changed() {
    for seed in 1..=4 {
        let mut rng = Rng(seed);
        let disk = SimDisk::new(64 << 20);
        let mut store = Store::format(disk.clone()).unwrap();
        let meta = Meta {
            mode: 0o100644,
            rdev: 0,
            uid: 0,
            gid: 0,
            mtime: 0,
            ctime: 0,
            atime: 0,
        };
        let at = Link {
            dir: ROOT,
            name: b"big".to_vec(),
        };
        let create = Edit::Create {
            at,
            ino: 2,
            dir: false,
            meta,
        };
        let bytes =
            |rng: &mut Rng, len: u64| -> Vec<u8> { (0..len).map(|_| rng.next() as u8).collect() };
        let (mut vol, file) = (1, 2);
        store
            .mutate(&Op::Fork {
                from: SCRATCH,
                to: vol,
            })
            .unwrap();
        store.mutate(&Op::Edit { vol, edit: create }).unwrap();
        let len = (1100 + rng.below(200)) * BLOCK + rng.below(BLOCK);
        store
            .pwrite(vol, file, 0, &bytes(&mut rng, len), 0, true)
            .unwrap();
        for round in 0..5 {
            store.mutate(&Op::Seal { vol }).unwrap();
            store
                .mutate(&Op::Fork {
                    from: vol,
                    to: vol + 1,
                })
                .unwrap();
            vol += 1;
            for _ in 0..1 + rng.below(6) {
                let ragged = if rng.below(2) == 0 {
                    0
                } else {
                    rng.below(BLOCK)
                };
                // half the changes straddle a chunk edge
                let block = match rng.below(2) {
                    0 => 512 * (1 + rng.below(2)) - rng.below(2),
                    _ => rng.below(1400),
                };
                let off = block * BLOCK + ragged;
                let done = match rng.below(4) {
                    0 => store.truncate(vol, file, off, 0, true),
                    _ => {
                        let len = 1 + rng.below(3 * BLOCK);
                        store.pwrite(vol, file, off, &bytes(&mut rng, len), 0, true)
                    }
                };
                done.unwrap();
            }
            let before = dump(&store);
            store
                .checkpoint()
                .unwrap_or_else(|e| panic!("seed {seed}, round {round}: {e:?}"));
            assert!(dump(&store) == before, "seed {seed}, round {round}");
        }
        store.commit().unwrap();
        let before = dump(&store);
        drop(store);
        let recovered = Store::recover(disk.crash(&mut rng)).unwrap();
        assert!(dump(&recovered) == before, "seed {seed}");
    }
}

/// a block that changed on the device is refused, wherever its record is
#[test]
fn a_damaged_block_is_never_read() {
    let disk = SimDisk::new(8 << 20);
    let mut store = Store::format(disk.clone()).unwrap();
    let (vol, file) = (1, 2);
    let fork = Op::Fork {
        from: SCRATCH,
        to: vol,
    };
    store.mutate(&fork).unwrap();
    let edit = Edit::Create {
        at: Link {
            dir: ROOT,
            name: b"file".to_vec(),
        },
        ino: file,
        dir: false,
        meta: Meta {
            mode: 0o100644,
            rdev: 0,
            uid: 0,
            gid: 0,
            mtime: 0,
            ctime: 0,
            atime: 0,
        },
    };
    store.mutate(&Op::Edit { vol, edit }).unwrap();
    // block 2 cut short, 3 a hole
    let data: Vec<u8> = (0..3 * BLOCK).map(|i| (i % 253) as u8).collect();
    store.pwrite(vol, file, 0, &data, 0, true).unwrap();
    store.truncate(vol, file, 2 * BLOCK + 100, 0, true).unwrap();
    store.truncate(vol, file, 4 * BLOCK, 0, true).unwrap();
    store.commit().unwrap();

    let whole = |store: &Store<SimDisk>| store.read(vol, file, 0, 4 * BLOCK as usize);
    let good = whole(&store).unwrap();
    assert_eq!(
        good[..2 * BLOCK as usize + 100],
        data[..2 * BLOCK as usize + 100]
    );
    assert!(good[2 * BLOCK as usize + 100..]
        .iter()
        .all(|byte| *byte == 0));
    let place = |store: &Store<SimDisk>, k: usize| {
        let node = store.vols().volume(vol).unwrap().fs.nodes().get(file);
        match &node.unwrap().body {
            Body::File(file) => file.block(k).addr,
            Body::Dir(_) => unreachable!(),
        }
    };
    let part = |store: &Store<SimDisk>, off, len| store.read(vol, file, off, len);
    for round in 0..3 {
        for k in 0..3 {
            let at = place(&store, k);
            // in the short block: past what the file has of it
            let bit = at as usize + BLOCK as usize - 1;
            disk.rot(|sim| &mut sim.body[bit]);
            let off = k as u64 * BLOCK;
            assert_eq!(whole(&store), Err(StoreError::Damaged(at)));
            assert_eq!(part(&store, off + 50, 10), Err(StoreError::Damaged(at)));
            // filling up a block reads the rest of it: damage must not pass for good
            assert_eq!(
                store.pwrite(vol, file, off + 5, &[1], 0, true),
                Err(StoreError::Damaged(at))
            );
            let other = (off + BLOCK) % (3 * BLOCK);
            let len = 100;
            let there = other as usize..other as usize + len;
            assert_eq!(part(&store, other, len).unwrap(), good[there]);
            disk.rot(|sim| &mut sim.body[bit]);
            assert_eq!(whole(&store).unwrap(), good);
        }
        // sums from the log's tail, from a checkpoint, from a recovery
        match round {
            0 => store.checkpoint().unwrap(),
            _ => {
                drop(store);
                store = Store::recover(disk.clone()).unwrap();
            }
        }
    }
}

/// damage to newest batch or head: fall back. older: reported
#[test]
fn a_flipped_bit_rolls_back_the_newest_commit_or_is_reported() {
    let mut rng = Rng(3);
    let disk = SimDisk::new(1 << 20);
    let mut store = Store::format(disk.clone()).unwrap();
    let mut fresh = Fresh::new();
    let mut commit = |store: &mut Store<SimDisk>| {
        for _ in 0..50 {
            step(&mut rng, store, &mut fresh).unwrap();
        }
        store.commit().unwrap();
        (dump(store), store.committed() as usize)
    };
    let (first, old) = commit(&mut store);
    let (_, new) = commit(&mut store);
    assert!(0 < old && old < new);
    drop(store);
    let mut rng = Rng(5);
    for at in [0, old / 2, old - 1] {
        let rotten = disk.crash(&mut rng);
        rotten.rot(|sim| &mut sim.body[at]);
        assert!(matches!(Store::recover(rotten), Err(StoreError::Corrupt)));
    }
    for at in [old, (old + new) / 2, new - 1] {
        let rotten = disk.crash(&mut rng);
        rotten.rot(|sim| &mut sim.body[at]);
        assert_eq!(dump(&Store::recover(rotten).unwrap()), first);
    }
    let newest = |sim: &Sim| (sim.head[0] < sim.head[1]) as usize;
    for at in [8, 16, 24, 56, 88, 151] {
        let rotten = disk.crash(&mut rng);
        rotten.rot(|sim| {
            let slot = newest(sim);
            &mut sim.head[slot][at]
        });
        assert_eq!(dump(&Store::recover(rotten.clone()).unwrap()), first);
        rotten.rot(|sim| {
            let slot = 1 - newest(sim);
            &mut sim.head[slot][at]
        });
        assert!(matches!(Store::recover(rotten), Err(StoreError::Corrupt)));
    }
}

/// layout follows device size: other size, other filesystem
#[test]
fn a_device_of_another_size_is_refused() {
    let mut rng = Rng(11);
    let disk = SimDisk::new(1 << 20);
    let mut store = Store::format(disk.clone()).unwrap();
    let mut fresh = Fresh::new();
    for _ in 0..20 {
        step(&mut rng, &mut store, &mut fresh).unwrap();
    }
    store.commit().unwrap();
    drop(store);
    let sim = disk.0.borrow();
    let mut grown = sim.body.clone();
    grown.resize(2 << 20, 0);
    let moved = SimDisk::quiet(sim.head.clone(), grown);
    assert!(matches!(Store::recover(moved), Err(StoreError::Resized)));
}

#[test]
fn a_damaged_log_is_put_back_from_its_second_copy() {
    let mut rng = Rng(17);
    let disk = SimDisk::new(2 << 20);
    let mut store = Store::format(disk.clone()).unwrap();
    let mut fresh = Fresh::new();
    for round in 0..6 {
        for _ in 0..200 {
            step(&mut rng, &mut store, &mut fresh).unwrap();
        }
        // the log is in the one half, then in the other
        match round % 2 {
            0 => {}
            _ => store.checkpoint().unwrap(),
        }
        commit_and_rest(&mut store).unwrap();
        let whole = dump(&store);
        let len = store.committed() as usize;
        let room = store.log_room() as usize;
        let halves = len / (2 * BLOCK as usize) * BLOCK as usize;
        let newest = |sim: &Sim| {
            let heads = [0, 1].map(|slot| get_head(&sim.head[slot]).unwrap());
            heads.into_iter().max_by_key(|head| head.seq).unwrap()
        };
        // one copy, the other, both in different places
        for hurt in [vec![0], vec![1], vec![0, 1]] {
            if hurt.len() > 1 && halves == 0 {
                continue;
            }
            let rotten = disk.crash(&mut rng);
            for (n, copy) in hurt.iter().enumerate() {
                for _ in 0..2 {
                    let at = n * halves + rng.below(halves.max(100) as u64) as usize;
                    rotten.rot(|sim| {
                        let half = newest(sim).half as usize ^ copy;
                        &mut sim.body[half * room + at]
                    });
                }
            }
            let healed = firn_core::store::heal(&mut rotten.clone()).unwrap();
            assert_eq!(healed.log_bytes > 0, hurt.contains(&0), "{hurt:?}");
            let recovered = Store::recover_newest(rotten).unwrap();
            assert_eq!(dump(&recovered), whole);
        }
        // the same bytes in both: nothing to do but say so
        let lost = disk.crash(&mut rng);
        for at in [100, room + 100] {
            lost.rot(|sim| &mut sim.body[at]);
        }
        assert_eq!(
            firn_core::store::heal(&mut lost.clone()).unwrap(),
            Default::default()
        );
        assert!(matches!(Store::recover(lost), Err(StoreError::Corrupt)));
    }
}

/// memory still has it whole: a checkpoint writes it anew
#[test]
fn a_log_damaged_under_a_running_store_is_noticed() {
    let mut rng = Rng(23);
    let disk = SimDisk::new(2 << 20);
    let mut store = Store::format(disk.clone()).unwrap();
    let mut fresh = Fresh::new();
    for _ in 0..200 {
        step(&mut rng, &mut store, &mut fresh).unwrap();
    }
    store.commit().unwrap();
    disk.rot(|sim| &mut sim.body[500]);
    disk.rot(|sim| &mut sim.stable[500]);
    while store.twin().unwrap() {}
    assert!(store.rotten());
    let whole = dump(&store);
    store.checkpoint().unwrap();
    commit_and_rest(&mut store).unwrap();
    assert!(!store.rotten());
    assert_eq!(dump(&Store::recover(disk.crash(&mut rng)).unwrap()), whole);
}
