//! One lock around the store, shared by requests that only read, plus
//! what FUSE needs and the model does not have: inode allocation and
//! kernel reference counts.

use firn_core::disk::FileDisk;
use firn_core::model::{Error, Ino, Link, Op, BLOCK, ROOT};
use firn_core::store::{Store, StoreError};
use firn_core::stored::StoredOp;
use firn_core::tree::{Body, Node};
use std::collections::HashMap;
use std::sync::{Arc, Mutex, MutexGuard, RwLock, RwLockReadGuard, RwLockWriteGuard};
use std::thread;
use std::time::Duration;

/// When `fsync` returns.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Durability {
    /// After everything before the call is on the device.
    Strict,
    /// At once. A crash may lose up to one commit interval of acknowledged
    /// work; ordering still holds.
    Relaxed,
}

pub struct Engine {
    state: RwLock<State>,
    /// Lookups the kernel holds per inode. An orphan is reaped when its
    /// count reaches zero. Taken only while `state` is held, so a count
    /// cannot rise between an unlink and the reap that follows it.
    lookups: Mutex<HashMap<Ino, u64>>,
    /// Held for a whole commit, so that one batch is in flight at a time.
    /// `state` is taken only for the short steps between flushes.
    committing: Mutex<()>,
    durability: Durability,
}

pub struct State {
    store: Store<FileDisk>,
    next_ino: Ino,
    /// Log size right after the last checkpoint.
    compact: u64,
}

/// What the best value of depends on the device. `firnfs probe` measures
/// it. Add a field only for a cost that differs between devices by more
/// than the code can find out or absorb.
#[derive(Clone, Copy)]
pub struct Tuning {
    /// Time between timed commits.
    pub commit_every: Duration,
    /// Data a commit hashes to save a second flush.
    pub hash_budget: u64,
}

impl Default for Tuning {
    fn default() -> Tuning {
        Tuning {
            commit_every: Duration::from_millis(50),
            hash_budget: firn_core::store::HASH_BUDGET,
        }
    }
}

/// A log below this size is not worth compacting.
const SMALL_LOG: u64 = 1 << 20;

impl Engine {
    pub fn open(
        disk: FileDisk,
        durability: Durability,
        tuning: Tuning,
    ) -> Result<Arc<Engine>, StoreError> {
        let mut store = Store::recover(disk)?;
        store.set_hash_budget(tuning.hash_budget);
        let next_ino = store
            .fs()
            .nodes()
            .keys()
            .next_back()
            .map_or(ROOT, |last| *last)
            + 1;
        let mut state = State {
            store,
            next_ino,
            compact: 0,
        };
        state.reap_orphans()?;
        state.checkpoint()?;
        let engine = Arc::new(Engine {
            state: RwLock::new(state),
            lookups: Mutex::default(),
            committing: Mutex::default(),
            durability,
        });
        engine.spawn_committer(tuning.commit_every);
        Ok(engine)
    }

    /// For requests that change something.
    pub fn lock(&self) -> RwLockWriteGuard<'_, State> {
        self.state
            .write()
            .unwrap_or_else(|poisoned| poisoned.into_inner())
    }

    /// For requests that only read. They run in parallel.
    pub fn view(&self) -> RwLockReadGuard<'_, State> {
        self.state
            .read()
            .unwrap_or_else(|poisoned| poisoned.into_inner())
    }

    fn lookups(&self) -> MutexGuard<'_, HashMap<Ino, u64>> {
        self.lookups
            .lock()
            .unwrap_or_else(|poisoned| poisoned.into_inner())
    }

    /// The caller holds `state`, either way.
    pub fn remember(&self, ino: Ino) {
        *self.lookups().entry(ino).or_insert(0) += 1;
    }

    pub fn forget(&self, ino: Ino, count: u64) {
        let mut state = self.lock();
        let mut lookups = self.lookups();
        let Some(held) = lookups.get_mut(&ino) else {
            return;
        };
        *held = held.saturating_sub(count);
        if *held == 0 {
            lookups.remove(&ino);
            state.reap_if_orphan(ino);
        }
    }

    /// Call after an operation that may have orphaned `ino`.
    pub fn reap_if_unreferenced(&self, state: &mut State, ino: Ino) {
        if !self.lookups().contains_key(&ino) {
            state.reap_if_orphan(ino);
        }
    }

    pub fn fsync(&self) -> Result<(), StoreError> {
        match self.durability {
            Durability::Strict => self.commit(),
            Durability::Relaxed => Ok(()),
        }
    }

    /// Makes everything applied before the call durable. The flush runs
    /// without `state`, so other requests go on meanwhile. A request that
    /// needs the batch out of the way finishes it itself; the steps here
    /// then find nothing left to do.
    ///
    /// Afterwards compacts the log once it has doubled since the last
    /// checkpoint. That keeps the log within a constant factor of the tree
    /// at amortized constant cost per byte logged.
    pub fn commit(&self) -> Result<(), StoreError> {
        let _turn = self
            .committing
            .lock()
            .unwrap_or_else(|poisoned| poisoned.into_inner());
        // A batch leaves out data that was not hashed. The flush that
        // commits the batch makes that data durable, and a second round
        // then commits it.
        for _ in 0..2 {
            let Some(ticket) = self.lock().store.seal()? else {
                break;
            };
            let partial = ticket.partial;
            let flushed = ticket.wait();
            self.lock().store.settle(flushed)?;
            if !partial {
                break;
            }
        }
        let mut state = self.lock();
        if state.store.committed() > 2 * state.compact + SMALL_LOG {
            state.checkpoint()?;
        }
        Ok(())
    }

    /// Commits on a timer until the engine is dropped or the store fails.
    fn spawn_committer(self: &Arc<Self>, every: Duration) {
        let engine = Arc::downgrade(self);
        thread::spawn(move || loop {
            thread::sleep(every);
            let Some(engine) = engine.upgrade() else {
                return;
            };
            if engine.commit().is_err() {
                return;
            }
        });
    }
}

impl State {
    pub fn store(&self) -> &Store<FileDisk> {
        &self.store
    }

    pub fn node(&self, ino: Ino) -> Option<&Node> {
        self.store.fs().nodes().get(&ino)
    }

    /// A full device may be mostly garbage, so checkpoint once before giving
    /// up: that compacts the log and frees unreferenced blocks.
    fn retrying<T>(
        &mut self,
        mut attempt: impl FnMut(&mut Self) -> Result<T, StoreError>,
    ) -> Result<T, StoreError> {
        match attempt(self) {
            Err(StoreError::NoSpace) => {
                self.checkpoint()?;
                attempt(self)
            }
            done => done,
        }
    }

    pub fn mutate(&mut self, op: StoredOp) -> Result<(), StoreError> {
        self.retrying(|state| state.store.mutate(&op))
    }

    pub fn read(&self, ino: Ino, off: u64, len: usize) -> Result<Vec<u8>, StoreError> {
        self.store.read(ino, off, len)
    }

    fn size(&self, ino: Ino) -> Result<u64, StoreError> {
        match self.node(ino).map(|node| &node.body) {
            Some(Body::File(file)) => Ok(file.len()),
            Some(Body::Dir(_)) => Err(StoreError::Fs(Error::IsDir)),
            None => Err(StoreError::Fs(Error::NotFound)),
        }
    }

    /// Writes `data` at `off`. The store only replaces whole blocks, so a
    /// write that starts or ends inside one is widened to the block edges
    /// with the bytes already there.
    pub fn write(&mut self, ino: Ino, off: u64, data: &[u8], mtime: u64) -> Result<(), StoreError> {
        if data.is_empty() {
            return Ok(());
        }
        let size = self.size(ino)?;
        let too_big = StoreError::Fs(Error::TooBig);
        let end = off.checked_add(data.len() as u64).ok_or(too_big)?;
        let start = off / BLOCK * BLOCK;
        let stop = if end >= size {
            end
        } else {
            end.checked_next_multiple_of(BLOCK)
                .ok_or(too_big)?
                .min(size)
        };
        let mut widened;
        let whole = if start == off && stop == end {
            data
        } else {
            widened = vec![0; (stop - start) as usize];
            let head = self.read(ino, start, (off - start) as usize)?;
            let tail = self.read(ino, end, (stop - end) as usize)?;
            widened[..head.len()].copy_from_slice(&head);
            widened[(off - start) as usize..][..data.len()].copy_from_slice(data);
            widened[(end - start) as usize..][..tail.len()].copy_from_slice(&tail);
            &widened
        };
        let mut done = 0;
        while done < whole.len() {
            let rest = &whole[done..];
            done += self
                .retrying(|state| state.store.write_run(ino, start + done as u64, rest, mtime))?;
        }
        Ok(())
    }

    /// Sets the size. The store shrinks only to a block edge, so a cut
    /// inside a block drops that block and writes its kept part back.
    pub fn truncate(&mut self, ino: Ino, len: u64, mtime: u64) -> Result<(), StoreError> {
        let size = self.size(ino)?;
        let kept = len % BLOCK;
        if len >= size || kept == 0 {
            return self.mutate(Op::Truncate { ino, len, mtime });
        }
        let edge = self.read(ino, len - kept, kept as usize)?;
        self.mutate(Op::Truncate {
            ino,
            len: len - kept,
            mtime,
        })?;
        self.write(ino, len - kept, &edge, mtime)
    }

    /// A checkpoint that finds no room changes nothing and is not an error:
    /// the log stays as it is.
    fn checkpoint(&mut self) -> Result<(), StoreError> {
        match self.store.checkpoint() {
            Ok(()) | Err(StoreError::NoSpace) => {}
            Err(e) => return Err(e),
        }
        self.compact = self.store.committed();
        self.store.commit()
    }

    pub fn alloc_ino(&mut self) -> Ino {
        let ino = self.next_ino;
        self.next_ino += 1;
        ino
    }

    fn reap_if_orphan(&mut self, ino: Ino) {
        if ino != ROOT && self.node(ino).is_some_and(|node| node.link.is_none()) {
            // Failure leaves the orphan for the next mount to reap.
            let _ = self.store.mutate(&Op::Reap { ino });
        }
    }

    fn reap_orphans(&mut self) -> Result<(), StoreError> {
        let orphans: Vec<Ino> = (self.store.fs().nodes().iter())
            .filter(|(ino, node)| **ino != ROOT && node.link.is_none())
            .map(|(ino, _)| *ino)
            .collect();
        orphans
            .into_iter()
            .try_for_each(|ino| self.store.mutate(&Op::Reap { ino }))
    }
}

pub fn link(dir: Ino, name: &[u8]) -> Link<Vec<u8>> {
    Link {
        dir,
        name: name.to_vec(),
    }
}
