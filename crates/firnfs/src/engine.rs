//! One lock around the store, shared by requests that only read, plus
//! what FUSE needs and the model does not have: names for new inodes and
//! volumes, and what the kernel still refers to.

use crate::handles::{Handles, Key};
use firn_core::disk::FileDisk;
use firn_core::model::{Edit, Ino, Link, Op, Vol, ROOT};
use firn_core::store::{Store, StoreError};
use firn_core::stored::StoredEdit;
use firn_core::tree::{Body, File, Node, Volume};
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
    /// Taken only while `state` is held, so the kernel cannot gain a
    /// reference between an unlink and the reap that follows it.
    handles: Mutex<Handles>,
    /// Held for a whole commit, so that one batch is in flight at a time.
    /// `state` is taken only for the short steps between flushes.
    committing: Mutex<()>,
    durability: Durability,
    /// Whether a file no fork has changed is one inode to the kernel in
    /// all of them. See `Engine::key`.
    shared: bool,
}

pub struct State {
    store: Store<FileDisk>,
    next_ino: Ino,
    next_vol: Vol,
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
        shared: bool,
        tuning: Tuning,
    ) -> Result<Arc<Engine>, StoreError> {
        let mut store = Store::recover(disk)?;
        release_freed();
        store.set_hash_budget(tuning.hash_budget);
        let next_ino = (store.vols().iter())
            .filter_map(|(_, volume)| volume.fs.nodes().last())
            .max()
            .unwrap_or(ROOT)
            + 1;
        let next_vol = store
            .vols()
            .iter()
            .map(|(vol, _)| vol + 1)
            .max()
            .unwrap_or(1);
        let mut state = State {
            store,
            next_ino,
            next_vol,
            compact: 0,
        };
        let open: Vec<Vol> = (state.store.vols().iter())
            .filter(|(_, volume)| !volume.sealed)
            .map(|(vol, _)| vol)
            .collect();
        for vol in open {
            state.reap_orphans(vol)?;
        }
        state.checkpoint()?;
        let engine = Arc::new(Engine {
            state: RwLock::new(state),
            handles: Mutex::default(),
            committing: Mutex::default(),
            durability,
            shared,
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

    pub fn shared(&self) -> bool {
        self.shared
    }

    /// What the kernel is to call node `ino` of `vol`: for a file, its
    /// owner and inode, so that forks share what none of them changed.
    /// Without sharing, and for a directory, the volume and inode.
    pub fn key(&self, state: &State, vol: Vol, ino: Ino) -> Option<Key> {
        let node = state.node(vol, ino)?;
        let vol = match node.body {
            Body::File(_) if self.shared => node.owner,
            _ => vol,
        };
        Some(Key::Node { vol, ino })
    }

    /// The caller holds `state`, either way.
    pub fn handles(&self) -> MutexGuard<'_, Handles> {
        self.handles
            .lock()
            .unwrap_or_else(|poisoned| poisoned.into_inner())
    }

    pub fn forget(&self, id: u64, count: u64) {
        let mut state = self.lock();
        if let Some(Key::Node { vol, ino }) = self.handles().forget(id, count) {
            state.reap_if_orphan(vol, ino);
        }
    }

    /// Call after an edit that may have orphaned `ino` of `vol`. An
    /// orphan is its volume's own, so that is its key.
    pub fn reap_if_unreferenced(&self, state: &mut State, vol: Vol, ino: Ino) {
        if !self.handles().holds(Key::Node { vol, ino }) {
            state.reap_if_orphan(vol, ino);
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

    pub fn volume(&self, vol: Vol) -> Option<&Volume> {
        self.store.vols().volume(vol)
    }

    pub fn node(&self, vol: Vol, ino: Ino) -> Option<&Node> {
        self.volume(vol)?.fs.nodes().get(ino)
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

    fn mutate(&mut self, op: Op<Vec<u8>, firn_core::disk::Extent>) -> Result<(), StoreError> {
        self.retrying(|state| state.store.mutate(&op))
    }

    pub fn edit(&mut self, vol: Vol, edit: StoredEdit) -> Result<(), StoreError> {
        self.mutate(Op::Edit { vol, edit })
    }

    pub fn read(&self, vol: Vol, ino: Ino, off: u64, len: usize) -> Result<Vec<u8>, StoreError> {
        self.store.read(vol, ino, off, len)
    }

    /// Writes `data` at `off`. A retry after a checkpoint made room repeats
    /// the part already applied, which changes nothing.
    pub fn write(
        &mut self,
        vol: Vol,
        ino: Ino,
        off: u64,
        data: &[u8],
        mtime: u64,
        fsetid: bool,
    ) -> Result<(), StoreError> {
        if data.is_empty() {
            return Ok(());
        }
        self.retrying(|state| state.store.pwrite(vol, ino, off, data, mtime, fsetid))
    }

    pub fn truncate(
        &mut self,
        vol: Vol,
        ino: Ino,
        len: u64,
        mtime: u64,
        fsetid: bool,
    ) -> Result<(), StoreError> {
        self.retrying(|state| state.store.ptruncate(vol, ino, len, mtime, fsetid))
    }

    /// A new volume that starts as a copy of `from`, which must be sealed.
    /// It is named `wanted`, or by the next free number if that is none.
    pub fn fork(&mut self, from: Vol, wanted: Option<Vol>) -> Result<Vol, StoreError> {
        let to = wanted.unwrap_or(self.next_vol);
        self.mutate(Op::Fork { from, to })?;
        self.next_vol = self.next_vol.max(to.saturating_add(1));
        Ok(to)
    }

    /// Nothing changes `vol` from here on. Files that were unlinked while
    /// open go first: a sealed volume could never let go of them.
    pub fn seal(&mut self, vol: Vol) -> Result<(), StoreError> {
        self.reap_orphans(vol)?;
        self.mutate(Op::Seal { vol })
    }

    pub fn discard(&mut self, vol: Vol) -> Result<(), StoreError> {
        self.mutate(Op::Drop { vol })
    }

    /// What `vol` holds that the volume it was forked from does not: how
    /// many nodes it made or changed, and how many blocks of theirs it
    /// wrote. Takes time in what the two differ by.
    pub fn usage(&self, vol: Vol) -> Option<(u64, u64)> {
        let volume = self.volume(vol)?;
        let parent = self.volume(volume.parent)?;
        let (mut nodes, mut blocks) = (0, 0);
        for (_, was, now) in parent.fs.nodes().diff(volume.fs.nodes()) {
            let Some(now) = now else { continue };
            nodes += 1;
            if let Body::File(file) = &now.body {
                blocks += match was.map(|was| &was.body) {
                    Some(Body::File(was)) => file.changed(was).count(),
                    _ => file.changed(&File::new()).count(),
                } as u64;
            }
        }
        Some((nodes, blocks))
    }

    /// A checkpoint that finds no room changes nothing and is not an error:
    /// the log stays as it is.
    fn checkpoint(&mut self) -> Result<(), StoreError> {
        match self.store.checkpoint() {
            Ok(()) | Err(StoreError::NoSpace) => {}
            Err(e) => return Err(e),
        }
        self.compact = self.store.committed();
        release_freed();
        self.store.commit()
    }

    pub fn alloc_ino(&mut self) -> Ino {
        let ino = self.next_ino;
        self.next_ino += 1;
        ino
    }

    fn reap_if_orphan(&mut self, vol: Vol, ino: Ino) {
        if ino != ROOT
            && self
                .node(vol, ino)
                .is_some_and(|node| node.links.is_empty())
        {
            // Failure leaves the orphan for the next mount to reap. In a
            // sealed volume there is none to reap: `seal` saw to that.
            let _ = self.edit(vol, Edit::Reap { ino });
        }
    }

    /// Reaps what `vol` unlinked and never let go of. A sealed parent has
    /// no orphans, so they are all among the nodes `vol` changed.
    fn reap_orphans(&mut self, vol: Vol) -> Result<(), StoreError> {
        let Some(volume) = self.volume(vol) else {
            return Ok(());
        };
        let Some(parent) = self.volume(volume.parent) else {
            return Ok(());
        };
        let orphans: Vec<Ino> = (parent.fs.nodes().diff(volume.fs.nodes()).into_iter())
            .filter(|(ino, _, node)| *ino != ROOT && node.is_some_and(|node| node.links.is_empty()))
            .map(|(ino, _, _)| ino)
            .collect();
        orphans
            .into_iter()
            .try_for_each(|ino| self.edit(vol, Edit::Reap { ino }))
    }
}

/// Hands freed memory back to the system. Recovery and a checkpoint build
/// the whole log in memory and drop it, and the allocator would keep it.
fn release_freed() {
    // SAFETY: only releases pages the allocator holds free.
    #[cfg(target_env = "gnu")]
    unsafe {
        libc::malloc_trim(0);
    }
}

pub fn link(dir: Ino, name: &[u8]) -> Link<Vec<u8>> {
    Link {
        dir,
        name: name.to_vec(),
    }
}
