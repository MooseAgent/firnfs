//! store behind one lock, plus inode, volume and kernel bookkeeping

use crate::handles::{Handles, Key};
use firn_core::disk::{FileDisk, Reader};
use firn_core::model::{Edit, Error, Ino, Link, Op, Vol, ROOT};
use firn_core::store::{Store, StoreError};
use firn_core::stored::{StoredEdit, StoredOp};
use firn_core::tree::{Body, File, Node, Volume};
use std::collections::BTreeSet;
use std::sync::{
    Arc, LockResult, Mutex, MutexGuard, RwLock, RwLockReadGuard, RwLockWriteGuard, TryLockError,
    TryLockResult,
};
use std::thread;
use std::time::{Duration, Instant};

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Durability {
    /// fsync waits for the device
    Strict,
    /// fsync returns at once: crash loses one commit interval
    Relaxed,
}

pub struct Engine {
    state: RwLock<State>,
    /// taken under `state`: no kernel reference appears before reap
    handles: Mutex<Handles>,
    /// held across a commit: one batch in flight
    committing: Mutex<()>,
    durability: Durability,
    /// see `Engine::key`
    shared: bool,
    reader: Reader,
    epoch: Arc<Epoch>,
}

/// shared while reading located bytes. a checkpoint frees blocks:
/// it takes this alone, under `state`
type Epoch = RwLock<()>;

pub struct State {
    store: Store<FileDisk>,
    next_ino: Ino,
    next_vol: Vol,
    /// since mount: kernel may still cache under these names
    dropped: BTreeSet<Vol>,
    /// log size when a checkpoint last found no room
    stuck: u64,
    /// checkpoints, and nanoseconds every request waited for them
    paused: [u64; 2],
    epoch: Arc<Epoch>,
}

/// device-dependent, measured by `firnfs probe`
#[derive(Clone, Copy)]
pub struct Tuning {
    pub commit_every: Duration,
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

/// a holder is done in microseconds, a sleeper wakes across cores
const SPIN: Duration = Duration::from_micros(50);

/// None: still held after `SPIN`
fn spin<G>(mut attempt: impl FnMut() -> TryLockResult<G>) -> Option<LockResult<G>> {
    let start = Instant::now();
    loop {
        match attempt() {
            Ok(guard) => return Some(Ok(guard)),
            Err(TryLockError::Poisoned(poisoned)) => return Some(Err(poisoned)),
            Err(TryLockError::WouldBlock) if start.elapsed() < SPIN => std::hint::spin_loop(),
            Err(TryLockError::WouldBlock) => return None,
        }
    }
}

/// log a checkpoint may leave uncompacted, as bounds on a quarter of
/// a log half. every request waits for a checkpoint, and a mount only
/// replays what one left: about 12 ms per MiB
const SLACK: (u64, u64) = (1 << 20, 32 << 20);

impl Engine {
    pub fn open(
        disk: FileDisk,
        durability: Durability,
        shared: bool,
        tuning: Tuning,
    ) -> Result<Arc<Engine>, StoreError> {
        let reader = disk.reader();
        let epoch = Arc::new(Epoch::default());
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
            dropped: BTreeSet::new(),
            stuck: 0,
            paused: [0; 2],
            epoch: epoch.clone(),
        };
        let open: Vec<Vol> = (state.store.vols().iter())
            .filter(|(_, volume)| !volume.sealed)
            .map(|(vol, _)| vol)
            .collect();
        for vol in open {
            state.reap_orphans(vol)?;
        }
        // log replays as found: checkpoint only when due
        if state.due() {
            state.checkpoint()?;
        }
        release_freed();
        let engine = Arc::new(Engine {
            state: RwLock::new(state),
            handles: Mutex::default(),
            committing: Mutex::default(),
            durability,
            shared,
            reader,
            epoch,
        });
        engine.spawn_committer(tuning.commit_every);
        Ok(engine)
    }

    pub fn lock(&self) -> RwLockWriteGuard<'_, State> {
        let held = spin(|| self.state.try_write()).unwrap_or_else(|| self.state.write());
        held.unwrap_or_else(|poisoned| poisoned.into_inner())
    }

    /// shared: readers run in parallel
    pub fn view(&self) -> RwLockReadGuard<'_, State> {
        let held = spin(|| self.state.try_read()).unwrap_or_else(|| self.state.read());
        held.unwrap_or_else(|poisoned| poisoned.into_inner())
    }

    pub fn shared(&self) -> bool {
        self.shared
    }

    /// device read outside `state`: writers do not wait for it
    pub fn read(&self, vol: Vol, ino: Ino, off: u64, len: usize) -> Result<Vec<u8>, StoreError> {
        let state = self.view();
        let pieces = state.store.locate(vol, ino, off, len)?;
        // no checkpoint waits here: it would hold `state`
        let epoch = self.epoch.read();
        drop(state);
        let data = self.reader.fetch(&pieces).map_err(|_| StoreError::Io);
        drop(epoch);
        data
    }

    /// shared file: (owner, ino), one kernel inode for all forks
    pub fn key(&self, state: &State, vol: Vol, ino: Ino) -> Option<Key> {
        let node = state.node(vol, ino)?;
        let vol = match node.body {
            Body::File(_) if self.shared => node.owner,
            _ => vol,
        };
        Some(Key::Node { vol, ino })
    }

    /// caller holds `state`
    pub fn handles(&self) -> MutexGuard<'_, Handles> {
        self.handles
            .lock()
            .unwrap_or_else(|poisoned| poisoned.into_inner())
    }

    /// lookups the kernel dropped, as (id, count)
    pub fn forget(&self, dropped: impl Iterator<Item = (u64, u64)>) {
        let orphans: Vec<(Vol, Ino)> = {
            let state = self.view();
            let mut handles = self.handles();
            dropped
                .filter_map(|(id, count)| handles.forget(id, count))
                .filter_map(|key| match key {
                    Key::Node { vol, ino } if state.orphan(vol, ino) => Some((vol, ino)),
                    _ => None,
                })
                .collect()
        };
        if orphans.is_empty() {
            return;
        }
        // one write lock for the batch. unlocked meanwhile: checked again
        let mut state = self.lock();
        for (vol, ino) in orphans {
            self.reap_if_unreferenced(&mut state, vol, ino);
        }
    }

    /// orphan is its volume's own: that is its key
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

    /// flush waits without `state`
    pub fn commit(&self) -> Result<(), StoreError> {
        let _turn = self
            .committing
            .lock()
            .unwrap_or_else(|poisoned| poisoned.into_inner());
        // unhashed data rides first flush, second round commits it
        for _ in 0..2 {
            let Some(ticket) = self.lock().store.seal()? else {
                break;
            };
            let partial = ticket.partial();
            let flushed = ticket.wait();
            self.lock().store.settle(flushed)?;
            if !partial {
                break;
            }
        }
        let mut state = self.lock();
        if state.due() {
            state.checkpoint()?;
        }
        Ok(())
    }

    fn spawn_committer(self: &Arc<Self>, every: Duration) {
        let engine = Arc::downgrade(self);
        thread::spawn(move || loop {
            thread::sleep(every);
            let Some(engine) = engine.upgrade() else {
                return;
            };
            if let Err(e) = engine.commit() {
                eprintln!("firnfs: background commit stopped: {e:?}");
                return;
            }
        });
    }
}

impl State {
    pub fn store(&self) -> &Store<FileDisk> {
        &self.store
    }

    pub fn paused(&self) -> [u64; 2] {
        self.paused
    }

    pub fn volume(&self, vol: Vol) -> Option<&Volume> {
        self.store.vols().volume(vol)
    }

    pub fn node(&self, vol: Vol, ino: Ino) -> Option<&Node> {
        self.volume(vol)?.fs.nodes().get(ino)
    }

    /// full may be garbage: checkpoint, retry. failed attempt changed nothing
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

    fn mutate(&mut self, op: StoredOp) -> Result<(), StoreError> {
        self.retrying(|state| state.store.mutate(&op))
    }

    pub fn edit(&mut self, vol: Vol, edit: StoredEdit) -> Result<(), StoreError> {
        self.mutate(Op::Edit { vol, edit })
    }

    pub fn read(&self, vol: Vol, ino: Ino, off: u64, len: usize) -> Result<Vec<u8>, StoreError> {
        self.store.read(vol, ino, off, len)
    }

    pub fn write(
        &mut self,
        vol: Vol,
        ino: Ino,
        off: u64,
        data: &[u8],
        time: u64,
        fsetid: bool,
    ) -> Result<(), StoreError> {
        if data.is_empty() {
            return Ok(());
        }
        self.retrying(|state| state.store.pwrite(vol, ino, off, data, time, fsetid))
    }

    pub fn truncate(
        &mut self,
        vol: Vol,
        ino: Ino,
        len: u64,
        time: u64,
        fsetid: bool,
    ) -> Result<(), StoreError> {
        self.retrying(|state| state.store.truncate(vol, ino, len, time, fsetid))
    }

    pub fn fork(&mut self, from: Vol, wanted: Option<Vol>) -> Result<Vol, StoreError> {
        let to = wanted.unwrap_or(self.next_vol);
        if self.dropped.contains(&to) {
            return Err(StoreError::Fs(Error::Exists));
        }
        self.mutate(Op::Fork { from, to })?;
        self.next_vol = self.next_vol.max(to.saturating_add(1));
        Ok(to)
    }

    /// orphans go first: sealed volume could never drop them
    pub fn seal(&mut self, vol: Vol) -> Result<(), StoreError> {
        self.reap_orphans(vol)?;
        self.mutate(Op::Seal { vol })
    }

    pub fn discard(&mut self, vol: Vol) -> Result<(), StoreError> {
        self.mutate(Op::Drop { vol })?;
        self.dropped.insert(vol);
        Ok(())
    }

    /// changed since fork: nodes, blocks. time in the difference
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

    /// log doubled since it was last compact, and then some
    fn due(&self) -> bool {
        let compact = self.store.compacted().max(self.stuck);
        let slack = (self.store.log_room() / 4).clamp(SLACK.0, SLACK.1);
        self.store.committed() > 2 * compact + slack
    }

    /// no room, or a plan that did not replay: log stays
    fn checkpoint(&mut self) -> Result<(), StoreError> {
        let start = Instant::now();
        let done = self.compact();
        self.paused[0] += 1;
        self.paused[1] += start.elapsed().as_nanos() as u64;
        done
    }

    fn compact(&mut self) -> Result<(), StoreError> {
        let done = {
            let _alone = self.epoch.write();
            self.store.checkpoint()
        };
        match done {
            Ok(()) => {}
            Err(e @ (StoreError::NoSpace | StoreError::BadPlan)) => {
                if e == StoreError::BadPlan {
                    eprintln!("firnfs: checkpoint planner bug: log not compacted, data is safe");
                }
                self.stuck = self.store.committed();
            }
            Err(e) => return Err(e),
        }
        release_freed();
        self.store.commit()
    }

    pub fn alloc_ino(&mut self) -> Ino {
        let ino = self.next_ino;
        self.next_ino += 1;
        ino
    }

    fn orphan(&self, vol: Vol, ino: Ino) -> bool {
        ino != ROOT && (self.node(vol, ino)).is_some_and(|node| node.links.is_empty())
    }

    fn reap_if_orphan(&mut self, vol: Vol, ino: Ino) {
        if self.orphan(vol, ino) {
            // failure: next mount reaps
            let _ = self.edit(vol, Edit::Reap { ino });
        }
    }

    /// sealed parent has no orphans: all are among changed nodes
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

/// recovery and checkpoint drop a whole log: give memory back
fn release_freed() {
    // SAFETY: releases only free pages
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
