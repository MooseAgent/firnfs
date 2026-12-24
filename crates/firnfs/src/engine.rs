//! store behind one lock, plus inode, volume and kernel bookkeeping

pub mod check;
mod compact;
mod pace;
mod turns;
mod upkeep;

use crate::attr::errno;
use crate::handles::{Handles, Key, Room};
use crate::log::say;
use crate::Failure;
use firn_core::disk::{image_offset, Fault, FileDisk, Reader};
use firn_core::model::{Edit, Error, Ino, Link, Op, Vol, BLOCK, ROOT};
use firn_core::store::{heal, Store, StoreError, REMOVAL_KEEPS};
use firn_core::stored::{StoredEdit, StoredOp};
use firn_core::tree::{Block, Body, File, Node, Volume};
use firn_fuse::{waited, Errno, Kernel, LATER};
use pace::Pace;
use std::collections::BTreeSet;
use std::io;
use std::ops::{ControlFlow, Range};
use std::sync::atomic::AtomicBool;
use std::sync::mpsc::{sync_channel, SyncSender};
use std::sync::{
    Arc, LockResult, Mutex, MutexGuard, OnceLock, RwLock, RwLockReadGuard, RwLockWriteGuard,
    TryLockError, TryLockResult,
};
use std::time::{Duration, Instant};
use turns::Turns;

#[derive(Clone, Copy, PartialEq, Eq, Default)]
pub enum Durability {
    /// fsync waits for the device
    #[default]
    Strict,
    /// fsync returns at once: crash loses one commit interval
    Relaxed,
}

pub struct Engine {
    state: RwLock<State>,
    /// taken under `state`: no kernel reference appears before reap
    handles: Mutex<Handles>,
    turns: Turns,
    durability: Durability,
    /// see `Engine::key`
    shared: bool,
    reader: Reader,
    pace: Arc<Pace>,
    epoch: Arc<Epoch>,
    /// wakes the compactor
    due: SyncSender<()>,
    /// last commit is being made: nothing long begins
    leaving: AtomicBool,
    kernel: OnceLock<Kernel>,
}

/// shared across a fetch. checkpoint takes it alone, under `state`
type Epoch = RwLock<()>;

pub struct State {
    store: Store<FileDisk>,
    next_ino: Ino,
    next_vol: Vol,
    /// since mount: kernel may still cache under these names
    dropped: BTreeSet<Vol>,
    /// log size when a checkpoint last found no room
    stuck: u64,
    /// blocks no file names any more: a checkpoint frees them
    released: u64,
    /// blocks `fallocate` was promised and no write has taken yet
    promised: u64,
    /// of them, what a write may take: promised to removed files, and
    /// nothing else moves
    lent: u64,
    /// nodes of volumes dropped since: it leaves their records out
    unlogged: u64,
    /// removed, and the kernel has not let go of them yet
    lingering: u64,
    /// the last of them
    removed: Instant,
    /// log bytes and `lingering`, and since when they are the same
    seen: ((u64, u64), Instant),
    /// checkpoints, and nanoseconds every request waited for them
    paused: [u64; 2],
    epoch: Arc<Epoch>,
}

/// what a server before this one gave out, and the kernel still knows
#[derive(Default)]
pub struct Given {
    pub next_ino: Ino,
    pub next_vol: Vol,
    pub dropped: Vec<Vol>,
    pub handles: Handles,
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

/// a removed file gives its blocks back once the kernel lets go of it.
/// longest wait of a change for that: a program may have it open for good
const PATIENCE: Duration = Duration::from_secs(5);
/// with nothing moving. removed long ago, it is open
const OPEN: Duration = Duration::from_millis(20);
/// a cached write gives up before the changes a program waits for: the
/// kernel sends a few at a time, and may say of a removed file only
/// after them that it is closed
const CACHED: Duration = Duration::from_millis(100);
const WAITED_FOR: Duration = Duration::from_secs(1);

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

/// says which file a damaged block is in, once for each block
fn told(vol: Vol, ino: Ino, error: StoreError) -> StoreError {
    static BEFORE: Mutex<BTreeSet<u64>> = Mutex::new(BTreeSet::new());
    if let StoreError::Damaged(at) = error {
        let mut before = BEFORE.lock().unwrap_or_else(|e| e.into_inner());
        if before.insert(at) {
            say(&format!(
                "volume {vol}, inode {ino}: the block at byte {} of the image is damaged, reads of it fail",
                image_offset(at)
            ));
        }
    }
    error
}

/// log a checkpoint may leave uncompacted, as bounds on a quarter of
/// a log half. every request waits for a checkpoint, and a mount only
/// replays what one left: about 12 ms per MiB
const SLACK: (u64, u64) = (1 << 20, 32 << 20);

/// the newest commit if the image has it, as it is or by the log's
/// second copy, else the one before
fn recovered(
    open: impl Fn() -> io::Result<FileDisk>,
) -> Result<(Store<FileDisk>, Reader), Failure> {
    let disk = open()?;
    let reader = disk.reader();
    match Store::recover_newest(disk) {
        Err(StoreError::Corrupt | StoreError::Io) => drop(reader),
        store => return Ok((store?, reader)),
    }
    let healed = heal(&mut open()?)?;
    if healed.log_bytes > 0 {
        say(&format!(
            "{} bytes of the metadata log were damaged on the image: put back from its second copy",
            healed.log_bytes
        ));
    }
    if healed.heads > 0 {
        say("a head block of the image could not be read, and is written anew");
    }
    let disk = open()?;
    let reader = disk.reader();
    let store = Store::recover(disk)?;
    if store.torn() {
        say("the newest commit is not whole on the image and is left out: usual after a power loss, a sign of damage otherwise");
    }
    Ok((store, reader))
}

impl Engine {
    pub fn open(
        open: impl Fn() -> io::Result<FileDisk>,
        durability: Durability,
        shared: bool,
        tuning: Tuning,
        given: Given,
    ) -> Result<Arc<Engine>, Failure> {
        let (mut store, reader) = recovered(open)?;
        let epoch = Arc::new(Epoch::default());
        release_freed();
        store.set_hash_budget(tuning.hash_budget);
        let next_ino = (store.vols().iter())
            .filter_map(|(_, volume)| volume.fs.nodes().last())
            .max()
            .unwrap_or(ROOT)
            .max(given.next_ino.saturating_sub(1))
            + 1;
        let next_vol = store
            .vols()
            .iter()
            .map(|(vol, _)| vol + 1)
            .max()
            .unwrap_or(1)
            .max(given.next_vol);
        let mut state = State {
            store,
            next_ino,
            next_vol,
            dropped: given.dropped.into_iter().collect(),
            stuck: 0,
            released: 0,
            promised: 0,
            lent: 0,
            unlogged: 0,
            lingering: 0,
            removed: Instant::now(),
            seen: ((0, 0), Instant::now()),
            paused: [0; 2],
            epoch: epoch.clone(),
        };
        let vols: Vec<(Vol, bool)> = (state.store.vols().iter())
            .map(|(vol, volume)| (vol, !volume.sealed))
            .collect();
        for (vol, _) in vols.iter().filter(|(_, open)| *open) {
            state.reap_orphans(*vol, &given.handles)?;
        }
        // log replays as found: checkpoint only when due
        if state.due() {
            state.checkpoint()?;
        }
        // replay marks every block the log names, let go of since or not
        let mut used = state.store.data_blocks() - state.store.free_blocks();
        for (vol, open) in vols {
            let (written, kept) = state.own_blocks(vol);
            used = used.saturating_sub(written);
            state.promised += if open { kept } else { 0 };
        }
        state.released = used;
        release_freed();
        let (due, wake) = sync_channel(1);
        let engine = Arc::new(Engine {
            state: RwLock::new(state),
            handles: Mutex::new(given.handles),
            turns: Turns::default(),
            durability,
            shared,
            reader,
            pace: Arc::default(),
            epoch,
            due,
            leaving: AtomicBool::new(false),
            kernel: OnceLock::new(),
        });
        engine.spawn_compactor(wake);
        engine.spawn_upkeep(tuning.commit_every);
        Ok(engine)
    }

    pub fn attach(&self, kernel: Kernel) {
        let _ = self.kernel.set(kernel);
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

    /// into `out`, as much as it holds. device read outside `state`:
    /// writers do not wait for it
    pub fn read(&self, vol: Vol, ino: Ino, off: u64, out: &mut [u8]) -> Result<usize, StoreError> {
        let state = self.view();
        let found = state.store.locate(vol, ino, off, out.len())?;
        // no checkpoint waits here: it would hold `state`
        let epoch = self.epoch.read();
        drop(state);
        let len = self.reader.fetch(&found, out);
        drop(epoch);
        len.map_err(|fault| match fault {
            Fault::Device => StoreError::Io,
            Fault::Damaged(at) => told(vol, ino, StoreError::Damaged(at)),
        })
    }

    /// what went wrong, in the device's words if it was the device
    pub fn cause(&self, e: &StoreError) -> String {
        match (e, self.reader.trouble()) {
            (StoreError::Io, Some(trouble)) => format!("{e}: {trouble}"),
            _ => e.to_string(),
        }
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
        } else if state.orphan(vol, ino) {
            state.lingering += 1;
            state.removed = Instant::now();
        }
    }

    /// a change refused for space comes again while removed files still
    /// have some, and something moves. `cached`: the file's kernel id, if
    /// no program waits for the change
    pub fn with_space<T>(
        &self,
        cached: Option<u64>,
        change: impl FnOnce(&mut State) -> Result<T, StoreError>,
    ) -> Result<T, Errno> {
        let mut state = self.lock();
        let done = change(&mut state);
        if matches!(done, Err(StoreError::NoSpace)) && state.lingering > 0 {
            // its writer is told of an error already
            let lost = |id| self.handles().refused(id, state.room()).is_some();
            let limit = match cached {
                Some(id) if lost(id) => Duration::ZERO,
                _ if state.removed.elapsed() > WAITED_FOR => OPEN,
                Some(_) => CACHED,
                None => WAITED_FOR,
            };
            let moves = state.still() < limit || self.pace.held_within(limit);
            if moves && waited() < PATIENCE {
                return Err(LATER);
            }
            // what it was in the way of may move now
            state.seen.1 = Instant::now();
            if !moves && cached.is_some() && state.lend() {
                return Err(LATER);
            }
        }
        done.map_err(errno)
    }

    /// before a write of `len`. false: not yet
    pub fn admits(&self, len: usize, before: usize) -> bool {
        self.pace.admits(len, before) || self.passes(len)
    }

    /// waits until it does, with no lock held
    pub fn admit(&self, len: usize) {
        if !self.admits(len, 0) {
            self.pace.admit(len);
        }
    }

    /// true: let in past the window. the kernel says that a removed file
    /// is closed after the cached writes it sent, and little room is left
    fn passes(&self, len: usize) -> bool {
        let state = self.view();
        let room = state.spare_blocks() * BLOCK as u64;
        let passes = state.lingering > 0 && room < self.pace.second();
        drop(state);
        if passes {
            self.pace.passes(len);
        }
        passes
    }

    pub fn fsync(&self) -> Result<(), StoreError> {
        match self.durability {
            Durability::Strict => self.commit(),
            Durability::Relaxed => Ok(()),
        }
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

    /// full may be garbage: checkpoint, retry. failed attempt changed
    /// nothing. every request waits: only if it gives something back
    fn retrying<T>(
        &mut self,
        mut attempt: impl FnMut(&mut Self) -> Result<T, StoreError>,
    ) -> Result<T, StoreError> {
        match attempt(self) {
            Err(StoreError::NoSpace) if self.released > 0 => {}
            Err(StoreError::LogFull) if self.grown() > self.store.log_room() / REMOVAL_KEEPS => {}
            done => return done,
        }
        self.checkpoint()?;
        attempt(self)
    }

    /// how long nothing was changed or given back
    fn still(&mut self) -> Duration {
        let now = (self.store.log_free(), self.lingering);
        if self.seen.0 != now {
            self.seen = (now, Instant::now());
        }
        self.seen.1.elapsed()
    }

    /// log bytes since it was last compact, and what a dropped volume's
    /// nodes take in it at least
    fn grown(&self) -> u64 {
        let used = self.store.log_room() - self.store.log_free();
        used.saturating_sub(self.store.compacted().max(self.stuck)) + 64 * self.unlogged
    }

    /// what a change to these of the file's blocks lets go: written
    /// ones and kept ones. a parent's stay
    fn letting_go(&self, vol: Vol, ino: Ino, blocks: Range<u64>) -> (u64, u64) {
        let file = |vol| match self.node(vol, ino).map(|node| &node.body) {
            Some(Body::File(file)) => Some(file),
            _ => None,
        };
        let Some(own) = file(vol) else {
            return (0, 0);
        };
        let empty = File::new();
        let below = (self.volume(vol)).and_then(|volume| file(volume.parent));
        let below = below.unwrap_or(&empty);
        let blocks = blocks.start as usize..blocks.end as usize;
        let mut gone = (0, 0);
        own.changed(below, blocks, |k, own| {
            if own.is_kept() {
                gone.1 += 1;
            } else if !own.is_hole() {
                // cut in the fork, or not
                gone.0 += (below.block(k).addr != own.addr) as u64;
            }
            ControlFlow::Continue(())
        });
        gone
    }

    fn gone(&mut self, (written, kept): (u64, u64)) {
        self.released += written;
        self.promised = self.promised.saturating_sub(kept);
    }

    /// blocks of the volume's own: written and kept
    fn own_blocks(&self, vol: Vol) -> (u64, u64) {
        let (mut written, mut kept) = (0, 0);
        let mut count = |_, block: &Block| {
            written += (block.len > 0) as u64;
            kept += block.is_kept() as u64;
            ControlFlow::Continue(())
        };
        for (_, was, now) in self.changes(vol) {
            match (was.map(|was| &was.body), now.map(|now| &now.body)) {
                (Some(Body::File(was)), Some(Body::File(file))) => {
                    file.changed(was, 0..usize::MAX, &mut count)
                }
                (_, Some(Body::File(file))) => file.each(0..usize::MAX, &mut count),
                _ => {}
            }
        }
        (written, kept)
    }

    /// what removed files were promised may go to writes. false: nothing
    /// that does not already
    fn lend(&mut self) -> bool {
        let mut promised = 0;
        for (vol, _) in self
            .store
            .vols()
            .iter()
            .filter(|(_, volume)| !volume.sealed)
        {
            for (_, _, node) in self.changes(vol) {
                match node.map(|node| (node.links.is_empty(), &node.body)) {
                    Some((true, Body::File(file))) => file.each(0..usize::MAX, |_, block| {
                        promised += block.is_kept() as u64;
                        ControlFlow::Continue(())
                    }),
                    _ => {}
                }
            }
        }
        let more = promised > self.lent;
        self.lent = promised;
        more
    }

    /// blocks a write can still get, by a checkpoint or without
    pub fn spare_blocks(&self) -> u64 {
        (self.store.free_blocks() + self.released).saturating_sub(self.promised)
    }

    /// of them, what only a write over a volume's own data may take:
    /// that never fails for space, and a checkpoint for space frees as
    /// many blocks as this
    pub fn kept_blocks(&self) -> u64 {
        (self.store.data_blocks() / 256).min(1 << 16)
    }

    pub fn room(&self) -> Room {
        (self.spare_blocks(), self.store.log_free())
    }

    /// nothing left for a file that owns no block yet
    pub fn full(&self) -> bool {
        self.spare_blocks() <= self.kept_blocks()
    }

    fn mutate(&mut self, op: StoredOp) -> Result<(), StoreError> {
        self.retrying(|state| state.store.mutate(&op))
    }

    pub fn edit(&mut self, vol: Vol, edit: StoredEdit) -> Result<(), StoreError> {
        let freed = match edit {
            Edit::Reap { ino } => self.letting_go(vol, ino, 0..u64::MAX),
            _ => (0, 0),
        };
        self.mutate(Op::Edit { vol, edit })?;
        self.gone(freed);
        Ok(())
    }

    pub fn read(&self, vol: Vol, ino: Ino, off: u64, len: usize) -> Result<Vec<u8>, StoreError> {
        (self.store.read(vol, ino, off, len)).map_err(|e| told(vol, ino, e))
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
        let end = off.saturating_add(data.len() as u64);
        let blocks = off / BLOCK..end.div_ceil(BLOCK);
        let taken = blocks.end - blocks.start;
        let freed = self.letting_go(vol, ino, blocks);
        let promised = self.promised.saturating_sub(self.lent);
        let spare = (self.store.free_blocks() + self.released).saturating_sub(promised);
        if freed.0 + freed.1 < taken && spare < taken + self.kept_blocks() {
            return Err(StoreError::NoSpace);
        }
        self.retrying(|state| state.store.pwrite(vol, ino, off, data, time, fsetid))
            .map_err(|e| told(vol, ino, e))?;
        self.gone(freed);
        Ok(())
    }

    pub fn truncate(
        &mut self,
        vol: Vol,
        ino: Ino,
        len: u64,
        time: u64,
        fsetid: bool,
    ) -> Result<(), StoreError> {
        let freed = self.letting_go(vol, ino, len.div_ceil(BLOCK)..u64::MAX);
        self.retrying(|state| state.store.truncate(vol, ino, len, time, fsetid))?;
        self.gone(freed);
        Ok(())
    }

    /// zeros from `from` to `to` or the end, as holes where whole blocks are
    pub fn punch(
        &mut self,
        vol: Vol,
        ino: Ino,
        (from, to): (u64, u64),
        time: u64,
        fsetid: bool,
    ) -> Result<(), StoreError> {
        let Some(Body::File(file)) = self.node(vol, ino).map(|node| &node.body) else {
            return Err(StoreError::Fs(Error::NotFound));
        };
        let edge = match to < file.len() {
            true => (to - to % BLOCK).max(from),
            false => to,
        };
        // the block `to` is in keeps what is after it
        if edge < to {
            let zeros = vec![0; (to - edge) as usize];
            self.write(vol, ino, edge, &zeros, time, fsetid)?;
        }
        if edge == from {
            return Ok(());
        }
        let freed = self.letting_go(vol, ino, from.div_ceil(BLOCK)..edge.div_ceil(BLOCK));
        self.retrying(|state| (state.store).punch(vol, ino, from, edge - from, time, fsetid))?;
        self.gone(freed);
        Ok(())
    }

    /// room for the holes in a range, up to `to` or the end. a write
    /// there does not fail for space, in this volume
    pub fn keep(
        &mut self,
        vol: Vol,
        ino: Ino,
        (from, to): (u64, u64),
        time: u64,
        fsetid: bool,
    ) -> Result<(), StoreError> {
        let Some(Body::File(file)) = self.node(vol, ino).map(|node| &node.body) else {
            return Err(StoreError::Fs(Error::NotFound));
        };
        let blocks = from / BLOCK..to.div_ceil(BLOCK);
        let taken = blocks.end - blocks.start;
        let mut held = 0;
        file.each(blocks.start as usize..blocks.end as usize, |_, _| {
            held += 1;
            ControlFlow::Continue(())
        });
        if taken > held && self.spare_blocks() < taken - held + self.kept_blocks() {
            return Err(StoreError::NoSpace);
        }
        // one that is as in the parent is not the volume's own
        let before = self.letting_go(vol, ino, blocks.clone()).1;
        self.retrying(|state| (state.store).reserve(vol, ino, from, to - from, time, fsetid))?;
        self.promised += self.letting_go(vol, ino, blocks).1 - before;
        Ok(())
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
        self.reap_orphans(vol, &Handles::default())?;
        // nobody writes there again
        let kept = match self.promised {
            0 => 0,
            _ => self.own_blocks(vol).1,
        };
        self.mutate(Op::Seal { vol })?;
        self.gone((0, kept));
        Ok(())
    }

    pub fn discard(&mut self, vol: Vol) -> Result<(), StoreError> {
        let (written, kept) = self.own_blocks(vol);
        let open = self.volume(vol).is_some_and(|volume| !volume.sealed);
        let nodes = self.changes(vol).count() as u64;
        self.mutate(Op::Drop { vol })?;
        self.gone((written, if open { kept } else { 0 }));
        self.unlogged += nodes;
        self.dropped.insert(vol);
        Ok(())
    }

    /// nodes that differ from the parent's. None: not there
    fn changes(&self, vol: Vol) -> impl Iterator<Item = (Ino, Option<&Node>, Option<&Node>)> + '_ {
        let pair = self
            .volume(vol)
            .and_then(|volume| Some((self.volume(volume.parent)?, volume)));
        pair.into_iter()
            .flat_map(|(parent, volume)| parent.fs.nodes().diff(volume.fs.nodes()))
    }

    /// changed since fork: nodes, blocks. time in the difference
    pub fn usage(&self, vol: Vol) -> Option<(u64, u64)> {
        self.volume(vol)?;
        let nodes = self.changes(vol).filter(|(_, _, now)| now.is_some());
        Some((nodes.count() as u64, self.own_blocks(vol).0))
    }

    /// log doubled since it was last compact, and then some, or is half
    /// way from there to full. or more blocks wait for a checkpoint than
    /// are free
    fn due(&self) -> bool {
        let compact = self.store.compacted().max(self.stuck);
        let room = self.store.log_room();
        let slack = (room / 4).clamp(SLACK.0, SLACK.1);
        let enough = (2 * compact + slack).min(compact + (room.saturating_sub(compact)) / 2);
        let blocks = self.store.free_blocks().max(self.store.data_blocks() / 64);
        self.store.committed() > enough || self.released > blocks
    }

    /// what every request waited for since `start`
    fn pause(&mut self, start: Instant) {
        self.paused[0] += 1;
        self.paused[1] += start.elapsed().as_nanos() as u64;
    }

    /// here and now. no room, or a plan that did not replay: log stays
    fn checkpoint(&mut self) -> Result<(), StoreError> {
        let start = Instant::now();
        let done = {
            let _alone = self.epoch.write();
            self.store.checkpoint()
        };
        match done {
            Ok(()) => (self.released, self.unlogged) = (0, 0),
            Err(e @ (StoreError::LogFull | StoreError::BadPlan)) => self.uncompacted(e),
            Err(e) => return Err(e),
        }
        release_freed();
        let done = self.store.commit();
        self.pause(start);
        done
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
            self.lingering = self.lingering.saturating_sub(1);
            self.lent = 0;
        }
    }

    /// but for those `held`. sealed parent has no orphans: all are among
    /// changed nodes
    fn reap_orphans(&mut self, vol: Vol, held: &Handles) -> Result<(), StoreError> {
        let (open, orphans): (Vec<Ino>, Vec<Ino>) = (self.changes(vol))
            .filter(|(ino, _, node)| *ino != ROOT && node.is_some_and(|node| node.links.is_empty()))
            .map(|(ino, _, _)| ino)
            .partition(|ino| held.holds(Key::Node { vol, ino: *ino }));
        self.lingering += open.len() as u64;
        orphans
            .into_iter()
            .try_for_each(|ino| self.edit(vol, Edit::Reap { ino }))
    }

    /// see `Given`
    pub fn given(&self) -> (Ino, Vol, Vec<Vol>) {
        let dropped = self.dropped.iter().copied().collect();
        (self.next_ino, self.next_vol, dropped)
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
