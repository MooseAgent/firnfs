//! The store: its state, its invariant, and the operations that change the
//! volumes without committing.

#[cfg(verus_keep_ghost)]
use super::crash::*;
use super::error::StoreError;
use super::image::Image;
use super::layout::Layout;
#[cfg(verus_keep_ghost)]
use super::recovered::*;
#[cfg(verus_keep_ghost)]
use crate::disk::DiskView;
use crate::disk::{Crashed, Disk, Done, Extent, IoError, Pending};
use crate::hash::Hasher;
#[cfg(verus_keep_ghost)]
use crate::model::{apply, file_at, init, lends, lookup, read, replay, tree_of};
use crate::model::{Edit, Error, Ino, Op, Space, Vol, BLOCK, FILE_MAX};
#[cfg(verus_keep_ghost)]
use crate::model::{Link, SpecOp};
#[cfg(verus_keep_ghost)]
use crate::stored::{extent, resolve, resolve_all};
use crate::stored::{SpecStoredOp, StoredOp};
use crate::tree::{ReadError, Volumes};
#[cfg(verus_keep_ghost)]
use crate::wire::{all_encodable, dec_log, enc_log};
use crate::wire::{op_len, put_op, Head, WRITE_LEN};
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::set_lib::set_int_range;
use vstd::slice::slice_subrange;

verus! {

/// Whether `op` carries file data. Such an operation goes through
/// `write_run`, which puts the data on the device first.
pub open spec fn writes(op: SpecStoredOp) -> bool {
    op matches Op::Edit { edit, .. } && edit is Write
}

/// A flush the store has begun. Wait for it without holding the store.
pub struct Ticket {
    pub serial: u64,
    pub pending: Pending,
    /// Operations pending when the ticket was made were left out of its
    /// batch. The next seal after this one is settled takes them.
    pub partial: bool,
}

/// What `Ticket::wait` returns, to hand back to the store.
pub struct Flushed {
    pub serial: u64,
    pub done: Result<Done, IoError>,
}

impl Ticket {
    pub fn wait(self) -> Flushed {
        Flushed { serial: self.serial, done: self.pending.wait() }
    }
}

pub struct Store<D: Disk> {
    pub(super) disk: D,
    pub(super) image: Image,
    pub(super) layout: Layout,
    /// The newest durable head, and the slot it is in.
    pub(super) head: Head,
    pub(super) slot: u64,
    /// Has been fed the committed log.
    pub(super) log: Hasher,
    /// Whether a batch is in flight. If so, `next` is its head, written to
    /// the other slot, and `next_log` has been fed the log with the batch.
    pub(super) flying: bool,
    pub(super) next: Head,
    pub(super) next_log: Hasher,
    /// Whether a ticket is out, and its serial. A ticket with another
    /// serial is stale: the store finished that flush some other way.
    pub(super) waiting: bool,
    pub(super) serial: u64,
    /// Encoded pending operations, in three runs. `held`: those whose
    /// data is on stable storage. `wait`: those whose data the flush in
    /// progress covers. `pend`: the rest.
    pub(super) held: Vec<u8>,
    pub(super) wait: Vec<u8>,
    pub(super) pend: Vec<u8>,
    /// While `hashing`, `data` has been fed the data the operations in
    /// `pend` wrote, and may be fed `spare` bytes more. A head can commit
    /// those with a digest. Without it they wait for a flush.
    pub(super) hashing: bool,
    pub(super) spare: u64,
    pub(super) budget: u64,
    pub(super) data: Hasher,
    /// Set by the first I/O error. Nothing touches the device afterwards.
    pub(super) failed: bool,
    /// The durable history is `base`, then `last`, the batch `head`
    /// committed.
    #[allow(dead_code)]
    pub(super) base: Ghost<Seq<SpecStoredOp>>,
    #[allow(dead_code)]
    pub(super) last: Ghost<Seq<SpecStoredOp>>,
    /// The batch in flight: `mid`, whose data was on stable storage before
    /// its head was written, then `tip`, whose data the head vouches for.
    #[allow(dead_code)]
    pub(super) mid: Ghost<Seq<SpecStoredOp>>,
    #[allow(dead_code)]
    pub(super) tip: Ghost<Seq<SpecStoredOp>>,
    /// What `held`, `wait` and `pend` encode.
    #[allow(dead_code)]
    pub(super) held_ops: Ghost<Seq<SpecStoredOp>>,
    #[allow(dead_code)]
    pub(super) wait_ops: Ghost<Seq<SpecStoredOp>>,
    #[allow(dead_code)]
    pub(super) pend_ops: Ghost<Seq<SpecStoredOp>>,
}

/// Data a commit will hash to avoid a second flush, per batch. Hashing
/// costs time per byte and a flush costs time per commit. This is about
/// what one core hashes in the time of a device round trip.
pub const HASH_BUDGET: u64 = 128 * 1024;

impl<D: Disk> View for Store<D> {
    type V = Space;

    open(super) spec fn view(&self) -> Space {
        self.image.space(self.disk.model().body)
    }
}

impl<D: Disk> Store<D> {
    /// Operations a crash cannot lose.
    pub open(super) spec fn durable(&self) -> Seq<SpecOp> {
        resolve_all(self.base@ + self.last@, self.disk.model().body)
    }

    /// Operations on their way to the device. A crash keeps all of them or
    /// none.
    pub open(super) spec fn flushing(&self) -> Seq<SpecOp> {
        resolve_all(self.batch(), self.disk.model().body)
    }

    /// Operations applied in memory and not yet on their way.
    pub open(super) spec fn pending(&self) -> Seq<SpecOp> {
        resolve_all(self.queue(), self.disk.model().body)
    }

    pub open(super) spec fn failed(&self) -> bool {
        self.failed
    }

    /// Pending operations whose data is already on stable storage, so a
    /// commit can take them without a digest.
    pub open(super) spec fn carried(&self) -> Seq<SpecOp> {
        resolve_all(self.held_ops@, self.disk.model().body)
    }

    /// Nothing is in flight and no flush is in progress.
    pub open(super) spec fn idle(&self) -> bool {
        !self.flying && !self.waiting
    }

    /// The next seal takes every pending operation.
    pub open(super) spec fn ripe(&self) -> bool {
        self.hashing
    }

    pub open(super) spec fn device(&self) -> DiskView {
        self.disk.model()
    }

    pub(super) open spec fn kept(&self) -> Seq<SpecStoredOp> {
        self.base@ + self.last@
    }

    /// The batch in flight.
    pub(super) open spec fn batch(&self) -> Seq<SpecStoredOp> {
        self.mid@ + self.tip@
    }

    /// The pending operations.
    pub(super) open spec fn queue(&self) -> Seq<SpecStoredOp> {
        self.held_ops@ + self.wait_ops@ + self.pend_ops@
    }

    pub(super) open spec fn all(&self) -> Seq<SpecStoredOp> {
        self.kept() + self.batch() + self.queue()
    }

    /// End of the log once the batch in flight is counted.
    pub(super) open spec fn reach(&self) -> u64 {
        if self.flying {
            self.next.len
        } else {
            self.head.len
        }
    }

    /// Nothing written since the flush began touches the log or the data
    /// of the batch in flight, so the flush covers both.
    pub(super) open spec fn clear(late: Set<int>, layout: Layout, flushing: Seq<SpecStoredOp>) -> bool {
        &&& forall|a: int| #[trigger] late.contains(a) ==> a >= layout.data_at
        &&& forall|i: int|
            0 <= i < flushing.len() ==> late.disjoint(
                set_int_range(
                    extent(#[trigger] flushing[i]).addr as int,
                    extent(flushing[i]).addr + extent(flushing[i]).len,
                ),
            )
    }

    pub open(super) spec fn inv(&self) -> bool {
        self.failed || self.inv_on(self.disk.model())
    }

    /// The invariant, were the device in state `d`.
    pub(super) open spec fn inv_on(&self, d: DiskView) -> bool {
        &&& self.layout == Layout::of(d.body.len())
        &&& self.image.layout() == self.layout
        &&& self.layout.data_at == 2 * self.layout.room
        &&& self.image.inv(self.all(), d.body)
        &&& settled(d, self.slot, self.head, self.base@, self.last@)
        &&& self.head.seq < u64::MAX
        &&& self.log.fed() == log_in(d.body, self.head.half, self.head.len)
        &&& dec_log(log_in(d.body, self.head.half, self.head.len)) == Some(self.kept())
        &&& self.reach() + self.held@.len() + self.wait@.len() + self.pend@.len() <= self.layout.room
        &&& self.held@ == enc_log(self.held_ops@)
        &&& self.wait@ == enc_log(self.wait_ops@)
        &&& self.pend@ == enc_log(self.pend_ops@)
        &&& all_encodable(self.held_ops@)
        &&& all_encodable(self.wait_ops@)
        &&& all_encodable(self.pend_ops@)
        &&& held(d, self.held_ops@)
        &&& self.hashing ==> self.data.fed() == batch_data(self.pend_ops@, d.body)
        &&& self.waiting == d.late is Some
        &&& match d.late {
            Some(late) => Self::clear(late, self.layout, self.tip@) && Self::clear(late, self.layout, self.wait_ops@),
            None => self.wait_ops@.len() == 0,
        }
        &&& if self.flying {
            &&& proposed(d, self.slot, self.head, self.next, self.kept() + self.mid@, self.tip@)
            &&& self.next.seq == self.head.seq + 1
            &&& self.next.seq < u64::MAX
            &&& self.next.half == self.head.half
            &&& self.head.len <= self.next.safe
            &&& self.next_log.fed() == log_in(d.body, self.head.half, self.next.len)
        } else {
            &&& self.mid@.len() == 0
            &&& self.tip@.len() == 0
            &&& d.head[1 - self.slot] == d.stable_head[1 - self.slot]
            &&& older(d.head[1 - self.slot], self.head)
        }
    }

    /// What a crash from device state `d` recovers, given `inv_on(d)`.
    pub(super) proof fn crash_on(&self, d: DiskView, c: Crashed)
        requires
            self.inv_on(d),
            d.may_crash_to(c),
        ensures
            recovered(c) == Some(resolve_all(self.kept(), d.body)) || recovered(c) == Some(
                resolve_all(self.kept() + self.batch(), d.body),
            ),
    {
        let flight = if self.flying {
            Some((self.next, self.kept() + self.mid@, self.tip@))
        } else {
            None
        };
        crash_keeps_or_takes(d, c, self.slot, self.head, self.base@, self.last@, flight);
        assert(self.kept() + self.mid@ + self.tip@ =~= self.kept() + self.batch());
        assert(self.kept() + self.batch() =~= self.kept() + self.mid@ + self.tip@);
    }

    /// Between calls, every crash recovers the durable history, alone or
    /// with the whole batch in flight.
    pub proof fn crash_recovers_durable(&self, c: Crashed)
        requires
            self.inv(),
            !self.failed(),
            self.device().may_crash_to(c),
        ensures
            recovered(c) == Some(self.durable()) || recovered(c) == Some(self.durable() + self.flushing()),
    {
        let d = self.disk.model();
        self.crash_on(d, c);
        assert(resolve_all(self.kept() + self.batch(), d.body) =~= self.durable() + self.flushing());
    }

    pub proof fn view_is_replay(&self)
        requires
            self.inv(),
            !self.failed(),
        ensures
            replay(self.durable() + self.flushing() + self.pending()) == Some(self@),
    {
        let body = self.disk.model().body;
        self.image.space_is_replay(self.all(), body);
        assert(resolve_all(self.all(), body) =~= self.durable() + self.flushing() + self.pending());
    }

    /// Applies `op` in memory and queues it for the next commit. The device
    /// is not touched. Writes carry data and go through `write_run`.
    pub fn mutate(&mut self, op: &StoredOp) -> (done: Result<(), StoreError>)
        requires
            old(self).inv(),
        ensures
            final(self).inv(),
            final(self).failed() == old(self).failed(),
            final(self).device() == old(self).device(),
            final(self).durable() == old(self).durable(),
            final(self).flushing() == old(self).flushing(),
            match done {
                Ok(()) => {
                    &&& !final(self).failed()
                    &&& !writes(op@)
                    &&& apply(old(self)@, resolve(op@, Seq::empty())) == Ok::<Space, Error>(final(self)@)
                    &&& final(self).pending() == old(self).pending().push(resolve(op@, Seq::empty()))
                },
                Err(e) => {
                    &&& final(self)@ == old(self)@
                    &&& final(self).pending() == old(self).pending()
                    &&& !writes(op@) ==> (e matches StoreError::Fs(e) ==> apply(
                        old(self)@,
                        resolve(op@, Seq::empty()),
                    ) == Err::<Space, Error>(e))
                },
            },
    {
        if self.failed {
            return Err(StoreError::Io);
        }
        if let Op::Edit { edit: Edit::Write { .. }, .. } = op {
            return Err(StoreError::Fs(Error::Invalid));
        }
        let ghost body = self.disk.model().body;
        let none: Vec<u8> = Vec::new();
        assert(extent(op@).of(body) =~= none@);
        assert(resolve(op@, body) == resolve(op@, Seq::empty()));
        self.record(op, none.as_slice())
    }

    /// Applies `op` in memory and queues it for the next commit. `chunk`
    /// is the data it refers to, already on the device: empty for all but
    /// a write.
    pub(super) fn record(&mut self, op: &StoredOp, chunk: &[u8]) -> (done: Result<(), StoreError>)
        requires
            old(self).inv(),
            !old(self).failed,
            chunk@ == extent(op@).of(old(self).disk.model().body),
        ensures
            final(self).inv(),
            !final(self).failed,
            final(self).device() == old(self).device(),
            final(self).durable() == old(self).durable(),
            final(self).flushing() == old(self).flushing(),
            match done {
                Ok(()) => {
                    let did = resolve(op@, old(self).disk.model().body);
                    &&& apply(old(self)@, did) == Ok::<Space, Error>(final(self)@)
                    &&& final(self).pending() == old(self).pending().push(did)
                },
                Err(e) => {
                    &&& final(self)@ == old(self)@
                    &&& final(self).pending() == old(self).pending()
                    &&& e matches StoreError::Fs(e) ==> apply(
                        old(self)@,
                        resolve(op@, old(self).disk.model().body),
                    ) == Err::<Space, Error>(e)
                },
            },
    {
        let reach = if self.flying {
            self.next.len
        } else {
            self.head.len
        };
        let free = self.layout.room - reach - self.held.len() as u64 - self.wait.len() as u64 - self.pend.len() as u64;
        match op_len(op) {
            Some(len) if len as u64 <= free => {},
            _ => return Err(StoreError::NoSpace),
        }
        let ghost body = self.disk.model().body;
        let ghost ops = self.all();
        self.image.absorb(op, Ghost(ops), Ghost(body))?;
        put_op(&mut self.pend, op);
        if !chunk.is_empty() {
            if self.hashing && chunk.len() as u64 <= self.spare {
                self.data.feed(chunk);
                self.spare -= chunk.len() as u64;
            } else {
                self.hashing = false;
            }
        }
        proof {
            let (queue, fresh) = (self.queue(), self.pend_ops@);
            self.pend_ops@ = fresh.push(op@);
            assert(fresh.push(op@).drop_last() =~= fresh);
            assert(self.queue() =~= queue.push(op@));
            assert(self.all() =~= ops.push(op@));
            assert(resolve_all(queue.push(op@), body) =~= resolve_all(queue, body).push(resolve(op@, body)));
            assert(batch_data(fresh, body) + chunk@ =~= batch_data(fresh.push(op@), body));
            assert(chunk@.len() == 0 ==> batch_data(fresh, body) + chunk@ =~= batch_data(fresh, body));
        }
        Ok(())
    }

    /// Writes the start of `data` at `off` into one run of free blocks and
    /// queues the operation. Returns how many bytes it took; the caller
    /// repeats for the rest. Only free blocks are written, so a crash
    /// recovers the durable history, alone or with the batch in flight,
    /// whatever happens here.
    pub fn write_run_within(
        &mut self,
        vol: Vol,
        ino: Ino,
        off: u64,
        data: &[u8],
        mtime: u64,
        Ghost(allowed): Ghost<spec_fn(Crashed) -> bool>,
    ) -> (done: Result<usize, StoreError>)
        requires
            old(self).inv(),
            data.len() > 0,
            forall|c: Crashed|
                (recovered(c) == Some(old(self).durable()) || recovered(c) == Some(
                    old(self).durable() + old(self).flushing(),
                )) ==> #[trigger] allowed(c),
        ensures
            final(self).inv(),
            !final(self).failed() ==> final(self).durable() == old(self).durable() && final(self).flushing()
                == old(self).flushing(),
            match done {
                Ok(n) => {
                    let op = Op::Edit { vol, edit: Edit::Write { ino, off, data: data@.take(n as int), mtime } };
                    &&& !final(self).failed()
                    &&& 0 < n <= data.len()
                    &&& apply(old(self)@, op) == Ok::<Space, Error>(final(self)@)
                    &&& final(self).pending() == old(self).pending().push(op)
                },
                Err(_) => final(self).failed() || (final(self)@ == old(self)@ && final(self).pending() == old(
                    self,
                ).pending()),
            },
    {
        if self.failed {
            return Err(StoreError::Io);
        }
        if data.len() as u64 > FILE_MAX {
            return Err(StoreError::Fs(Error::TooBig));
        }
        let run = self.place(data, Ghost(allowed))?;
        let n = run.len as usize;
        let op = Op::Edit { vol, edit: Edit::Write { ino, off, data: run, mtime } };
        self.record(&op, slice_subrange(data, 0, n))?;
        Ok(n)
    }

    /// Writes the start of `data` into one run of free blocks and returns
    /// where it went. No operation refers to the run yet, so the volumes and
    /// every history read as before.
    pub(super) fn place(&mut self, data: &[u8], Ghost(allowed): Ghost<spec_fn(Crashed) -> bool>) -> (run: Result<
        Extent,
        StoreError,
    >)
        requires
            old(self).inv(),
            !old(self).failed,
            0 < data.len() <= FILE_MAX,
            forall|c: Crashed|
                (recovered(c) == Some(old(self).durable()) || recovered(c) == Some(
                    old(self).durable() + old(self).flushing(),
                )) ==> #[trigger] allowed(c),
        ensures
            final(self).inv(),
            !final(self).failed() ==> final(self)@ == old(self)@ && final(self).durable() == old(self).durable()
                && final(self).flushing() == old(self).flushing() && final(self).pending() == old(self).pending(),
            match run {
                Ok(run) => {
                    &&& !final(self).failed()
                    &&& 0 < run.len <= data.len()
                    &&& run.of(final(self).disk.model().body) == data@.take(run.len as int)
                },
                Err(_) => true,
            },
    {
        let reach = if self.flying {
            self.next.len
        } else {
            self.head.len
        };
        let free = self.layout.room - reach - self.held.len() as u64 - self.wait.len() as u64 - self.pend.len() as u64;
        if free < WRITE_LEN as u64 {
            return Err(StoreError::NoSpace);
        }
        let ghost idle = self.disk.model();
        let ghost ops = self.all();
        let ghost before = self.image;
        let want = (data.len() as u64 + BLOCK - 1) / BLOCK;
        let Some(run) = self.image.take(want, Ghost(ops), Ghost(idle.body)) else {
            return Err(StoreError::NoSpace);
        };
        let n = if data.len() as u64 <= run.len {
            data.len()
        } else {
            run.len as usize
        };
        let chunk = slice_subrange(data, 0, n);
        let ghost written = idle.write(run.addr as int, chunk@);
        proof {
            self.image.space_is_replay(ops, idle.body);
            assert(self.image.marked(run.addr as int));
            self.data_write_keeps_inv(before, run.addr as int, chunk@);
            self.crash_allowed(written, allowed);
        }
        if self.disk.write(run.addr, chunk, Ghost(allowed)).is_err() {
            self.failed = true;
            return Err(StoreError::Io);
        }
        let run = Extent { addr: run.addr, len: n as u64 };
        assert(run.of(written.body) =~= data@.take(n as int));
        Ok(run)
    }

    pub fn read(&self, vol: Vol, ino: Ino, off: u64, len: usize) -> (data: Result<Vec<u8>, StoreError>)
        requires
            self.inv(),
        ensures
            match (data, tree_of(self@, vol)) {
                (Ok(data), Ok(tree)) => read(tree, ino, off as nat, len as nat) == Ok::<Seq<u8>, Error>(data@),
                (Ok(_), Err(_)) => false,
                (Err(StoreError::Fs(e)), Ok(tree)) => !self.failed() ==> read(tree, ino, off as nat, len as nat)
                    == Err::<Seq<u8>, Error>(e),
                (Err(StoreError::Fs(e)), Err(gone)) => !self.failed() ==> e == gone,
                (Err(_), _) => true,
            },
    {
        if self.failed {
            return Err(StoreError::Io);
        }
        match self.image.read(&self.disk, vol, ino, off, len, Ghost(self.all())) {
            Ok(data) => Ok(data),
            Err(ReadError::Fs(e)) => Err(StoreError::Fs(e)),
            Err(ReadError::Io) => Err(StoreError::Io),
        }
    }

    pub fn lookup(&self, vol: Vol, dir: Ino, name: &[u8]) -> (found: Result<Ino, StoreError>)
        requires
            self.inv(),
        ensures
            !self.failed() ==> match (found, tree_of(self@, vol)) {
                (Ok(ino), Ok(tree)) => lookup(tree, Link { dir, name: name@ }) == Ok::<Ino, Error>(ino),
                (Err(StoreError::Fs(e)), Ok(tree)) => lookup(tree, Link { dir, name: name@ }) == Err::<Ino, Error>(e),
                (Err(StoreError::Fs(e)), Err(gone)) => e == gone,
                _ => false,
            },
    {
        if self.failed {
            return Err(StoreError::Io);
        }
        match self.image.lookup(vol, dir, name, Ghost(self.all()), Ghost(self.disk.model().body)) {
            Ok(ino) => Ok(ino),
            Err(e) => Err(StoreError::Fs(e)),
        }
    }

    /// Whether a file lends an identity to whoever runs it.
    pub fn lends(&self, vol: Vol, ino: Ino) -> (yes: Result<bool, StoreError>)
        requires
            self.inv(),
        ensures
            yes matches Ok(yes) ==> yes == lends(self@, vol, ino),
    {
        if self.failed {
            return Err(StoreError::Io);
        }
        Ok(self.image.lends(vol, ino, Ghost(self.all()), Ghost(self.disk.model().body)))
    }

    /// The size of a file.
    pub fn size(&self, vol: Vol, ino: Ino) -> (size: Result<u64, StoreError>)
        requires
            self.inv(),
        ensures
            match size {
                Ok(size) => !self.failed() && (tree_of(self@, vol) matches Ok(tree) && file_at(tree, ino) is Ok
                    && size == tree[ino].data().len()),
                Err(StoreError::Fs(e)) => !self.failed() && match tree_of(self@, vol) {
                    Ok(tree) => file_at(tree, ino) == Err::<(), Error>(e),
                    Err(gone) => e == gone,
                },
                Err(_) => true,
            },
    {
        if self.failed {
            return Err(StoreError::Io);
        }
        match self.image.size(vol, ino, Ghost(self.all()), Ghost(self.disk.model().body)) {
            Ok(size) => Ok(size),
            Err(e) => Err(StoreError::Fs(e)),
        }
    }

    /// Bytes of log on the device.
    pub fn committed(&self) -> u64 {
        self.head.len
    }

    /// Sets how much data a batch hashes before its writes wait for a
    /// flush. See `HASH_BUDGET`.
    pub fn set_hash_budget(&mut self, bytes: u64)
        requires
            old(self).inv(),
        ensures
            final(self).inv(),
            final(self)@ == old(self)@,
    {
        self.budget = bytes;
    }

    pub fn data_blocks(&self) -> u64 {
        self.layout.blocks
    }

    pub fn free_blocks(&self) -> u64 {
        self.image.free_blocks()
    }

    pub fn vols(&self) -> &Volumes {
        self.image.vols()
    }

    pub(super) fn log_at(&self, half: u64) -> (at: u64)
        requires
            self.inv(),
            !self.failed,
            half <= 1,
        ensures
            at == self.layout.log_at(half),
            at + self.layout.room <= self.layout.data_at <= self.disk.model().body.len(),
    {
        proof {
            self.image.space_is_replay(self.all(), self.disk.model().body);
        }
        if half == 0 {
            0
        } else {
            self.layout.room
        }
    }

    pub fn format(disk: D) -> (store: Result<Store<D>, StoreError>)
        ensures
            store matches Ok(store) ==> {
                &&& store.inv()
                &&& !store.failed()
                &&& store.durable() == Seq::<SpecOp>::empty()
                &&& store.pending() == Seq::<SpecOp>::empty()
                &&& store@ == init()
            },
    {
        Self::format_within(disk, Ghost(|c: Crashed| true))
    }

    /// `recover_within` under the tightest contract.
    pub fn recover(disk: D) -> (store: Result<Store<D>, StoreError>)
        ensures
            store matches Ok(store) ==> {
                &&& store.inv()
                &&& !store.failed()
                &&& recovered(Crashed { head: disk.model().head, body: disk.model().body }) == Some(
                    store.durable(),
                )
                &&& store.pending() == Seq::<SpecOp>::empty()
            },
    {
        let ghost found = recovered(Crashed { head: disk.model().head, body: disk.model().body });
        Self::recover_within(disk, Ghost(|c: Crashed| recovered(c) == found))
    }

    /// `write_run_within` under the tightest contract.
    pub fn write_run(&mut self, vol: Vol, ino: Ino, off: u64, data: &[u8], mtime: u64) -> (done: Result<usize, StoreError>)
        requires
            old(self).inv(),
            data.len() > 0,
        ensures
            final(self).inv(),
    {
        let ghost (durable, flushing) = (self.durable(), self.flushing());
        self.write_run_within(
            vol,
            ino,
            off,
            data,
            mtime,
            Ghost(|c: Crashed| recovered(c) == Some(durable) || recovered(c) == Some(durable + flushing)),
        )
    }

    /// `seal_within` under the tightest contract.
    pub fn seal(&mut self) -> (ticket: Result<Option<Ticket>, StoreError>)
        requires
            old(self).inv(),
        ensures
            final(self).inv(),
    {
        let ghost (durable, flushing) = (self.durable(), self.flushing());
        let ghost (carried, pending) = (self.carried(), self.pending());
        self.seal_within(
            Ghost(
                |c: Crashed|
                    recovered(c) == Some(durable) || recovered(c) == Some(durable + flushing) || recovered(c)
                        == Some(durable + flushing + carried) || recovered(c) == Some(durable + flushing + pending),
            ),
        )
    }

    /// `commit_within` under the tightest contract.
    pub fn commit(&mut self) -> (done: Result<(), StoreError>)
        requires
            old(self).inv(),
        ensures
            final(self).inv(),
            done is Ok ==> !final(self).failed() && final(self)@ == old(self)@ && final(self).durable() == old(
                self,
            ).durable() + old(self).flushing() + old(self).pending() && final(self).pending() == Seq::<
                SpecOp,
            >::empty(),
    {
        let ghost (durable, flushing) = (self.durable(), self.flushing());
        let ghost (carried, pending) = (self.carried(), self.pending());
        self.commit_within(
            Ghost(
                |c: Crashed|
                    recovered(c) == Some(durable) || recovered(c) == Some(durable + flushing) || recovered(c)
                        == Some(durable + flushing + carried) || recovered(c) == Some(durable + flushing + pending),
            ),
        )
    }

    /// `checkpoint_within` under the tightest contract.
    pub fn checkpoint(&mut self) -> (done: Result<(), StoreError>)
        requires
            old(self).inv(),
        ensures
            final(self).inv(),
            done is Ok ==> !final(self).failed() && final(self)@ == old(self)@ && replay(final(self).durable())
                == Some(final(self)@) && final(self).pending() == Seq::<SpecOp>::empty(),
    {
        let ghost (durable, flushing) = (self.durable(), self.flushing());
        let ghost tree = self@;
        self.checkpoint_within(
            Ghost(
                |c: Crashed|
                    recovered(c) == Some(durable) || recovered(c) == Some(durable + flushing) || (recovered(c) matches Some(
                        history,
                    ) && replay(history) == Some(tree)),
            ),
        )
    }
}

} // verus!
