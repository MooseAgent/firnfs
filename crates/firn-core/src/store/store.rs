//! state, invariant, uncommitted changes

#[cfg(verus_keep_ghost)]
use super::crash::*;
use super::error::StoreError;
use super::image::Image;
use super::layout::Layout;
#[cfg(verus_keep_ghost)]
use super::recovered::*;
#[cfg(verus_keep_ghost)]
use crate::disk::DiskView;
use crate::disk::{Crashed, Disk, Extent, IoError, Pending};
use crate::hash::Hasher;
#[cfg(verus_keep_ghost)]
use crate::model::FILE_MAX;
#[cfg(verus_keep_ghost)]
use crate::model::{apply, file_at, init, lends, lookup, open_at, read, replay, tree_of};
use crate::model::{Edit, Error, Ino, Op, Space, Vol, BLOCK};
#[cfg(verus_keep_ghost)]
use crate::model::{Link, SpecOp};
#[cfg(verus_keep_ghost)]
use crate::stored::{extent, resolve, resolve_all};
use crate::stored::{SpecStoredOp, StoredOp};
use crate::tree::{ReadError, Volumes};
#[cfg(verus_keep_ghost)]
use crate::wire::{all_encodable, dec_log, enc_log, enc_op};
use crate::wire::{op_len, put_op, Head, WRITE_LEN};
use std::sync::atomic::{AtomicU64, Ordering};
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::set_lib::set_int_range;
use vstd::slice::slice_subrange;

verus! {

/// writes go through `pwrite`: data on device first
pub open spec fn writes(op: SpecStoredOp) -> bool {
    op matches Op::Edit { edit, .. } && edit is Write
}

/// wait without holding the store.
/// names its store and flush: settles no other
pub struct Ticket {
    pub(super) store: u64,
    pub(super) serial: u64,
    pub(super) pending: Pending,
    pub(super) partial: bool,
}

/// only `Ticket::wait` makes one
pub struct Flushed {
    pub(super) store: u64,
    pub(super) serial: u64,
    pub(super) done: Result<(), IoError>,
}

impl Ticket {
    /// pending ops left out. next seal takes them
    pub fn partial(&self) -> bool {
        self.partial
    }

    pub fn wait(self) -> Flushed {
        Flushed { store: self.store, serial: self.serial, done: self.pending.wait() }
    }
}

/// unique in this process
#[verifier::external_body]
pub(super) fn fresh_id() -> u64 {
    static NEXT: AtomicU64 = AtomicU64::new(0);
    NEXT.fetch_add(1, Ordering::Relaxed)
}

pub struct Store<D: Disk> {
    pub(super) disk: D,
    pub(super) image: Image,
    pub(super) layout: Layout,
    /// newest durable head, and its slot
    pub(super) head: Head,
    pub(super) slot: u64,
    /// fed the committed log
    pub(super) log: Hasher,
    /// batch in flight. `next`: its head, in other slot
    pub(super) flying: bool,
    pub(super) next: Head,
    pub(super) next_log: Hasher,
    /// ticket out, and its serial. other serial or store: stale
    pub(super) waiting: bool,
    pub(super) serial: u64,
    pub(super) id: u64,
    /// encoded pending ops. `held`: data stable.
    /// `wait`: data covered by flush in progress. `pend`: rest
    pub(super) held: Vec<u8>,
    pub(super) wait: Vec<u8>,
    pub(super) pend: Vec<u8>,
    /// `data` fed what `pend` wrote. `spare`: bytes it may still take.
    /// digest lets a head commit them without a flush
    pub(super) hashing: bool,
    pub(super) spare: u64,
    pub(super) budget: u64,
    pub(super) data: Hasher,
    /// first I/O error. device untouched after
    pub(super) failed: bool,
    /// durable history: `base`, then `last`, batch `head` committed
    #[allow(dead_code)]
    pub(super) base: Ghost<Seq<SpecStoredOp>>,
    #[allow(dead_code)]
    pub(super) last: Ghost<Seq<SpecStoredOp>>,
    /// batch in flight: `mid`, data stable before head. `tip`, data vouched by digest
    #[allow(dead_code)]
    pub(super) mid: Ghost<Seq<SpecStoredOp>>,
    #[allow(dead_code)]
    pub(super) tip: Ghost<Seq<SpecStoredOp>>,
    /// what `held`, `wait`, `pend` encode
    #[allow(dead_code)]
    pub(super) held_ops: Ghost<Seq<SpecStoredOp>>,
    #[allow(dead_code)]
    pub(super) wait_ops: Ghost<Seq<SpecStoredOp>>,
    #[allow(dead_code)]
    pub(super) pend_ops: Ghost<Seq<SpecStoredOp>>,
}

/// hash this much per batch to skip a second flush.
/// about what one core hashes per device round trip
pub const HASH_BUDGET: u64 = 128 * 1024;

impl<D: Disk> View for Store<D> {
    type V = Space;

    open(super) spec fn view(&self) -> Space {
        self.image.space(self.disk.model().body)
    }
}

impl<D: Disk> Store<D> {
    /// crash cannot lose
    pub open(super) spec fn durable(&self) -> Seq<SpecOp> {
        resolve_all(self.base@ + self.last@, self.disk.model().body)
    }

    /// crash keeps all or none
    pub open(super) spec fn flushing(&self) -> Seq<SpecOp> {
        resolve_all(self.batch(), self.disk.model().body)
    }

    /// applied, not yet on the way
    pub open(super) spec fn pending(&self) -> Seq<SpecOp> {
        resolve_all(self.queue(), self.disk.model().body)
    }

    pub open(super) spec fn failed(&self) -> bool {
        self.failed
    }

    /// pending with data already stable: no digest needed
    pub open(super) spec fn carried(&self) -> Seq<SpecOp> {
        resolve_all(self.held_ops@, self.disk.model().body)
    }

    pub open(super) spec fn idle(&self) -> bool {
        !self.flying && !self.waiting
    }

    /// next seal takes all pending
    pub open(super) spec fn ripe(&self) -> bool {
        self.hashing
    }

    pub open(super) spec fn device(&self) -> DiskView {
        self.disk.model()
    }

    pub(super) open spec fn kept(&self) -> Seq<SpecStoredOp> {
        self.base@ + self.last@
    }

    pub(super) open spec fn batch(&self) -> Seq<SpecStoredOp> {
        self.mid@ + self.tip@
    }

    pub(super) open spec fn queue(&self) -> Seq<SpecStoredOp> {
        self.held_ops@ + self.wait_ops@ + self.pend_ops@
    }

    pub(super) open spec fn all(&self) -> Seq<SpecStoredOp> {
        self.kept() + self.batch() + self.queue()
    }

    /// log end counting the batch in flight
    pub(super) open spec fn reach(&self) -> u64 {
        if self.flying {
            self.next.len
        } else {
            self.head.len
        }
    }

    /// log bytes free for more pending ops
    pub(super) open spec fn room(&self) -> int {
        self.layout.room - self.reach() - self.held@.len() - self.wait@.len() - self.pend@.len()
    }

    /// writes since flush began miss log and batch data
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

    /// invariant, were device in state `d`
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

    /// between calls: crash recovers durable, alone or with whole batch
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

    /// memory only. writes go through `pwrite`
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

    pub(super) fn free(&self) -> (free: u64)
        requires
            self.inv(),
            !self.failed,
        ensures
            free == self.room(),
    {
        let reach = if self.flying {
            self.next.len
        } else {
            self.head.len
        };
        self.layout.room - reach - self.held.len() as u64 - self.wait.len() as u64 - self.pend.len() as u64
    }

    /// `chunk`: op's data, already on device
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
                    &&& final(self).room() == old(self).room() - enc_op(op@).len()
                },
                Err(e) => {
                    &&& final(self)@ == old(self)@
                    &&& final(self).pending() == old(self).pending()
                    &&& final(self).room() == old(self).room()
                    &&& e matches StoreError::Fs(e) ==> apply(
                        old(self)@,
                        resolve(op@, old(self).disk.model().body),
                    ) == Err::<Space, Error>(e)
                    // a placed write with room fails only as the model says
                    &&& e is Fs || !(writes(op@) && WRITE_LEN <= old(self).room() && old(self).image.placed(
                        extent(op@),
                    ))
                },
            },
    {
        let free = self.free();
        proof {
            if writes(op@) {
                crate::wire::write_has_fixed_len(op@);
            }
        }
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

    /// no op names the run yet: histories read as before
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
            !final(self).failed() ==> final(self).room() == old(self).room() && final(self).image.extends(
                &old(self).image,
            ),
            match run {
                Ok(run) => {
                    let (was, now) = (old(self).disk.model().body, final(self).disk.model().body);
                    &&& !final(self).failed()
                    &&& 0 < run.len <= data.len()
                    &&& run.len == data.len() || run.len % BLOCK == 0
                    &&& run.of(now) == data@.take(run.len as int)
                    &&& final(self).image.placed(run)
                    &&& run.frames(was, now)
                    &&& final(self).image.took(&old(self).image, run)
                },
                Err(_) => !final(self).failed() ==> final(self).disk.model().body == old(self).disk.model().body,
            },
    {
        let free = self.free();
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
        let ghost took = run;
        let run = Extent { addr: run.addr, len: n as u64 };
        assert(run.of(written.body) =~= data@.take(n as int));
        proof {
            assert(run.frames(idle.body, written.body));
            assert(self.layout.in_data(run.addr + run.len - 1));
            assert(self.image.took(&before, run)) by {
                assert forall|a: int|
                    #![trigger self.image.marked(a)]
                    #![trigger before.marked(a)]
                    run.holds(a) implies !before.marked(a) && self.image.marked(a) by {
                    assert(took.addr <= a < took.addr + took.len);
                }
            }
        }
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

    /// Err: volume missing or sealed
    pub fn open(&self, vol: Vol) -> (open: Result<(), StoreError>)
        requires
            self.inv(),
        ensures
            match open {
                Ok(()) => !self.failed() && open_at(self@, vol) is Ok,
                Err(StoreError::Fs(e)) => !self.failed() && open_at(self@, vol) == Err::<(), Error>(e),
                Err(_) => true,
            },
    {
        if self.failed {
            return Err(StoreError::Io);
        }
        match self.image.open(vol, Ghost(self.all()), Ghost(self.disk.model().body)) {
            Ok(()) => Ok(()),
            Err(e) => Err(StoreError::Fs(e)),
        }
    }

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

    /// log bytes on device
    pub fn committed(&self) -> u64 {
        self.head.len
    }

    /// see `HASH_BUDGET`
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

    /// tightest contract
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

    /// tightest contract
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

    /// tightest contract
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

    /// tightest contract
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
