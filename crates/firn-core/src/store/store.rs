//! state, invariant, uncommitted changes

#[cfg(verus_keep_ghost)]
use super::crash::*;
use super::draft::Awaited;
use super::error::StoreError;
use super::image::Image;
use super::layout::Layout;
#[cfg(verus_keep_ghost)]
use super::recovered::*;
#[cfg(verus_keep_ghost)]
use crate::disk::{drawn_from, fits, gathered, gathered_reads_drawn};
use crate::disk::{fetch, span, Crashed, Disk, Extent, Fault, Found, IoError, Pending};
#[cfg(verus_keep_ghost)]
use crate::disk::{DiskView, Piece};
use crate::hash::Hasher;
#[cfg(verus_keep_ghost)]
use crate::model::FILE_MAX;
#[cfg(verus_keep_ghost)]
use crate::model::{apply, file_at, init, lends, lookup, open_at, read, replay, tree_of};
use crate::model::{Edit, Error, Ino, Op, Space, Vol, BLOCK};
#[cfg(verus_keep_ghost)]
use crate::model::{Link, SpecOp};
#[cfg(verus_keep_ghost)]
use crate::stored::{data, resolve, resolve_all, runs};
use crate::stored::{SpecStoredOp, StoredOp};
use crate::tree::Volumes;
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

/// waited on without the store. settles only its own flush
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
    /// pending ops, encoded. data already stable
    pub(super) held: Vec<u8>,
    /// data covered by the flush in progress
    pub(super) wait: Vec<u8>,
    /// data written, not flushed
    pub(super) pend: Vec<u8>,
    pub(super) hashing: bool,
    /// bytes `data` may still take
    pub(super) spare: u64,
    pub(super) budget: u64,
    /// of `pend`'s data: lets a head commit it unflushed
    pub(super) data: Hasher,
    /// first I/O error. device only read after
    pub(super) failed: bool,
    /// recovery left out a batch that was not whole
    pub(super) torn: bool,
    /// log bytes compared with their copy, and a hash of them. see `twin`
    pub(super) twinned: u64,
    pub(super) twin: Hasher,
    /// some of the copy is not flushed
    pub(super) loose: bool,
    pub(super) rotten: bool,
    /// a shorter log is being built beside
    pub(super) draft: Option<Awaited>,
    /// durable history: `base`, then `last`, batch `head` committed
    #[allow(dead_code)]
    pub(super) base: Ghost<Seq<SpecStoredOp>>,
    #[allow(dead_code)]
    pub(super) last: Ghost<Seq<SpecStoredOp>>,
    /// in flight, data stable before head
    #[allow(dead_code)]
    pub(super) mid: Ghost<Seq<SpecStoredOp>>,
    /// in flight, data vouched by digest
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

/// about what one core hashes per device round trip
pub const HASH_BUDGET: u64 = 128 * 1024;

/// share of a log half that growth leaves free
pub const GROWTH_KEEPS: u64 = 16;

/// share that removals leave free: in a fork a removal is a record too
pub const REMOVAL_KEEPS: u64 = 64;

/// a full log still takes what empties it
fn kept_back(op: &StoredOp, room: u64) -> u64 {
    match op {
        Op::Drop { .. } => 0,
        Op::Seal { .. } => room / REMOVAL_KEEPS,
        Op::Edit { edit, .. } => match edit {
            Edit::Unlink { .. } | Edit::Reap { .. } | Edit::Truncate { .. } | Edit::Punch { .. } | Edit::SetMeta { .. } => room / REMOVAL_KEEPS,
            Edit::SetXattr { value: None, .. } => room / REMOVAL_KEEPS,
            _ => room / GROWTH_KEEPS,
        },
        Op::Fork { .. } => room / GROWTH_KEEPS,
    }
}

impl<D: Disk> View for Store<D> {
    type V = Space;

    open(super) spec fn view(&self) -> Space {
        self.image.space(self.disk.model().body)
    }
}

/// zeros that end `len` bytes on a block boundary
pub open spec fn pad_of(len: int) -> int {
    (BLOCK - len % (BLOCK as int)) % (BLOCK as int)
}

/// `run` grown to end on a block boundary
pub open spec fn whole_blocks(run: Extent) -> Extent {
    Extent { addr: run.addr, len: (run.len + pad_of(run.len as int)) as u64 }
}

/// a padded write: the data is there, and nothing moved outside data and padding
proof fn padded_lands(d: DiskView, run: Extent, data: Seq<u8>, room: int)
    requires
        run.len == data.len(),
        room % (BLOCK as int) == 0,
        data.len() <= room,
        run.addr + room <= d.body.len(),
        run.addr + room <= u64::MAX,
    ensures
        ({
            let pad = pad_of(data.len() as int);
            let w = d.write(run.addr as int, data + Seq::new(pad as nat, |i: int| 0u8));
            &&& 0 <= pad
            &&& data.len() + pad <= room
            &&& whole_blocks(run).len == data.len() + pad
            &&& run.of(w.body) == data
            &&& whole_blocks(run).frames(d.body, w.body)
        }),
{
    let pad = pad_of(data.len() as int);
    assert(0 <= pad && data.len() + pad <= room) by (nonlinear_arith)
        requires
            room % (BLOCK as int) == 0,
            0 <= data.len() <= room,
            pad == (BLOCK - (data.len() as int) % (BLOCK as int)) % (BLOCK as int),
            BLOCK == 4096,
    ;
    let whole = data + Seq::new(pad as nat, |i: int| 0u8);
    let w = d.write(run.addr as int, whole);
    assert(run.of(w.body) =~= data);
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

    /// device byte some file may name
    pub open(super) spec fn named(&self, a: int) -> bool {
        self.image.marked(a)
    }

    pub open(super) spec fn names(&self) -> spec_fn(int) -> bool {
        |a: int| self.named(a)
    }

    /// since `old`: named bytes still named, and unchanged
    pub open(super) spec fn keeps(&self, old: &Self) -> bool {
        &&& self.device().body.len() == old.device().body.len()
        &&& forall|a: int| #[trigger] old.named(a) ==> self.named(a) && self.device().body[a] == old.device().body[a]
    }

    /// since `old`: bytes it named are unchanged, named still or not. a
    /// checkpoint does no less, and only a write after it can do more
    pub open(super) spec fn leaves(&self, old: &Self) -> bool {
        &&& self.device().body.len() == old.device().body.len()
        &&& forall|a: int| #[trigger] old.named(a) ==> self.device().body[a] == old.device().body[a]
    }

    /// a write into bytes nothing named
    pub(super) proof fn fresh_write_keeps(&self, old: &Self, run: Extent)
        requires
            old.inv(),
            !old.failed(),
            self.image.extends(&old.image),
            run.frames(old.device().body, self.device().body),
            self.image.took(&old.image, run),
        ensures
            self.keeps(old),
    {
        let (was, now) = (old.device().body, self.device().body);
        old.image.space_is_replay(old.all(), was);
        assert forall|a: int| #[trigger] old.named(a) implies self.named(a) && now[a] == was[a] by {
            assert(old.image.marked(a));
            assert(old.image.layout().in_data(a));
            assert(self.image.marked(a));
            assert(!run.holds(a));
        }
    }

    /// the log is not data
    pub(super) proof fn log_write_keeps(&self, old: &Self, at: int, data: Seq<u8>)
        requires
            old.inv(),
            !old.failed(),
            self.image == old.image,
            0 <= at,
            at + data.len() <= old.layout.data_at,
            self.device().body == old.device().write(at, data).body,
        ensures
            self.keeps(old),
    {
        let (was, now) = (old.device().body, self.device().body);
        old.image.space_is_replay(old.all(), was);
        assert forall|a: int| #[trigger] old.named(a) implies self.named(a) && now[a] == was[a] by {
            assert(old.image.layout().in_data(a));
        }
    }

    /// the device failed to write `len` bytes of the log
    pub(super) proof fn log_write_failed(&self, old: &Self, at: int, len: nat)
        requires
            old.inv(),
            !old.failed,
            !old.flying,
            !old.waiting,
            self.failed,
            self.image == old.image,
            self.layout == old.layout,
            0 < len,
            0 <= at,
            at + len <= old.layout.data_at,
            ({
                let log = old.layout.log_at(old.head.half);
                at + len <= log || log + old.head.len <= at
            }),
            exists|found: Seq<u8>|
                found.len() == len && self.device().body == #[trigger] old.device().write(at, found).body,
        ensures
            self.inv(),
            self.keeps(old),
            self@ == old@,
    {
        let found = choose|found: Seq<u8>|
            found.len() == len && self.device().body == #[trigger] old.device().write(at, found).body;
        old.log_write_keeps_inv(at, found);
        self.log_write_keeps(old, at, found);
        assert(self.image.inv(old.all(), self.device().body));
    }

    /// pieces located in `old` read the same now
    pub proof fn located_stays(&self, old: &Self, pieces: Seq<Piece>)
        requires
            self.leaves(old),
            fits(pieces, old.device().body.len()),
            drawn_from(pieces, old.names()),
        ensures
            gathered(pieces, self.device().body) == gathered(pieces, old.device().body),
    {
        gathered_reads_drawn(pieces, old.names(), old.device().body, self.device().body);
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
        &&& forall|i: int, r: int|
            0 <= i < flushing.len() && 0 <= r < runs(flushing[i]).len() ==> late.disjoint(
                set_int_range(
                    (#[trigger] runs(flushing[i])[r]).addr as int,
                    runs(flushing[i])[r].addr + runs(flushing[i])[r].len,
                ),
            )
    }

    pub open(super) spec fn inv(&self) -> bool {
        if self.failed {
            self.legible(self.disk.model())
        } else {
            self.inv_on(self.disk.model()) && self.drafting(self.disk.model())
        }
    }

    /// what is left when the device failed: every file reads as it did
    pub(super) open spec fn legible(&self, d: DiskView) -> bool {
        &&& self.layout == Layout::of(d.body.len())
        &&& self.image.layout() == self.layout
        &&& exists|ops: Seq<SpecStoredOp>| #[trigger] self.image.inv(ops, d.body)
    }

    /// a history the volumes replay
    pub(super) open spec fn told(&self) -> Seq<SpecStoredOp> {
        if self.failed {
            choose|ops: Seq<SpecStoredOp>| #[trigger] self.image.inv(ops, self.disk.model().body)
        } else {
            self.all()
        }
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
            final(self).keeps(old(self)),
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
        assert(data(op@, body) =~= none@);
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
            chunk@ == data(op@, old(self).disk.model().body),
        ensures
            final(self).keeps(old(self)),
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
                },
            },
    {
        let free = self.free();
        match op_len(op) {
            Some(len) if len as u64 <= free && kept_back(op, self.layout.room) <= free - len as u64 => {},
            _ => return Err(StoreError::LogFull),
        }
        let ghost body = self.disk.model().body;
        let ghost ops = self.all();
        if let Err(e) = self.image.absorb(op, Ghost(ops), Ghost(body)) {
            proof {
                self.still_drafting(old(self), self.disk.model(), self.disk.model());
            }
            return Err(e);
        }
        put_op(&mut self.pend, op);
        if let Some(draft) = &mut self.draft {
            put_op(&mut draft.delta, op);
            draft.delta_ops = Ghost(draft.delta_ops@.push(op@));
        }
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
            self.draft_misses(old(self), op@, self.disk.model());
            assert(resolve_all(queue.push(op@), body) =~= resolve_all(queue, body).push(resolve(op@, body)));
            assert(batch_data(fresh, body) + chunk@ =~= batch_data(fresh.push(op@), body));
            assert(chunk@.len() == 0 ==> batch_data(fresh, body) + chunk@ =~= batch_data(fresh, body));
        }
        Ok(())
    }

    /// `run`, taken since `old`, holds `found` and not what was written
    proof fn place_failed(&self, old: &Self, taken: &Self, room: Extent, run: Extent, found: Seq<u8>)
        requires
            old.inv(),
            !old.failed,
            taken.inv(),
            !taken.failed,
            taken.device() == old.device(),
            taken.all() == old.all(),
            taken@ == old@,
            taken.image.same_vols(&old.image),
            taken.image.extends(&old.image),
            taken.image.took(&old.image, room),
            taken.layout == old.layout,
            taken.layout.in_data(room.addr as int),
            run.addr == room.addr,
            0 < run.len <= room.len,
            run.addr + run.len <= old.device().body.len(),
            forall|a: int| room.addr <= a < room.addr + room.len ==> !old.image.marked(a),
            found.len() == run.len,
            self.failed,
            self.image == taken.image,
            self.layout == taken.layout,
            self.device().body == taken.device().write(run.addr as int, found).body,
        ensures
            self.inv(),
            self.keeps(old),
            self@ == old@,
    {
        taken.data_write_keeps_inv(old.image, run.addr as int, found);
        self.image.took_part(&old.image, room, run);
        self.fresh_write_keeps(old, run);
        assert(self.image.inv(taken.all(), self.device().body));
    }

    /// no op names the run yet: histories read as before.
    /// the device gets `whole_blocks(run)`, zeros after the data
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
            final(self).failed() ==> final(self)@ == old(self)@ && final(self).keeps(old(self)),
            match run {
                Ok(run) => {
                    let (was, now) = (old(self).disk.model().body, final(self).disk.model().body);
                    &&& !final(self).failed()
                    &&& 0 < run.len <= data.len()
                    &&& run.len == data.len() || run.len % BLOCK == 0
                    &&& run.of(now) == data@.take(run.len as int)
                    &&& final(self).image.placed(run)
                    // padding lands past `run`, in blocks taken with it
                    &&& whole_blocks(run).frames(was, now)
                    &&& final(self).image.took(&old(self).image, whole_blocks(run))
                    &&& final(self).image.took(&old(self).image, run)
                },
                Err(_) => !final(self).failed() ==> final(self).disk.model().body == old(self).disk.model().body,
            },
    {
        let free = self.free();
        if free < WRITE_LEN as u64 || free - (WRITE_LEN as u64) < self.layout.room / GROWTH_KEEPS {
            return Err(StoreError::LogFull);
        }
        let ghost idle = self.disk.model();
        let ghost ops = self.all();
        let ghost before = self.image;
        let want = (data.len() as u64 + BLOCK - 1) / BLOCK;
        let Some(run) = self.image.take(want, Ghost(ops), Ghost(idle.body)) else {
            proof {
                self.still_drafting(old(self), idle, idle);
            }
            return Err(StoreError::NoSpace);
        };
        let n = if data.len() as u64 <= run.len {
            data.len()
        } else {
            run.len as usize
        };
        let chunk = slice_subrange(data, 0, n);
        // whole blocks reach the device: a partial one is read first
        let pad = ((BLOCK - n as u64 % BLOCK) % BLOCK) as usize;
        let ghost whole = chunk@ + Seq::new(pad as nat, |i: int| 0u8);
        let ghost written = idle.write(run.addr as int, whole);
        let ghost laid = Extent { addr: run.addr, len: n as u64 };
        proof {
            padded_lands(idle, laid, chunk@, run.len as int);
            assert(pad == pad_of(n as int));
            self.image.space_is_replay(ops, idle.body);
            assert(self.image.marked(run.addr as int));
            self.still_drafting(old(self), idle, idle);
            self.data_write_keeps_inv(before, run.addr as int, whole);
            self.fresh_write_keeps_draft(old(self), run.addr as int, whole);
            self.crash_allowed(written, allowed);
        }
        let ghost taken = *self;
        if self.disk.write_padded(run.addr, chunk, pad, Ghost(allowed)).is_err() {
            self.failed = true;
            proof {
                let found = choose|found: Seq<u8>|
                    found.len() == whole.len() && self.device().body == #[trigger] idle.write(run.addr as int, found).body;
                self.place_failed(old(self), &taken, run, whole_blocks(laid), found);
            }
            return Err(StoreError::Io);
        }
        let ghost took = run;
        let run = Extent { addr: run.addr, len: n as u64 };
        assert(chunk@ =~= data@.take(n as int));
        proof {
            self.image.took_part(&before, took, whole_blocks(run));
            self.image.took_part(&before, took, run);
            assert(self.layout.in_data(run.addr + run.len - 1));
        }
        Ok(run)
    }

    /// where a read's bytes are. no device access
    pub fn locate(&self, vol: Vol, ino: Ino, off: u64, len: usize) -> (found: Result<Found, StoreError>)
        requires
            self.inv(),
        ensures
            match (found, tree_of(self@, vol)) {
                (Ok(found), Ok(tree)) => {
                    let body = self.device().body;
                    &&& read(tree, ino, off as nat, len as nat) == Ok::<Seq<u8>, Error>(gathered(found.pieces@, body))
                    &&& fits(found.pieces@, body.len())
                    &&& gathered(found.pieces@, body).len() <= len
                    &&& drawn_from(found.pieces@, self.names())
                },
                (Ok(_), Err(_)) => false,
                (Err(StoreError::Fs(e)), Ok(tree)) => read(tree, ino, off as nat, len as nat)
                    == Err::<Seq<u8>, Error>(e),
                (Err(StoreError::Fs(e)), Err(gone)) => e == gone,
                (Err(_), _) => true,
            },
    {
        assert(self.image.inv(self.told(), self.disk.model().body));
        let ghost body = self.disk.model().body;
        match self.image.locate(vol, ino, off, len, Ghost(self.told()), Ghost(body)) {
            Ok(found) => {
                proof {
                    self.image.space_is_replay(self.told(), body);
                    assert forall|i: int, a: int| 0 <= i < found.pieces@.len() && #[trigger] found.pieces@[i].holds(a) implies self.names()(
                        a,
                    ) by {
                        assert(self.image.allowed()(a));
                    }
                }
                Ok(found)
            },
            Err(e) => Err(StoreError::Fs(e)),
        }
    }

    pub fn read(&self, vol: Vol, ino: Ino, off: u64, len: usize) -> (data: Result<Vec<u8>, StoreError>)
        requires
            self.inv(),
        ensures
            match (data, tree_of(self@, vol)) {
                (Ok(data), Ok(tree)) => read(tree, ino, off as nat, len as nat) == Ok::<Seq<u8>, Error>(data@),
                (Ok(_), Err(_)) => false,
                (Err(StoreError::Fs(e)), Ok(tree)) => read(tree, ino, off as nat, len as nat)
                    == Err::<Seq<u8>, Error>(e),
                (Err(StoreError::Fs(e)), Err(gone)) => e == gone,
                (Err(_), _) => true,
            },
    {
        let found = self.locate(vol, ino, off, len)?;
        let len = span(found.pieces.as_slice(), Ghost(self.disk.model().body));
        let mut data: Vec<u8> = vec![0; len];
        match fetch(&self.disk, &found, data.as_mut_slice()) {
            Ok(_) => {
                assert(data@.take(len as int) =~= data@);
                Ok(data)
            },
            Err(Fault::Device) => Err(StoreError::Io),
            Err(Fault::Damaged(at)) => Err(StoreError::Damaged(at)),
        }
    }

    pub fn lookup(&self, vol: Vol, dir: Ino, name: &[u8]) -> (found: Result<Ino, StoreError>)
        requires
            self.inv(),
        ensures
            match (found, tree_of(self@, vol)) {
                (Ok(ino), Ok(tree)) => lookup(tree, Link { dir, name: name@ }) == Ok::<Ino, Error>(ino),
                (Err(StoreError::Fs(e)), Ok(tree)) => lookup(tree, Link { dir, name: name@ }) == Err::<Ino, Error>(e),
                (Err(StoreError::Fs(e)), Err(gone)) => e == gone,
                _ => false,
            },
    {
        assert(self.image.inv(self.told(), self.disk.model().body));
        match self.image.lookup(vol, dir, name, Ghost(self.told()), Ghost(self.disk.model().body)) {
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
        assert(self.image.inv(self.told(), self.disk.model().body));
        Ok(self.image.lends(vol, ino, Ghost(self.told()), Ghost(self.disk.model().body)))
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
                Ok(size) => (tree_of(self@, vol) matches Ok(tree) && file_at(tree, ino) is Ok
                    && size == tree[ino].data().len()),
                Err(StoreError::Fs(e)) => match tree_of(self@, vol) {
                    Ok(tree) => file_at(tree, ino) == Err::<(), Error>(e),
                    Err(gone) => e == gone,
                },
                Err(_) => true,
            },
    {
        assert(self.image.inv(self.told(), self.disk.model().body));
        match self.image.size(vol, ino, Ghost(self.told()), Ghost(self.disk.model().body)) {
            Ok(size) => Ok(size),
            Err(e) => Err(StoreError::Fs(e)),
        }
    }

    /// log bytes on device
    pub fn committed(&self) -> u64 {
        self.head.len
    }

    /// of them, what the last checkpoint wrote
    pub fn compacted(&self) -> u64 {
        self.head.base
    }

    /// log bytes free, counting what is not committed yet as used
    pub fn log_free(&self) -> u64
        requires
            self.inv(),
    {
        if self.failed {
            0
        } else {
            self.free()
        }
    }

    /// bytes one log half holds
    pub fn log_room(&self) -> u64 {
        self.layout.room
    }

    /// recovery left out the newest batch: it was not whole
    pub fn torn(&self) -> bool {
        self.torn
    }

    /// see `HASH_BUDGET`
    pub fn set_hash_budget(&mut self, bytes: u64)
        requires
            old(self).inv(),
        ensures
            final(self).inv(),
            final(self)@ == old(self)@,
            final(self).keeps(old(self)),
    {
        self.budget = bytes;
        proof {
            if !self.failed {
                self.still_drafting(old(self), self.disk.model(), self.disk.model());
            }
        }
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
        Self::recover_within(disk, false, Ghost(|c: Crashed| recovered(c) == found))
    }

    /// Corrupt if the newest head's batch is not whole: writes nothing then
    pub fn recover_newest(disk: D) -> (store: Result<Store<D>, StoreError>)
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
        Self::recover_within(disk, true, Ghost(|c: Crashed| recovered(c) == found))
    }

    /// tightest contract
    pub fn seal(&mut self) -> (ticket: Result<Option<Ticket>, StoreError>)
        requires
            old(self).inv(),
        ensures
            final(self).keeps(old(self)),
            final(self)@ == old(self)@,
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
            final(self).keeps(old(self)),
            final(self)@ == old(self)@,
            final(self).inv(),
            done is Ok ==> !final(self).failed() && final(self).idle()
                && final(self).durable() == old(self).durable() + old(self).flushing() + old(self).pending()
                && final(self).pending() == Seq::<SpecOp>::empty(),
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
            done is Ok ==> !final(self).failed() && replay(final(self).durable()) == Some(final(self)@)
                && final(self).pending() == Seq::<SpecOp>::empty(),
            final(self)@ == old(self)@,
            final(self).leaves(old(self)),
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
