use super::error::StoreError;
use super::image::Image;
use super::layout::Layout;
#[cfg(verus_keep_ghost)]
use crate::digest::{digest, mix_nothing, mix_resumes};
use crate::digest::{mix_more, START};
#[cfg(verus_keep_ghost)]
use crate::disk::DiskView;
use crate::disk::{Crashed, Disk, Done, Extent, IoError, Pending};
#[cfg(verus_keep_ghost)]
use crate::model::{
    apply, apply_adds_only_created, created, init, lookup, read, replay, replay_wf,
};
use crate::model::{Error, Ino, Op, Tree, BLOCK, FILE_MAX};
#[cfg(verus_keep_ghost)]
use crate::model::{Link, SpecOp, ROOT};
#[cfg(verus_keep_ghost)]
use crate::stored::{covered, extent, resolve, resolve_all};
use crate::stored::{SpecStoredOp, StoredOp};
use crate::tree::{plan, Fs, ReadError};
#[cfg(verus_keep_ghost)]
use crate::wire::{all_encodable, dec_head, dec_head_inverts_enc, dec_log, enc_log};
#[cfg(verus_keep_ghost)]
use crate::wire::{dec_inverts_enc_op, dec_log_concat, dec_log_inverts_enc};
use crate::wire::{get_head, get_op, op_len, put_head, put_op, WRITE_LEN};
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::set_lib::{range_set_properties, set_int_range};
use vstd::slice::slice_subrange;

verus! {

/// The committed log in a body, given what the head says.
pub open spec fn log_in(body: Seq<u8>, half: u64, len: u64) -> Seq<u8> {
    let at = Layout::of(body.len()).log_at(half);
    body.subrange(at, at + len)
}

/// The history recovery reads from a crashed device.
pub open spec fn recovered(c: Crashed) -> Option<Seq<SpecOp>> {
    match dec_head(c.head) {
        Some((half, len, sum)) if half <= 1 && len <= Layout::of(c.body.len()).room && sum == digest(
            log_in(c.body, half, len),
        ) => match dec_log(
            log_in(c.body, half, len),
        ) {
            Some(stored) => Some(resolve_all(stored, c.body)),
            None => None,
        },
        _ => None,
    }
}

/// A device that holds a log and the data its operations refer to recovers
/// that history after any crash.
proof fn held_history_recovers(
    d: DiskView,
    c: Crashed,
    body: Seq<u8>,
    half: u64,
    len: u64,
    stored: Seq<SpecStoredOp>,
)
    requires
        d.may_crash_to(c),
        body.len() == d.stable.len(),
        half <= 1,
        len <= Layout::of(body.len()).room,
        dec_head(c.head) == Some((half, len, digest(log_in(body, half, len)))),
        d.holds(Layout::of(body.len()).log_at(half), log_in(body, half, len)),
        dec_log(log_in(body, half, len)) == Some(stored),
        forall|i: int|
            0 <= i < stored.len() ==> extent(#[trigger] stored[i]).within(body.len()) && (extent(stored[i]).len > 0
                ==> d.holds(extent(stored[i]).addr as int, extent(stored[i]).of(body))),
    ensures
        recovered(c) == Some(resolve_all(stored, body)),
{
    d.held_bytes_survive_crash(c, Layout::of(body.len()).log_at(half), log_in(body, half, len));
    assert(log_in(c.body, half, len) == log_in(body, half, len));
    assert forall|i: int| 0 <= i < stored.len() implies resolve(stored[i], c.body) == resolve(
        stored[i],
        body,
    ) by {
        let e = extent(stored[i]);
        if e.len > 0 {
            d.held_bytes_survive_crash(c, e.addr as int, e.of(body));
        }
        assert(e.of(c.body) =~= e.of(body));
    }
    assert(resolve_all(stored, c.body) =~= resolve_all(stored, body));
}

/// Where the batch in flight is on its way to the device.
pub enum Stage {
    /// Nothing in flight.
    Idle,
    /// Its log is written. The head still names the log before it.
    Log,
    /// The head names it. The head may not be durable yet.
    Head,
}

/// A flush the store has begun. Wait for it without holding the store.
pub struct Ticket {
    pub serial: u64,
    pub pending: Pending,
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
    disk: D,
    image: Image,
    layout: Layout,
    /// Which log half is live: 0 or 1.
    half: u64,
    /// Committed length of the live log.
    len: u64,
    /// Digest of the committed log.
    sum: u64,
    /// Log bytes of the batch in flight, written right after the committed
    /// log, and the digest of the log with them.
    flen: u64,
    fsum: u64,
    stage: Stage,
    /// Whether a ticket is out, and its serial. A ticket with another
    /// serial is stale: the store finished that flush some other way.
    waiting: bool,
    serial: u64,
    /// Encoded pending operations.
    pend: Vec<u8>,
    /// Set by the first I/O error. Nothing touches the device afterwards.
    failed: bool,
    #[allow(dead_code)]
    durable: Ghost<Seq<SpecStoredOp>>,
    #[allow(dead_code)]
    flushing: Ghost<Seq<SpecStoredOp>>,
    #[allow(dead_code)]
    pending: Ghost<Seq<SpecStoredOp>>,
}

impl<D: Disk> View for Store<D> {
    type V = Tree;

    closed spec fn view(&self) -> Tree {
        self.image.tree(self.disk.model().body)
    }
}

impl<D: Disk> Store<D> {
    /// Operations a crash cannot lose.
    pub closed spec fn durable(&self) -> Seq<SpecOp> {
        resolve_all(self.durable@, self.disk.model().body)
    }

    /// Operations on their way to the device. A crash keeps all of them or
    /// none.
    pub closed spec fn flushing(&self) -> Seq<SpecOp> {
        resolve_all(self.flushing@, self.disk.model().body)
    }

    /// Operations applied in memory and not yet on their way.
    pub closed spec fn pending(&self) -> Seq<SpecOp> {
        resolve_all(self.pending@, self.disk.model().body)
    }

    pub closed spec fn failed(&self) -> bool {
        self.failed
    }

    pub closed spec fn idle(&self) -> bool {
        self.stage is Idle
    }

    pub closed spec fn device(&self) -> DiskView {
        self.disk.model()
    }

    spec fn all(&self) -> Seq<SpecStoredOp> {
        self.durable@ + self.flushing@ + self.pending@
    }

    /// End of the log once the batch in flight is counted.
    spec fn reach(&self) -> u64 {
        (self.len + self.flen) as u64
    }

    /// Every extent `stored` refers to is on stable storage.
    spec fn held(d: DiskView, stored: Seq<SpecStoredOp>) -> bool {
        forall|i: int|
            0 <= i < stored.len() ==> extent(#[trigger] stored[i]).within(d.body.len()) && (extent(stored[i]).len
                > 0 ==> d.holds(extent(stored[i]).addr as int, extent(stored[i]).of(d.body)))
    }

    /// The first `reach` bytes of the live log decode to `ops`.
    spec fn sealed(body: Seq<u8>, half: u64, reach: u64, fsum: u64, ops: Seq<SpecStoredOp>) -> bool {
        dec_log(log_in(body, half, reach)) == Some(ops) && fsum == digest(log_in(body, half, reach))
    }

    /// Nothing written since the flush began touches the log or the data
    /// of the batch in flight, so the flush covers both.
    spec fn clear(late: Set<int>, layout: Layout, flushing: Seq<SpecStoredOp>) -> bool {
        &&& forall|a: int| #[trigger] late.contains(a) ==> a >= layout.data_at
        &&& forall|i: int|
            0 <= i < flushing.len() ==> late.disjoint(
                set_int_range(
                    extent(#[trigger] flushing[i]).addr as int,
                    extent(flushing[i]).addr + extent(flushing[i]).len,
                ),
            )
    }

    pub closed spec fn inv(&self) -> bool {
        self.failed || self.inv_on(self.disk.model())
    }

    /// The invariant, were the device in state `d`.
    spec fn inv_on(&self, d: DiskView) -> bool {
        {
            let at = self.layout.log_at(self.half);
            let named = Some((self.half, self.len, self.sum));
            let both = self.durable@ + self.flushing@;
            &&& self.layout == Layout::of(d.body.len())
            &&& self.image.layout() == self.layout
            &&& self.layout.data_at == 2 * self.layout.room
            &&& self.image.inv(self.all(), d.body)
            &&& self.half <= 1
            &&& self.len + self.flen + self.pend@.len() <= self.layout.room
            &&& d.holds(at, log_in(d.body, self.half, self.len))
            &&& dec_log(log_in(d.body, self.half, self.len)) == Some(self.durable@)
            &&& self.sum == digest(log_in(d.body, self.half, self.len))
            &&& Self::held(d, self.durable@)
            &&& self.pend@ == enc_log(self.pending@)
            &&& all_encodable(self.pending@)
            &&& self.waiting == d.late is Some
            &&& match self.stage {
                Stage::Idle => {
                    &&& !self.waiting
                    &&& self.flushing@.len() == 0
                    &&& self.flen == 0
                    &&& d.heads == set![d.head]
                    &&& dec_head(d.head) == named
                },
                Stage::Log => {
                    &&& d.heads == set![d.head]
                    &&& dec_head(d.head) == named
                    &&& Self::sealed(d.body, self.half, self.reach(), self.fsum, both)
                    &&& d.late matches Some(late) ==> Self::clear(late, self.layout, self.flushing@)
                },
                Stage::Head => {
                    &&& dec_head(d.head) == Some((self.half, self.reach(), self.fsum))
                    &&& forall|h: Seq<u8>| #[trigger] d.heads.contains(h) ==> h == d.head || dec_head(h) == named
                    &&& Self::sealed(d.body, self.half, self.reach(), self.fsum, both)
                    &&& d.holds(at, log_in(d.body, self.half, self.reach()))
                    &&& Self::held(d, both)
                },
            }
        }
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
        let both = self.durable@ + self.flushing@;
        if self.stage is Head && c.head == d.head {
            held_history_recovers(d, c, d.body, self.half, self.reach(), both);
            assert(resolve_all(both, d.body) =~= self.durable() + self.flushing());
        } else {
            held_history_recovers(d, c, d.body, self.half, self.len, self.durable@);
        }
    }

    pub proof fn view_is_replay(&self)
        requires
            self.inv(),
            !self.failed(),
        ensures
            replay(self.durable() + self.flushing() + self.pending()) == Some(self@),
    {
        let body = self.disk.model().body;
        self.image.tree_is_replay(self.all(), body);
        assert(resolve_all(self.all(), body) =~= self.durable() + self.flushing() + self.pending());
    }

    /// Starts an empty filesystem. Whatever the device held is given up, so
    /// the caller must allow every crash state.
    pub fn format_within(mut disk: D, Ghost(allowed): Ghost<spec_fn(Crashed) -> bool>) -> (store: Result<
        Store<D>,
        StoreError,
    >)
        requires
            forall|c: Crashed| #[trigger] allowed(c),
        ensures
            store matches Ok(store) ==> {
                &&& store.inv()
                &&& !store.failed()
                &&& store.durable() == Seq::<SpecOp>::empty()
                &&& store.pending() == Seq::<SpecOp>::empty()
                &&& store@ == init()
            },
    {
        if disk.sync().is_err() {
            return Err(StoreError::Io);
        }
        let head = put_head(0, 0, START);
        proof {
            dec_head_inverts_enc(0, 0, START);
            mix_nothing(START);
        }
        if disk.write_head(head.as_slice(), Ghost(allowed)).is_err() {
            return Err(StoreError::Io);
        }
        if disk.sync().is_err() {
            return Err(StoreError::Io);
        }
        let layout = Layout::new(disk.capacity());
        let ghost body = disk.model().body;
        let store = Store {
            image: Image::new(layout, Ghost(body)),
            disk,
            layout,
            half: 0,
            len: 0,
            sum: START,
            flen: 0,
            fsum: START,
            stage: Stage::Idle,
            waiting: false,
            serial: 0,
            pend: Vec::new(),
            failed: false,
            durable: Ghost(Seq::empty()),
            flushing: Ghost(Seq::empty()),
            pending: Ghost(Seq::empty()),
        };
        proof {
            assert(store.all() =~= Seq::<SpecStoredOp>::empty());
            assert(log_in(body, 0, 0) =~= Seq::<u8>::empty());
            assert(store.durable() =~= Seq::<SpecOp>::empty());
            assert(store.pending() =~= Seq::<SpecOp>::empty());
        }
        Ok(store)
    }

    /// Rebuilds the tree by replaying the committed log. Syncs first: a
    /// killed process leaves its writes unsynced in the page cache.
    pub fn recover(mut disk: D) -> (store: Result<Store<D>, StoreError>)
        ensures
            store matches Ok(store) ==> {
                &&& store.inv()
                &&& !store.failed()
                &&& store.device() == disk.model().sync()
                &&& recovered(Crashed { head: disk.model().head, body: disk.model().body }) == Some(
                    store.durable(),
                )
                &&& store.pending() == Seq::<SpecOp>::empty()
            },
    {
        if disk.sync().is_err() {
            return Err(StoreError::Io);
        }
        let Ok(head) = disk.read_head() else {
            return Err(StoreError::Io);
        };
        let Some((half, len, sum)) = get_head(head.as_slice()) else {
            return Err(StoreError::Corrupt);
        };
        let layout = Layout::new(disk.capacity());
        if half > 1 || len > layout.room {
            return Err(StoreError::Corrupt);
        }
        let at = if half == 0 {
            0
        } else {
            layout.room
        };
        let Ok(log) = disk.read(at, len as usize) else {
            return Err(StoreError::Io);
        };
        if mix_more(START, log.as_slice()) != sum {
            return Err(StoreError::Corrupt);
        }
        let ghost body = disk.model().body;
        let mut image = Image::new(layout, Ghost(body));
        let mut pos: usize = 0;
        let ghost mut ops = Seq::<SpecStoredOp>::empty();
        proof {
            assert(log@.skip(0) =~= log@);
            if let Some(rest) = dec_log(log@) {
                assert(ops + rest =~= rest);
            }
        }
        while pos < log.len()
            invariant
                pos <= log.len(),
                image.inv(ops, body),
                image.layout() == layout,
                dec_log(log@) == match dec_log(log@.skip(pos as int)) {
                    Some(rest) => Some(ops + rest),
                    None => None,
                },
            decreases log.len() - pos,
        {
            let Some((op, next)) = get_op(log.as_slice(), pos) else {
                return Err(StoreError::Corrupt);
            };
            if image.absorb(&op, Ghost(ops), Ghost(body)).is_err() {
                return Err(StoreError::Corrupt);
            }
            proof {
                let rest = log@.skip(pos as int);
                assert(rest.skip(next - pos) =~= log@.skip(next as int));
                if let Some(tail) = dec_log(log@.skip(next as int)) {
                    assert(ops + (seq![op@] + tail) =~= ops.push(op@) + tail);
                }
                ops = ops.push(op@);
            }
            pos = next;
        }
        proof {
            assert(ops + Seq::<SpecStoredOp>::empty() =~= ops);
        }
        let store = Store {
            disk,
            image,
            layout,
            half,
            len,
            sum,
            flen: 0,
            fsum: sum,
            stage: Stage::Idle,
            waiting: false,
            serial: 0,
            pend: Vec::new(),
            failed: false,
            durable: Ghost(ops),
            flushing: Ghost(Seq::empty()),
            pending: Ghost(Seq::empty()),
        };
        proof {
            let d = store.disk.model();
            assert(store.all() =~= ops);
            store.image.tree_is_replay(ops, body);
            d.quiet_bytes_are_held(layout.log_at(half), len as int);
            assert forall|i: int| 0 <= i < ops.len() implies d.holds(
                extent(#[trigger] ops[i]).addr as int,
                extent(ops[i]).of(body),
            ) by {
                d.quiet_bytes_are_held(extent(ops[i]).addr as int, extent(ops[i]).len as int);
            }
            assert(Self::held(d, ops));
            assert(store.pending() =~= Seq::<SpecOp>::empty());
        }
        Ok(store)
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
                    &&& !(op is Write)
                    &&& apply(old(self)@, resolve(op@, Seq::empty())) == Ok::<Tree, Error>(final(self)@)
                    &&& final(self).pending() == old(self).pending().push(resolve(op@, Seq::empty()))
                },
                Err(e) => {
                    &&& final(self)@ == old(self)@
                    &&& final(self).pending() == old(self).pending()
                    &&& !(op is Write) ==> (e matches StoreError::Fs(e) ==> apply(
                        old(self)@,
                        resolve(op@, Seq::empty()),
                    ) == Err::<Tree, Error>(e))
                },
            },
    {
        if self.failed {
            return Err(StoreError::Io);
        }
        if let Op::Write { .. } = op {
            return Err(StoreError::Fs(Error::Invalid));
        }
        let free = self.layout.room - self.len - self.flen - self.pend.len() as u64;
        match op_len(op) {
            Some(len) if len as u64 <= free => {},
            _ => return Err(StoreError::NoSpace),
        }
        let ghost body = self.disk.model().body;
        let ghost ops = self.all();
        assert(resolve(op@, body) == resolve(op@, Seq::empty()));
        self.image.absorb(op, Ghost(ops), Ghost(body))?;
        put_op(&mut self.pend, op);
        proof {
            let pending = self.pending@;
            assert(pending.push(op@).drop_last() =~= pending);
            assert(self.durable@ + self.flushing@ + pending.push(op@) =~= ops.push(op@));
            assert(resolve_all(pending.push(op@), body) =~= resolve_all(pending, body).push(resolve(op@, body)));
            self.pending@ = pending.push(op@);
        }
        Ok(())
    }

    /// Writes the start of `data` at `off` into one run of free blocks and
    /// queues the operation. Returns how many bytes it took; the caller
    /// repeats for the rest. Only free blocks are written, so a crash
    /// recovers the durable history whatever happens here.
    pub fn write_run_within(
        &mut self,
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
                    let op = Op::Write { ino, off, data: data@.take(n as int), mtime };
                    &&& !final(self).failed()
                    &&& 0 < n <= data.len()
                    &&& apply(old(self)@, op) == Ok::<Tree, Error>(final(self)@)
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
        let free = self.layout.room - self.len - self.flen - self.pend.len() as u64;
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
            self.image.tree_is_replay(ops, idle.body);
            assert(self.image.marked(run.addr as int));
            self.data_write_keeps_flight(before, run.addr as int, chunk@);
            assert forall|c: Crashed| written.may_crash_to(c) implies #[trigger] allowed(c) by {
                assert(resolve_all(self.durable@ + self.flushing@, idle.body) =~= self.durable() + self.flushing());
            }
        }
        if self.disk.write(run.addr, chunk, Ghost(allowed)).is_err() {
            self.failed = true;
            return Err(StoreError::Io);
        }
        let ghost body = written.body;
        let op = Op::Write { ino, off, data: Extent { addr: run.addr, len: n as u64 }, mtime };
        proof {
            assert(op@.arrow_Write_data().of(body) =~= data@.take(n as int));
            crate::wire::write_has_fixed_len(op@);
        }
        self.image.absorb(&op, Ghost(ops), Ghost(body))?;
        put_op(&mut self.pend, &op);
        proof {
            let pending = self.pending@;
            assert(pending.push(op@).drop_last() =~= pending);
            assert(self.durable@ + self.flushing@ + pending.push(op@) =~= ops.push(op@));
            assert(resolve_all(pending.push(op@), body) =~= resolve_all(pending, body).push(resolve(op@, body)));
            self.pending@ = pending.push(op@);
        }
        Ok(n)
    }

    /// Writes the pending operations to the log and starts flushing them.
    /// They become the batch in flight. Returns the flush to wait for, or
    /// `None` if a batch is already in flight or nothing is pending.
    pub fn seal_within(&mut self, Ghost(allowed): Ghost<spec_fn(Crashed) -> bool>) -> (ticket: Result<
        Option<Ticket>,
        StoreError,
    >)
        requires
            old(self).inv(),
            forall|c: Crashed|
                (recovered(c) == Some(old(self).durable()) || recovered(c) == Some(
                    old(self).durable() + old(self).flushing(),
                )) ==> #[trigger] allowed(c),
        ensures
            final(self).inv(),
            match ticket {
                Ok(Some(_)) => {
                    &&& !final(self).failed()
                    &&& old(self).idle()
                    &&& final(self)@ == old(self)@
                    &&& final(self).durable() == old(self).durable()
                    &&& final(self).flushing() == old(self).pending()
                    &&& final(self).pending() == Seq::<SpecOp>::empty()
                },
                Ok(None) => {
                    &&& !final(self).failed()
                    &&& final(self)@ == old(self)@
                    &&& final(self).durable() == old(self).durable()
                    &&& final(self).flushing() == old(self).flushing()
                    &&& final(self).pending() == old(self).pending()
                    &&& final(self).idle() == old(self).idle()
                    &&& old(self).idle() ==> old(self).pending() == Seq::<SpecOp>::empty()
                },
                Err(_) => final(self).failed(),
            },
    {
        if self.failed {
            return Err(StoreError::Io);
        }
        let ghost idle = self.disk.model();
        let ghost (durable, pending) = (self.durable@, self.pending@);
        proof {
            dec_log_inverts_enc(pending);
        }
        match self.stage {
            Stage::Idle => {},
            _ => return Ok(None),
        }
        if self.pend.is_empty() {
            proof {
                if pending.len() > 0 {
                    dec_inverts_enc_op(pending.last(), Seq::empty());
                }
                assert(pending =~= Seq::<SpecStoredOp>::empty());
                assert(self.pending() =~= Seq::<SpecOp>::empty());
            }
            return Ok(None);
        }
        let at = self.log_at(self.half);
        let flen = self.pend.len() as u64;
        let ghost old_log = log_in(idle.body, self.half, self.len);
        let ghost written = idle.write(at + self.len, self.pend@);
        proof {
            assert(self.all() =~= durable + pending);
            Self::log_write_keeps(idle, self.image, durable, pending, self.layout, at + self.len, self.pend@);
            idle.held_bytes_survive_write(at as int, old_log, at + self.len, self.pend@);
            assert forall|c: Crashed| written.may_crash_to(c) implies #[trigger] allowed(c) by {
                held_history_recovers(written, c, idle.body, self.half, self.len, durable);
            }
        }
        if self.disk.write(at + self.len, self.pend.as_slice(), Ghost(allowed)).is_err() {
            self.failed = true;
            return Err(StoreError::Io);
        }
        let fsum = mix_more(self.sum, self.pend.as_slice());
        proof {
            let body = written.body;
            let reach = (self.len + flen) as u64;
            written.held_bytes_read_back(at as int, old_log);
            assert(log_in(body, self.half, self.len) =~= old_log);
            assert(log_in(body, self.half, reach) =~= old_log + self.pend@);
            dec_log_concat(old_log, self.pend@);
            mix_resumes(START, old_log, self.pend@);
            assert forall|i: int| 0 <= i < durable.len() && extent(#[trigger] durable[i]).len > 0 implies written.holds(
                extent(durable[i]).addr as int,
                extent(durable[i]).of(body),
            ) by {
                let e = extent(durable[i]);
                written.held_bytes_read_back(e.addr as int, e.of(idle.body));
            }
            assert(Self::held(written, durable));
        }
        self.flen = flen;
        self.fsum = fsum;
        self.stage = Stage::Log;
        self.pend.clear();
        proof {
            self.flushing@ = pending;
            self.pending@ = Seq::empty();
            assert(self.all() =~= durable + pending);
            assert(self.pending() =~= Seq::<SpecOp>::empty());
        }
        Ok(Some(self.begin()))
    }

    /// Starts a flush of everything written so far.
    fn begin(&mut self) -> (ticket: Ticket)
        requires
            old(self).inv(),
            !old(self).failed,
            !old(self).waiting,
            !(old(self).stage is Idle),
        ensures
            final(self).inv(),
            !final(self).failed,
            final(self)@ == old(self)@,
            final(self).durable() == old(self).durable(),
            final(self).flushing() == old(self).flushing(),
            final(self).pending() == old(self).pending(),
            final(self).idle() == old(self).idle(),
    {
        let ghost d = self.disk.model();
        let pending = self.disk.flush_begin();
        self.waiting = true;
        self.serial = self.serial.wrapping_add(1);
        proof {
            let late = Set::<int>::empty();
            assert(Self::clear(late, self.layout, self.flushing@)) by {
                assert forall|i: int| 0 <= i < self.flushing@.len() implies late.disjoint(
                    set_int_range(
                        extent(#[trigger] self.flushing@[i]).addr as int,
                        extent(self.flushing@[i]).addr + extent(self.flushing@[i]).len,
                    ),
                ) by {}
            }
        }
        Ticket { serial: self.serial, pending }
    }

    /// With the log of the batch in flight on stable storage, points the
    /// head at it.
    fn write_new_head(&mut self, Ghost(allowed): Ghost<spec_fn(Crashed) -> bool>) -> (done: Result<(), StoreError>)
        requires
            old(self).inv(),
            !old(self).failed,
            old(self).stage is Log,
            !old(self).waiting,
            old(self).disk.model().holds(
                old(self).layout.log_at(old(self).half),
                log_in(old(self).disk.model().body, old(self).half, old(self).reach()),
            ),
            Self::held(old(self).disk.model(), old(self).durable@ + old(self).flushing@),
            forall|c: Crashed|
                (recovered(c) == Some(old(self).durable()) || recovered(c) == Some(
                    old(self).durable() + old(self).flushing(),
                )) ==> #[trigger] allowed(c),
        ensures
            final(self).inv(),
            match done {
                Ok(()) => {
                    &&& !final(self).failed
                    &&& final(self).stage is Head
                    &&& !final(self).waiting
                    &&& final(self)@ == old(self)@
                    &&& final(self).durable() == old(self).durable()
                    &&& final(self).flushing() == old(self).flushing()
                    &&& final(self).pending() == old(self).pending()
                },
                Err(_) => final(self).failed,
            },
    {
        let ghost d = self.disk.model();
        let ghost both = self.durable@ + self.flushing@;
        let reach = self.len + self.flen;
        let head = put_head(self.half, reach, self.fsum);
        let ghost moved = d.write_head(head@);
        proof {
            dec_head_inverts_enc(self.half, reach, self.fsum);
            assert(resolve_all(both, d.body) =~= self.durable() + self.flushing());
            assert forall|c: Crashed| moved.may_crash_to(c) implies #[trigger] allowed(c) by {
                if c.head == head@ {
                    held_history_recovers(moved, c, d.body, self.half, reach, both);
                } else {
                    held_history_recovers(moved, c, d.body, self.half, self.len, self.durable@);
                }
            }
        }
        if self.disk.write_head(head.as_slice(), Ghost(allowed)).is_err() {
            self.failed = true;
            return Err(StoreError::Io);
        }
        self.stage = Stage::Head;
        Ok(())
    }

    /// With the new head on stable storage, counts the batch in flight as
    /// durable.
    fn finish(&mut self)
        requires
            old(self).inv(),
            !old(self).failed,
            old(self).stage is Head,
            !old(self).waiting,
            old(self).disk.model().heads == set![old(self).disk.model().head],
        ensures
            final(self).inv(),
            !final(self).failed,
            final(self).idle(),
            final(self)@ == old(self)@,
            final(self).durable() == old(self).durable() + old(self).flushing(),
            final(self).flushing() == Seq::<SpecOp>::empty(),
            final(self).pending() == old(self).pending(),
    {
        let ghost body = self.disk.model().body;
        let ghost both = self.durable@ + self.flushing@;
        let ghost all = self.all();
        self.len = self.len + self.flen;
        self.sum = self.fsum;
        self.flen = 0;
        self.stage = Stage::Idle;
        proof {
            assert(resolve_all(both, body) =~= self.durable() + self.flushing());
            self.durable@ = both;
            self.flushing@ = Seq::empty();
            assert(self.all() =~= all);
            assert(self.flushing() =~= Seq::<SpecOp>::empty());
        }
    }

    /// After the flush that `seal_within` began: points the head at the
    /// batch and starts flushing the head. A stale `flushed` does nothing.
    pub fn publish_within(&mut self, flushed: Flushed, Ghost(allowed): Ghost<spec_fn(Crashed) -> bool>) -> (ticket:
        Result<Option<Ticket>, StoreError>)
        requires
            old(self).inv(),
            forall|c: Crashed|
                (recovered(c) == Some(old(self).durable()) || recovered(c) == Some(
                    old(self).durable() + old(self).flushing(),
                )) ==> #[trigger] allowed(c),
        ensures
            final(self).inv(),
            match ticket {
                Ok(_) => {
                    &&& !final(self).failed()
                    &&& final(self)@ == old(self)@
                    &&& final(self).durable() == old(self).durable()
                    &&& final(self).flushing() == old(self).flushing()
                    &&& final(self).pending() == old(self).pending()
                },
                Err(_) => final(self).failed(),
            },
    {
        if self.failed {
            return Err(StoreError::Io);
        }
        match self.stage {
            Stage::Log => {},
            _ => return Ok(None),
        }
        if !self.waiting || flushed.serial != self.serial {
            return Ok(None);
        }
        let Ok(done) = flushed.done else {
            self.failed = true;
            return Err(StoreError::Io);
        };
        let ghost d = self.disk.model();
        let ghost at = self.layout.log_at(self.half);
        proof {
            self.image.tree_is_replay(self.all(), d.body);
            self.flush_keeps_held();
            let late = d.late.unwrap();
            range_set_properties::<int>(at, at + self.reach());
            assert(late.disjoint(set_int_range(at, at + self.reach())));
            d.flushed_bytes_are_held(at, self.reach() as int);
            assert forall|i: int|
                0 <= i < self.flushing@.len() && extent(#[trigger] self.flushing@[i]).len > 0 implies d.flush_end().holds(
                extent(self.flushing@[i]).addr as int,
                extent(self.flushing@[i]).of(d.body),
            ) by {
                let e = extent(self.flushing@[i]);
                assert(self.flushing@[i] == self.all()[self.durable@.len() + i]);
                d.flushed_bytes_are_held(e.addr as int, e.len as int);
            }
            assert forall|i: int| 0 <= i < self.flushing@.len() implies extent(#[trigger] self.flushing@[i]).within(
                d.body.len(),
            ) by {
                assert(self.flushing@[i] == self.all()[self.durable@.len() + i]);
            }
        }
        self.disk.flush_end(done);
        self.waiting = false;
        assert(Self::held(self.disk.model(), self.durable@ + self.flushing@));
        self.write_new_head(Ghost(allowed))?;
        Ok(Some(self.begin()))
    }

    /// After the flush that `publish_within` began: the batch in flight is
    /// durable. A stale `flushed` does nothing.
    pub fn settle(&mut self, flushed: Flushed) -> (done: Result<(), StoreError>)
        requires
            old(self).inv(),
        ensures
            final(self).inv(),
            match done {
                Ok(()) => {
                    &&& !final(self).failed()
                    &&& final(self)@ == old(self)@
                    &&& final(self).pending() == old(self).pending()
                    &&& final(self).durable() + final(self).flushing() == old(self).durable() + old(self).flushing()
                },
                Err(_) => final(self).failed(),
            },
    {
        if self.failed {
            return Err(StoreError::Io);
        }
        match self.stage {
            Stage::Head => {},
            _ => return Ok(()),
        }
        if !self.waiting || flushed.serial != self.serial {
            return Ok(());
        }
        let Ok(done) = flushed.done else {
            self.failed = true;
            return Err(StoreError::Io);
        };
        let ghost d = self.disk.model();
        proof {
            self.flush_keeps_held();
            d.held_bytes_survive_flush(
                self.layout.log_at(self.half),
                log_in(d.body, self.half, self.reach()),
            );
            assert forall|i: int|
                0 <= i < (self.durable@ + self.flushing@).len() && extent(
                    #[trigger] (self.durable@ + self.flushing@)[i],
                ).len > 0 implies d.flush_end().holds(
                extent((self.durable@ + self.flushing@)[i]).addr as int,
                extent((self.durable@ + self.flushing@)[i]).of(d.body),
            ) by {
                let e = extent((self.durable@ + self.flushing@)[i]);
                d.held_bytes_survive_flush(e.addr as int, e.of(d.body));
            }
        }
        self.disk.flush_end(done);
        self.waiting = false;
        self.finish();
        proof {
            assert(self.durable() + self.flushing() =~= self.durable());
        }
        Ok(())
    }

    /// Finishes the batch in flight here and now, with flushes of its own.
    /// Tickets still out become stale.
    pub fn drain_within(&mut self, Ghost(allowed): Ghost<spec_fn(Crashed) -> bool>) -> (done: Result<(), StoreError>)
        requires
            old(self).inv(),
            forall|c: Crashed|
                (recovered(c) == Some(old(self).durable()) || recovered(c) == Some(
                    old(self).durable() + old(self).flushing(),
                )) ==> #[trigger] allowed(c),
        ensures
            final(self).inv(),
            match done {
                Ok(()) => {
                    &&& !final(self).failed()
                    &&& final(self).idle()
                    &&& final(self)@ == old(self)@
                    &&& final(self).durable() == old(self).durable() + old(self).flushing()
                    &&& final(self).flushing() == Seq::<SpecOp>::empty()
                    &&& final(self).pending() == old(self).pending()
                },
                Err(_) => final(self).failed(),
            },
    {
        if self.failed {
            return Err(StoreError::Io);
        }
        if let Stage::Log = self.stage {
            let ghost d = self.disk.model();
            if self.disk.sync().is_err() {
                self.failed = true;
                return Err(StoreError::Io);
            }
            proof {
                self.sync_keeps_held(d);
            }
            self.waiting = false;
            self.write_new_head(Ghost(allowed))?;
        }
        if let Stage::Head = self.stage {
            let ghost d = self.disk.model();
            if self.disk.sync().is_err() {
                self.failed = true;
                return Err(StoreError::Io);
            }
            proof {
                self.sync_keeps_held(d);
            }
            self.waiting = false;
            self.finish();
        } else {
            proof {
                assert(self.flushing() =~= Seq::<SpecOp>::empty());
                assert(self.durable() + self.flushing() =~= self.durable());
            }
        }
        Ok(())
    }

    /// Makes every operation applied so far durable before it returns.
    /// `allowed` is the caller's crash contract: recovery must see the
    /// durable history, alone or with the batch in flight, or with the
    /// pending operations too.
    pub fn commit_within(&mut self, Ghost(allowed): Ghost<spec_fn(Crashed) -> bool>) -> (done: Result<
        (),
        StoreError,
    >)
        requires
            old(self).inv(),
            forall|c: Crashed|
                (recovered(c) == Some(old(self).durable()) || recovered(c) == Some(
                    old(self).durable() + old(self).flushing(),
                ) || recovered(c) == Some(old(self).durable() + old(self).flushing() + old(self).pending()))
                    ==> #[trigger] allowed(c),
        ensures
            final(self).inv(),
            match done {
                Ok(()) => {
                    &&& !final(self).failed()
                    &&& final(self).idle()
                    &&& final(self)@ == old(self)@
                    &&& final(self).durable() == old(self).durable() + old(self).flushing() + old(self).pending()
                    &&& final(self).flushing() == Seq::<SpecOp>::empty()
                    &&& final(self).pending() == Seq::<SpecOp>::empty()
                },
                Err(_) => final(self).failed(),
            },
    {
        self.drain_within(Ghost(allowed))?;
        proof {
            assert(self.durable() + self.flushing() =~= self.durable());
        }
        // The ticket is dropped: the drain below does the flushing itself.
        let _ = self.seal_within(Ghost(allowed))?;
        proof {
            assert(self.durable() + self.flushing() + Seq::<SpecOp>::empty() =~= self.durable() + self.flushing());
        }
        self.drain_within(Ghost(allowed))
    }

    /// Replays a planned history into a fresh image and checks that it
    /// rebuilds the current tree. Returns the image, its encoded log, and
    /// the history. Touches nothing.
    fn rebuild(&self) -> (out: Result<(Image, Vec<u8>, Ghost<Seq<SpecStoredOp>>), StoreError>)
        requires
            self.inv(),
            !self.failed,
            self.stage is Idle,
        ensures
            match out {
                Ok((image, log, ops)) => {
                    let body = self.disk.model().body;
                    &&& image.inv(ops@, body)
                    &&& image.layout() == self.layout
                    &&& image.tree(body) == self@
                    &&& log@ == enc_log(ops@)
                    &&& all_encodable(ops@)
                    &&& log@.len() <= self.layout.room
                },
                Err(e) => e == StoreError::NoSpace || e == StoreError::BadPlan,
            },
    {
        let ghost body = self.disk.model().body;
        let ghost mine = self.durable@ + self.pending@;
        proof {
            assert(self.all() =~= mine);
            self.image.tree_is_replay(mine, body);
        }
        let steps = plan(self.image.fs());
        let mut image = Image::new(self.layout, Ghost(body));
        let mut made: Vec<Ino> = Vec::new();
        let mut log: Vec<u8> = Vec::new();
        let ghost mut ops = Seq::<SpecStoredOp>::empty();
        let mut n = 0;
        while n < steps.len()
            invariant
                n <= steps.len(),
                image.inv(ops, body),
                image.layout() == self.layout,
                all_encodable(ops),
                log@ == enc_log(ops),
                log@.len() <= self.layout.room,
                forall|i: Ino| #[trigger] image.tree(body).contains_key(i) ==> i == ROOT || made@.contains(i),
            decreases steps.len() - n,
        {
            let op = &steps[n];
            match op_len(op) {
                Some(len) if len as u64 <= self.layout.room - log.len() as u64 => {},
                _ => return Err(StoreError::NoSpace),
            }
            let ghost before = image.tree(body);
            let ghost known = made@;
            proof {
                image.tree_is_replay(ops, body);
                replay_wf(resolve_all(ops, body));
            }
            if image.absorb(op, Ghost(ops), Ghost(body)).is_err() {
                return Err(StoreError::BadPlan);
            }
            if let Op::Create { ino, .. } = op {
                made.push(*ino);
            }
            put_op(&mut log, op);
            proof {
                apply_adds_only_created(before, resolve(op@, body));
                assert forall|i: Ino| #[trigger] image.tree(body).contains_key(i) implies i == ROOT
                    || made@.contains(i) by {
                    assert(before.dom().union(created(resolve(op@, body))).contains(i));
                    if before.contains_key(i) && i != ROOT {
                        let k = choose|k: int| 0 <= k < known.len() && known[k] == i;
                        assert(made@[k] == i);
                    } else if i != ROOT {
                        assert(made@.last() == i);
                    }
                }
                if op@ is Write {
                    crate::wire::write_has_fixed_len(op@);
                }
                assert(ops.push(op@).drop_last() =~= ops);
                ops = ops.push(op@);
            }
            n += 1;
        }
        if !self.image.same_tree(&image, &made, Ghost(mine), Ghost(ops), Ghost(body)) {
            return Err(StoreError::BadPlan);
        }
        Ok((image, log, Ghost(ops)))
    }

    /// Replaces the log with a shorter one that rebuilds the same tree, and
    /// commits pending work with it. Blocks no longer referred to become
    /// free. `allowed` is the caller's crash contract: recovery must see
    /// the old durable history, or some history whose replay is the
    /// current tree.
    ///
    /// On `NoSpace` or `BadPlan` nothing has changed.
    pub fn checkpoint_within(&mut self, Ghost(allowed): Ghost<spec_fn(Crashed) -> bool>) -> (done: Result<
        (),
        StoreError,
    >)
        requires
            old(self).inv(),
            forall|c: Crashed|
                (recovered(c) == Some(old(self).durable()) || recovered(c) == Some(
                    old(self).durable() + old(self).flushing(),
                ) || (recovered(c) matches Some(history) && replay(history) == Some(old(self)@)))
                    ==> #[trigger] allowed(c),
        ensures
            final(self).inv(),
            match done {
                Ok(()) => {
                    &&& !final(self).failed()
                    &&& final(self).idle()
                    &&& final(self)@ == old(self)@
                    &&& replay(final(self).durable()) == Some(final(self)@)
                    &&& final(self).flushing() == Seq::<SpecOp>::empty()
                    &&& final(self).pending() == Seq::<SpecOp>::empty()
                },
                Err(StoreError::NoSpace) | Err(StoreError::BadPlan) => {
                    &&& !final(self).failed()
                    &&& final(self)@ == old(self)@
                    &&& final(self).durable() == old(self).durable() + old(self).flushing()
                    &&& final(self).pending() == old(self).pending()
                },
                Err(_) => final(self).failed(),
            },
    {
        if self.drain_within(Ghost(allowed)).is_err() {
            return Err(StoreError::Io);
        }
        self.switch(Ghost(allowed))
    }

    /// The checkpoint proper, with nothing in flight.
    fn switch(&mut self, Ghost(allowed): Ghost<spec_fn(Crashed) -> bool>) -> (done: Result<(), StoreError>)
        requires
            old(self).inv(),
            !old(self).failed,
            old(self).stage is Idle,
            forall|c: Crashed|
                (recovered(c) == Some(old(self).durable()) || (recovered(c) matches Some(history)
                    && replay(history) == Some(old(self)@))) ==> #[trigger] allowed(c),
        ensures
            final(self).inv(),
            match done {
                Ok(()) => {
                    &&& !final(self).failed()
                    &&& final(self).idle()
                    &&& final(self)@ == old(self)@
                    &&& replay(final(self).durable()) == Some(final(self)@)
                    &&& final(self).flushing() == Seq::<SpecOp>::empty()
                    &&& final(self).pending() == Seq::<SpecOp>::empty()
                },
                Err(StoreError::NoSpace) | Err(StoreError::BadPlan) => {
                    &&& !final(self).failed()
                    &&& final(self)@ == old(self)@
                    &&& final(self).durable() == old(self).durable()
                    &&& final(self).flushing() == old(self).flushing()
                    &&& final(self).pending() == old(self).pending()
                },
                Err(_) => final(self).failed(),
            },
    {
        let (image, log, Ghost(ops)) = self.rebuild()?;
        let other = 1 - self.half;
        let at = self.log_at(other);
        let ghost live_at = self.layout.log_at(self.half);
        let ghost idle = self.disk.model();
        let ghost (durable, pending) = (self.durable@, self.pending@);
        let ghost live = log_in(idle.body, self.half, self.len);
        assert(self.all() =~= durable + pending);
        let ghost written = idle.write(at as int, log@);
        proof {
            dec_log_inverts_enc(ops);
            Self::log_write_keeps(idle, self.image, durable, pending, self.layout, at as int, log@);
            idle.held_bytes_survive_write(live_at, live, at as int, log@);
            assert forall|c: Crashed| written.may_crash_to(c) implies #[trigger] allowed(c) by {
                held_history_recovers(written, c, idle.body, self.half, self.len, durable);
            }
        }
        if self.disk.write(at, log.as_slice(), Ghost(allowed)).is_err() {
            self.failed = true;
            return Err(StoreError::Io);
        }
        if self.disk.sync().is_err() {
            self.failed = true;
            return Err(StoreError::Io);
        }
        let len = log.len() as u64;
        let sum = mix_more(START, log.as_slice());
        let head = put_head(other, len, sum);
        let ghost body = written.body;
        let ghost synced = written.sync();
        let ghost moved = synced.write_head(head@);
        proof {
            dec_head_inverts_enc(other, len, sum);
            image.tree_is_replay(ops, idle.body);
            assert forall|i: int| image.marked(i) implies idle.body[i] == body[i] by {
                assert(image.layout().in_data(i));
            }
            image.ignores_unmarked(ops, idle.body, body);
            written.held_bytes_read_back(live_at, live);
            assert(log_in(body, self.half, self.len) =~= live);
            assert(log_in(body, other, len) =~= log@);
            written.synced_bytes_are_held(live_at, self.len as int);
            written.synced_bytes_are_held(at as int, len as int);
            Self::sync_holds_all(written, image, ops);
            Self::sync_holds_all(written, self.image, durable + pending);
            assert(Self::held(moved, ops));
            assert(Self::held(moved, durable)) by {
                assert forall|i: int| 0 <= i < durable.len() implies durable[i] == (durable + pending)[i] by {}
            }
            assert forall|c: Crashed| moved.may_crash_to(c) implies #[trigger] allowed(c) by {
                if c.head == head@ {
                    held_history_recovers(moved, c, body, other, len, ops);
                    image.tree_is_replay(ops, body);
                } else {
                    held_history_recovers(moved, c, body, self.half, self.len, durable);
                }
            }
            moved.synced_bytes_are_held(at as int, len as int);
            Self::sync_holds_all(moved, image, ops);
        }
        if self.disk.write_head(head.as_slice(), Ghost(allowed)).is_err() {
            self.failed = true;
            return Err(StoreError::Io);
        }
        if self.disk.sync().is_err() {
            self.failed = true;
            return Err(StoreError::Io);
        }
        self.image = image;
        self.half = other;
        self.len = len;
        self.sum = sum;
        self.pend.clear();
        proof {
            self.durable@ = ops;
            self.pending@ = Seq::empty();
            assert(self.all() =~= ops);
            assert(self.flushing() =~= Seq::<SpecOp>::empty());
            assert(self.pending() =~= Seq::<SpecOp>::empty());
            self.image.tree_is_replay(ops, body);
        }
        Ok(())
    }

    pub fn read(&self, ino: Ino, off: u64, len: usize) -> (data: Result<Vec<u8>, StoreError>)
        requires
            self.inv(),
        ensures
            match data {
                Ok(data) => read(self@, ino, off as nat, len as nat) == Ok::<Seq<u8>, Error>(data@),
                Err(StoreError::Fs(e)) => !self.failed() ==> read(self@, ino, off as nat, len as nat) == Err::<
                    Seq<u8>,
                    Error,
                >(e),
                Err(_) => true,
            },
    {
        if self.failed {
            return Err(StoreError::Io);
        }
        match self.image.read(&self.disk, ino, off, len, Ghost(self.all())) {
            Ok(data) => Ok(data),
            Err(ReadError::Fs(e)) => Err(StoreError::Fs(e)),
            Err(ReadError::Io) => Err(StoreError::Io),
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

    /// `write_run_within` under the tightest contract.
    pub fn write_run(&mut self, ino: Ino, off: u64, data: &[u8], mtime: u64) -> (done: Result<usize, StoreError>)
        requires
            old(self).inv(),
            data.len() > 0,
        ensures
            final(self).inv(),
    {
        let ghost (durable, flushing) = (self.durable(), self.flushing());
        self.write_run_within(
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
        self.seal_within(Ghost(|c: Crashed| recovered(c) == Some(durable) || recovered(c) == Some(durable + flushing)))
    }

    /// `publish_within` under the tightest contract.
    pub fn publish(&mut self, flushed: Flushed) -> (ticket: Result<Option<Ticket>, StoreError>)
        requires
            old(self).inv(),
        ensures
            final(self).inv(),
    {
        let ghost (durable, flushing) = (self.durable(), self.flushing());
        self.publish_within(
            flushed,
            Ghost(|c: Crashed| recovered(c) == Some(durable) || recovered(c) == Some(durable + flushing)),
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
        let ghost (durable, flushing, pending) = (self.durable(), self.flushing(), self.pending());
        self.commit_within(
            Ghost(
                |c: Crashed|
                    recovered(c) == Some(durable) || recovered(c) == Some(durable + flushing) || recovered(c)
                        == Some(durable + flushing + pending),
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

    pub fn lookup(&self, dir: Ino, name: &[u8]) -> (found: Result<Ino, StoreError>)
        requires
            self.inv(),
        ensures
            !self.failed() ==> match found {
                Ok(ino) => lookup(self@, Link { dir, name: name@ }) == Ok::<Ino, Error>(ino),
                Err(StoreError::Fs(e)) => lookup(self@, Link { dir, name: name@ }) == Err::<Ino, Error>(e),
                Err(_) => false,
            },
    {
        if self.failed {
            return Err(StoreError::Io);
        }
        match self.image.lookup(dir, name, Ghost(self.all()), Ghost(self.disk.model().body)) {
            Ok(ino) => Ok(ino),
            Err(e) => Err(StoreError::Fs(e)),
        }
    }

    /// Bytes of log on the device.
    pub fn committed(&self) -> u64 {
        self.len
    }

    pub fn data_blocks(&self) -> u64 {
        self.layout.blocks
    }

    pub fn free_blocks(&self) -> u64 {
        self.image.free_blocks()
    }

    pub fn fs(&self) -> &Fs {
        self.image.fs()
    }

    fn log_at(&self, half: u64) -> (at: u64)
        requires
            self.inv(),
            !self.failed,
            half <= 1,
        ensures
            at == self.layout.log_at(half),
            at + self.layout.room <= self.layout.data_at <= self.disk.model().body.len(),
    {
        proof {
            self.image.tree_is_replay(self.all(), self.disk.model().body);
        }
        if half == 0 {
            0
        } else {
            self.layout.room
        }
    }

    /// What is held before a flush ends is held after it.
    proof fn flush_keeps_held(&self)
        requires
            self.inv(),
            !self.failed,
            self.waiting,
        ensures
            ({
                let d = self.disk.model();
                let e = d.flush_end();
                &&& e.body == d.body
                &&& e.heads == set![d.head]
                &&& e.holds(self.layout.log_at(self.half), log_in(d.body, self.half, self.len))
                &&& Self::held(e, self.durable@)
            }),
    {
        let d = self.disk.model();
        d.held_bytes_survive_flush(self.layout.log_at(self.half), log_in(d.body, self.half, self.len));
        assert forall|i: int|
            0 <= i < self.durable@.len() && extent(#[trigger] self.durable@[i]).len > 0 implies d.flush_end().holds(
            extent(self.durable@[i]).addr as int,
            extent(self.durable@[i]).of(d.body),
        ) by {
            d.held_bytes_survive_flush(extent(self.durable@[i]).addr as int, extent(self.durable@[i]).of(d.body));
        }
    }

    /// After a sync from device state `d`, the log and every extent the
    /// durable and in-flight histories refer to are held.
    proof fn sync_keeps_held(&self, d: DiskView)
        requires
            !self.failed,
            self.inv_on(d),
        ensures
            ({
                let s = d.sync();
                let at = self.layout.log_at(self.half);
                &&& s.holds(at, log_in(d.body, self.half, self.len))
                &&& s.holds(at, log_in(d.body, self.half, self.reach()))
                &&& Self::held(s, self.durable@)
                &&& Self::held(s, self.durable@ + self.flushing@)
            }),
    {
        let all = self.all();
        let both = self.durable@ + self.flushing@;
        self.image.tree_is_replay(all, d.body);
        Self::sync_holds_all(d, self.image, all);
        d.synced_bytes_are_held(self.layout.log_at(self.half), self.len as int);
        d.synced_bytes_are_held(self.layout.log_at(self.half), self.reach() as int);
        assert forall|i: int| 0 <= i < both.len() implies both[i] == all[i] by {}
        assert forall|i: int| 0 <= i < self.durable@.len() implies self.durable@[i] == all[i] by {}
    }

    /// A data write to blocks that were free leaves the invariant standing
    /// and every history reading as before. Any crash of the device after
    /// it recovers the durable history, alone or with the batch in flight.
    /// `before` is the image before the blocks were taken.
    proof fn data_write_keeps_flight(&self, before: Image, at: int, data: Seq<u8>)
        requires
            !self.failed,
            self.inv(),
            before.inv(self.all(), self.disk.model().body),
            self.image.same_fs(&before),
            before.layout() == self.layout,
            self.layout.in_data(at),
            0 <= at,
            at + data.len() <= self.disk.model().body.len(),
            data.len() > 0,
            forall|a: int| at <= a < at + data.len() ==> !before.marked(a),
        ensures
            ({
                let d = self.disk.model();
                let w = d.write(at, data);
                &&& self.inv_on(w)
                &&& self.image.tree(w.body) == self.image.tree(d.body)
                &&& resolve_all(self.durable@, w.body) == resolve_all(self.durable@, d.body)
                &&& resolve_all(self.flushing@, w.body) == resolve_all(self.flushing@, d.body)
                &&& resolve_all(self.pending@, w.body) == resolve_all(self.pending@, d.body)
                &&& forall|c: Crashed|
                    w.may_crash_to(c) ==> recovered(c) == Some(resolve_all(self.durable@, d.body)) || #[trigger] recovered(c)
                        == Some(resolve_all(self.durable@ + self.flushing@, d.body))
            }),
    {
        let d = self.disk.model();
        let w = d.write(at, data);
        let (durable, flushing, pending) = (self.durable@, self.flushing@, self.pending@);
        let rest = flushing + pending;
        let both = durable + flushing;
        let log_at = self.layout.log_at(self.half);
        let reach = self.reach();
        assert(self.all() =~= durable + rest);
        assert(self.all() =~= both + pending);
        before.tree_is_replay(self.all(), d.body);
        Self::data_write_keeps(d, before, self.image, durable, rest, self.layout, self.half, self.len, at, data);
        assert(resolve_all(flushing, w.body) =~= resolve_all(flushing, d.body)) by {
            assert(resolve_all(rest, w.body).subrange(0, flushing.len() as int) =~= resolve_all(flushing, w.body));
            assert(resolve_all(rest, d.body).subrange(0, flushing.len() as int) =~= resolve_all(flushing, d.body));
        }
        assert(resolve_all(pending, w.body) =~= resolve_all(pending, d.body)) by {
            assert(resolve_all(rest, w.body).skip(flushing.len() as int) =~= resolve_all(pending, w.body));
            assert(resolve_all(rest, d.body).skip(flushing.len() as int) =~= resolve_all(pending, d.body));
        }
        assert(log_in(w.body, self.half, reach) =~= log_in(d.body, self.half, reach));
        match self.stage {
            Stage::Idle => {
                assert forall|c: Crashed| w.may_crash_to(c) implies recovered(c) == Some(resolve_all(durable, d.body)) by {
                    held_history_recovers(w, c, d.body, self.half, self.len, durable);
                }
            },
            Stage::Log => {
                assert forall|c: Crashed| w.may_crash_to(c) implies recovered(c) == Some(resolve_all(durable, d.body)) by {
                    held_history_recovers(w, c, d.body, self.half, self.len, durable);
                }
                if let Some(late) = d.late {
                    let run = set_int_range(at, at + data.len());
                    range_set_properties::<int>(at, at + data.len());
                    assert forall|i: int| 0 <= i < flushing.len() implies late.union(run).disjoint(
                        set_int_range(
                            extent(#[trigger] flushing[i]).addr as int,
                            extent(flushing[i]).addr + extent(flushing[i]).len,
                        ),
                    ) by {
                        let e = extent(flushing[i]);
                        range_set_properties::<int>(e.addr as int, e.addr + e.len);
                        assert(flushing[i] == self.all()[durable.len() + i]);
                        assert forall|a: int| e.addr <= a < e.addr + e.len implies !run.contains(a) by {
                            assert(before.allowed()(a));
                        }
                    }
                }
            },
            Stage::Head => {
                Self::data_write_keeps(d, before, self.image, both, pending, self.layout, self.half, reach, at, data);
                assert forall|c: Crashed| w.may_crash_to(c) implies recovered(c) == Some(resolve_all(durable, d.body))
                    || #[trigger] recovered(c) == Some(resolve_all(both, d.body)) by {
                    if c.head == d.head {
                        held_history_recovers(w, c, d.body, self.half, reach, both);
                    } else {
                        held_history_recovers(w, c, d.body, self.half, self.len, durable);
                    }
                }
            },
        }
    }

    /// Writing below the data region disturbs nothing the histories or the
    /// tree refer to.
    proof fn log_write_keeps(
        d: DiskView,
        image: Image,
        durable: Seq<SpecStoredOp>,
        pending: Seq<SpecStoredOp>,
        layout: Layout,
        at: int,
        data: Seq<u8>,
    )
        requires
            image.inv(durable + pending, d.body),
            image.layout() == layout,
            Self::held(d, durable),
            0 <= at,
            at + data.len() <= layout.data_at,
        ensures
            ({
                let w = d.write(at, data);
                &&& w.body.len() == d.body.len()
                &&& image.inv(durable + pending, w.body)
                &&& image.tree(w.body) == image.tree(d.body)
                &&& resolve_all(durable, w.body) == resolve_all(durable, d.body)
                &&& resolve_all(pending, w.body) == resolve_all(pending, d.body)
                &&& forall|i: int|
                    0 <= i < durable.len() ==> extent(#[trigger] durable[i]).within(d.body.len()) && (extent(
                        durable[i],
                    ).len > 0 ==> w.holds(extent(durable[i]).addr as int, extent(durable[i]).of(d.body)))
            }),
    {
        let ops = durable + pending;
        let w = d.write(at, data);
        image.tree_is_replay(ops, d.body);
        assert(w.body.len() == d.body.len());
        assert forall|i: int| image.marked(i) implies d.body[i] == w.body[i] by {
            assert(image.layout().in_data(i));
        }
        image.ignores_unmarked(ops, d.body, w.body);
        assert(resolve_all(durable, w.body) =~= resolve_all(durable, d.body)) by {
            assert(resolve_all(ops, w.body).subrange(0, durable.len() as int) =~= resolve_all(durable, w.body));
            assert(resolve_all(ops, d.body).subrange(0, durable.len() as int) =~= resolve_all(durable, d.body));
        }
        assert(resolve_all(pending, w.body) =~= resolve_all(pending, d.body)) by {
            assert(resolve_all(ops, w.body).skip(durable.len() as int) =~= resolve_all(pending, w.body));
            assert(resolve_all(ops, d.body).skip(durable.len() as int) =~= resolve_all(pending, d.body));
        }
        assert forall|i: int| 0 <= i < durable.len() && extent(#[trigger] durable[i]).len > 0 implies w.holds(
            extent(durable[i]).addr as int,
            extent(durable[i]).of(d.body),
        ) by {
            let e = extent(durable[i]);
            assert(durable[i] == ops[i]);
            assert(image.allowed()(e.addr as int));
            assert(image.layout().in_data(e.addr as int));
            d.held_bytes_survive_write(e.addr as int, e.of(d.body), at, data);
        }
    }

    /// After a sync, every extent the image's history refers to is held.
    proof fn sync_holds_all(d: DiskView, image: Image, ops: Seq<SpecStoredOp>)
        requires
            image.inv(ops, d.body),
        ensures
            Self::held(d.sync(), ops),
    {
        image.tree_is_replay(ops, d.body);
        assert forall|i: int| 0 <= i < ops.len() && extent(#[trigger] ops[i]).len > 0 implies d.sync().holds(
            extent(ops[i]).addr as int,
            extent(ops[i]).of(d.body),
        ) by {
            d.synced_bytes_are_held(extent(ops[i]).addr as int, extent(ops[i]).len as int);
        }
    }

    /// Writing `data` where `before` had no marks disturbs nothing: the
    /// image, both histories, the log and every durable extent stay as they
    /// were. `image` is `before` with more marks.
    proof fn data_write_keeps(
        d: DiskView,
        before: Image,
        image: Image,
        durable: Seq<SpecStoredOp>,
        pending: Seq<SpecStoredOp>,
        layout: Layout,
        half: u64,
        len: u64,
        at: int,
        data: Seq<u8>,
    )
        requires
            before.inv(durable + pending, d.body),
            image.inv(durable + pending, d.body),
            image.same_fs(&before),
            before.layout() == layout,
            layout == Layout::of(d.body.len()),
            layout.data_at == 2 * layout.room,
            half <= 1,
            len <= layout.room,
            d.holds(layout.log_at(half), log_in(d.body, half, len)),
            Self::held(d, durable),
            0 <= at,
            at + data.len() <= d.body.len(),
            data.len() > 0,
            layout.in_data(at),
            forall|a: int| at <= a < at + data.len() ==> !before.marked(a),
        ensures
            ({
                let w = d.write(at, data);
                &&& w.body.len() == d.body.len()
                &&& image.inv(durable + pending, w.body)
                &&& image.tree(w.body) == image.tree(d.body)
                &&& resolve_all(durable, w.body) == resolve_all(durable, d.body)
                &&& resolve_all(pending, w.body) == resolve_all(pending, d.body)
                &&& log_in(w.body, half, len) == log_in(d.body, half, len)
                &&& w.holds(layout.log_at(half), log_in(d.body, half, len))
                &&& Self::held(w, durable)
                &&& forall|i: int|
                    0 <= i < durable.len() ==> extent(#[trigger] durable[i]).within(d.body.len()) && (extent(
                        durable[i],
                    ).len > 0 ==> w.holds(extent(durable[i]).addr as int, extent(durable[i]).of(d.body)))
            }),
    {
        let ops = durable + pending;
        let w = d.write(at, data);
        before.tree_is_replay(ops, d.body);
        assert(w.body.len() == d.body.len());
        assert forall|i: int| before.marked(i) implies d.body[i] == w.body[i] by {
            assert(before.layout().in_data(i));
        }
        image.ignores_fresh(&before, ops, d.body, w.body);
        assert(resolve_all(durable, w.body) =~= resolve_all(durable, d.body)) by {
            assert(resolve_all(ops, w.body).subrange(0, durable.len() as int) =~= resolve_all(durable, w.body));
            assert(resolve_all(ops, d.body).subrange(0, durable.len() as int) =~= resolve_all(durable, d.body));
        }
        assert(resolve_all(pending, w.body) =~= resolve_all(pending, d.body)) by {
            assert(resolve_all(ops, w.body).skip(durable.len() as int) =~= resolve_all(pending, w.body));
            assert(resolve_all(ops, d.body).skip(durable.len() as int) =~= resolve_all(pending, d.body));
        }
        d.held_bytes_survive_write(layout.log_at(half), log_in(d.body, half, len), at, data);
        w.held_bytes_read_back(layout.log_at(half), log_in(d.body, half, len));
        assert forall|i: int| 0 <= i < durable.len() && extent(#[trigger] durable[i]).len > 0 implies w.holds(
            extent(durable[i]).addr as int,
            extent(durable[i]).of(d.body),
        ) && extent(durable[i]).of(w.body) == extent(durable[i]).of(d.body) by {
            let e = extent(durable[i]);
            assert(durable[i] == ops[i]);
            // An overlap would be a byte both marked and not.
            let a = if e.addr > at {
                e.addr as int
            } else {
                at
            };
            if !(at + data.len() <= e.addr || e.addr + e.len <= at) {
                assert(before.allowed()(a));
            }
            d.held_bytes_survive_write(e.addr as int, e.of(d.body), at, data);
            w.held_bytes_read_back(e.addr as int, e.of(d.body));
        }
    }
}

} // verus!
