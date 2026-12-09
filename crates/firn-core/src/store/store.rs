use super::error::StoreError;
use super::image::Image;
use super::layout::Layout;
use crate::disk::{Crashed, Disk, DiskView, Done, Extent, IoError, Pending};
use crate::hash::Hasher;
#[cfg(verus_keep_ghost)]
use crate::hash::{blake3, no_collision};
#[cfg(verus_keep_ghost)]
use crate::model::{
    apply, apply_adds_only_created, created, file_at, init, lookup, read, replay, replay_wf,
};
use crate::model::{Error, Ino, Op, Tree, BLOCK, FILE_MAX};
#[cfg(verus_keep_ghost)]
use crate::model::{Link, SpecOp, ROOT};
#[cfg(verus_keep_ghost)]
use crate::stored::{covered, extent, resolve, resolve_all};
use crate::stored::{SpecStoredOp, StoredOp};
use crate::tree::{plan, Fs, ReadError};
#[cfg(verus_keep_ghost)]
use crate::wire::{
    all_encodable, dec_head, dec_head_inverts_enc, dec_log, dec_op, enc_head, enc_log, encodable,
};
#[cfg(verus_keep_ghost)]
use crate::wire::{dec_inverts_enc_op, dec_log_concat, dec_log_inverts_enc, enc_log_concat};
use crate::wire::{get_head, get_op, op_len, put_head, put_op, Head, WRITE_LEN};
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::set_lib::{range_set_properties, set_int_range};
use vstd::slice::slice_subrange;

verus! {

/// The first `len` bytes of the log in `half`.
pub open spec fn log_in(body: Seq<u8>, half: u64, len: u64) -> Seq<u8> {
    let at = Layout::of(body.len()).log_at(half);
    body.subrange(at, at + len)
}

/// The log in `half` between two lengths.
pub open spec fn tail_in(body: Seq<u8>, half: u64, from: u64, to: u64) -> Seq<u8> {
    let at = Layout::of(body.len()).log_at(half);
    body.subrange(at + from, at + to)
}

/// The data a run of operations refers to, end to end in log order.
pub open spec fn batch_data(ops: Seq<SpecStoredOp>, body: Seq<u8>) -> Seq<u8>
    decreases ops.len(),
{
    if ops.len() == 0 {
        Seq::empty()
    } else {
        batch_data(ops.drop_last(), body) + extent(ops.last()).of(body)
    }
}

pub open spec fn fit(ops: Seq<SpecStoredOp>, size: nat) -> bool {
    forall|i: int| 0 <= i < ops.len() ==> extent(#[trigger] ops[i]).within(size)
}

/// The history a head stands for, if the device bears it out: the log
/// hashes to what the head says, and so does the data of the batch the
/// head commits. The log before the batch was durable when the head was
/// written, so its data is not hashed again.
pub open spec fn accepted(h: Head, body: Seq<u8>) -> Option<Seq<SpecOp>> {
    if h.size == body.len() && h.flags == 0 && h.half <= 1 && h.safe <= h.len <= Layout::of(body.len()).room
        && blake3(log_in(body, h.half, h.len)) == h.log {
        match (dec_log(log_in(body, h.half, h.safe)), dec_log(tail_in(body, h.half, h.safe, h.len))) {
            (Some(old), Some(new)) => if fit(new, body.len()) && blake3(batch_data(new, body)) == h.data {
                Some(resolve_all(old + new, body))
            } else {
                None
            },
            _ => None,
        }
    } else {
        None
    }
}

/// The history recovery reads from a crashed device: that of the newer
/// head if the device bears it out, else that of the older one.
pub open spec fn recovered(c: Crashed) -> Option<Seq<SpecOp>> {
    match (dec_head(c.head[0]), dec_head(c.head[1])) {
        (Some(x), Some(y)) => {
            let (newer, older) = if x.seq >= y.seq {
                (x, y)
            } else {
                (y, x)
            };
            match accepted(newer, c.body) {
                Some(history) => Some(history),
                None => accepted(older, c.body),
            }
        },
        (Some(x), None) => accepted(x, c.body),
        (None, Some(y)) => accepted(y, c.body),
        (None, None) => None,
    }
}

/// Every extent `stored` refers to is on stable storage.
spec fn held(d: DiskView, stored: Seq<SpecStoredOp>) -> bool {
    forall|i: int|
        0 <= i < stored.len() ==> extent(#[trigger] stored[i]).within(d.body.len()) && (extent(stored[i]).len > 0
            ==> d.holds(extent(stored[i]).addr as int, extent(stored[i]).of(d.body)))
}

spec fn older(found: Seq<u8>, head: Head) -> bool {
    dec_head(found) matches Some(other) ==> other.seq < head.seq
}

/// `head` sits intact in `slot`, and all it names is on stable storage:
/// its log, and the data of `base`, then of `last`, the batch it committed.
spec fn settled(d: DiskView, slot: u64, head: Head, base: Seq<SpecStoredOp>, last: Seq<SpecStoredOp>) -> bool {
    let layout = Layout::of(d.body.len());
    &&& d.wf()
    &&& slot <= 1
    &&& head.size == d.body.len()
    &&& head.flags == 0
    &&& head.half <= 1
    &&& head.safe <= head.len <= layout.room
    &&& dec_head(d.head[slot as int]) == Some(head)
    &&& d.stable_head[slot as int] == d.head[slot as int]
    &&& d.holds(layout.log_at(head.half), log_in(d.body, head.half, head.len))
    &&& head.log == blake3(log_in(d.body, head.half, head.len))
    &&& dec_log(log_in(d.body, head.half, head.safe)) == Some(base)
    &&& dec_log(tail_in(d.body, head.half, head.safe, head.len)) == Some(last)
    &&& head.data == blake3(batch_data(last, d.body))
    &&& held(d, base + last)
}

/// `next` is written to the other slot. If a crash leaves it and the
/// device bears it out, it stands for `old`, whose data is on stable
/// storage, then `new`.
spec fn proposed(
    d: DiskView,
    slot: u64,
    head: Head,
    next: Head,
    old: Seq<SpecStoredOp>,
    new: Seq<SpecStoredOp>,
) -> bool {
    let layout = Layout::of(d.body.len());
    &&& next.seq > head.seq
    &&& next.size == d.body.len()
    &&& next.flags == 0
    &&& next.half <= 1
    &&& next.safe <= next.len <= layout.room
    &&& layout.log_at(next.half) + next.len <= d.body.len()
    &&& d.head[1 - slot] == enc_head(next)
    &&& older(d.stable_head[1 - slot], head)
    &&& next.log == blake3(log_in(d.body, next.half, next.len))
    &&& dec_log(log_in(d.body, next.half, next.safe)) == Some(old)
    &&& dec_log(tail_in(d.body, next.half, next.safe, next.len)) == Some(new)
    &&& fit(new, d.body.len())
    &&& next.data == blake3(batch_data(new, d.body))
    &&& held(d, old)
}

proof fn batch_len(ops: Seq<SpecStoredOp>, a: Seq<u8>, b: Seq<u8>)
    requires
        a.len() == b.len(),
        fit(ops, a.len()),
    ensures
        batch_data(ops, a).len() == batch_data(ops, b).len(),
    decreases ops.len(),
{
    if ops.len() > 0 {
        assert(extent(ops.last()) == extent(ops[ops.len() - 1]));
        assert forall|i: int| 0 <= i < ops.drop_last().len() implies extent(#[trigger] ops.drop_last()[i]).within(
            a.len(),
        ) by {
            assert(ops.drop_last()[i] == ops[i]);
        }
        batch_len(ops.drop_last(), a, b);
    }
}

/// Two bodies that agree on every extent of `ops` give the same batch
/// data and the same model operations.
proof fn same_extents_same_batch(ops: Seq<SpecStoredOp>, a: Seq<u8>, b: Seq<u8>)
    requires
        forall|i: int| 0 <= i < ops.len() ==> extent(#[trigger] ops[i]).of(a) == extent(ops[i]).of(b),
    ensures
        batch_data(ops, a) == batch_data(ops, b),
        resolve_all(ops, a) == resolve_all(ops, b),
    decreases ops.len(),
{
    assert(resolve_all(ops, a) =~= resolve_all(ops, b));
    if ops.len() > 0 {
        assert(ops.last() == ops[ops.len() - 1]);
        assert forall|i: int| 0 <= i < ops.drop_last().len() implies extent(#[trigger] ops.drop_last()[i]).of(a)
            == extent(ops.drop_last()[i]).of(b) by {
            assert(ops.drop_last()[i] == ops[i]);
        }
        same_extents_same_batch(ops.drop_last(), a, b);
    }
}

/// The converse: the extents have known lengths, so equal batch data
/// splits into equal extents.
proof fn same_batch_same_extents(ops: Seq<SpecStoredOp>, a: Seq<u8>, b: Seq<u8>)
    requires
        a.len() == b.len(),
        fit(ops, a.len()),
        batch_data(ops, a) == batch_data(ops, b),
    ensures
        forall|i: int| 0 <= i < ops.len() ==> extent(#[trigger] ops[i]).of(a) == extent(ops[i]).of(b),
    decreases ops.len(),
{
    if ops.len() > 0 {
        let front = ops.drop_last();
        let e = extent(ops.last());
        assert(ops.last() == ops[ops.len() - 1]);
        assert forall|i: int| 0 <= i < front.len() implies extent(#[trigger] front[i]).within(a.len()) by {
            assert(front[i] == ops[i]);
        }
        batch_len(front, a, b);
        let (x, y) = (batch_data(front, a), batch_data(front, b));
        assert(x =~= (x + e.of(a)).subrange(0, x.len() as int));
        assert(y =~= (y + e.of(b)).subrange(0, y.len() as int));
        assert(e.of(a) =~= (x + e.of(a)).subrange(x.len() as int, (x + e.of(a)).len() as int));
        assert(e.of(b) =~= (y + e.of(b)).subrange(y.len() as int, (y + e.of(b)).len() as int));
        same_batch_same_extents(front, a, b);
        assert forall|i: int| 0 <= i < ops.len() implies extent(#[trigger] ops[i]).of(a) == extent(ops[i]).of(b) by {
            if i < front.len() {
                assert(front[i] == ops[i]);
            }
        }
    }
}

proof fn held_append(d: DiskView, a: Seq<SpecStoredOp>, b: Seq<SpecStoredOp>)
    requires
        held(d, a),
        held(d, b),
    ensures
        held(d, a + b),
{
    assert forall|i: int| 0 <= i < (a + b).len() implies extent(#[trigger] (a + b)[i]).within(d.body.len()) && (extent(
        (a + b)[i],
    ).len > 0 ==> d.holds(extent((a + b)[i]).addr as int, extent((a + b)[i]).of(d.body))) by {
        if i < a.len() {
            assert((a + b)[i] == a[i]);
        } else {
            assert((a + b)[i] == b[i - a.len()]);
        }
    }
}

/// How a history that ends in the first `n` of `ops` reads.
proof fn reads_split(kept: Seq<SpecStoredOp>, ops: Seq<SpecStoredOp>, n: int, body: Seq<u8>)
    requires
        0 <= n <= ops.len(),
    ensures
        resolve_all(kept + ops.take(n), body) == resolve_all(kept, body) + resolve_all(ops, body).take(n),
        resolve_all(ops.take(n), body) == resolve_all(ops, body).take(n),
        resolve_all(ops.take(n), body) + resolve_all(ops.skip(n), body) == resolve_all(ops, body),
{
    assert(resolve_all(kept + ops.take(n), body) =~= resolve_all(kept, body) + resolve_all(ops, body).take(n));
    assert(resolve_all(ops.take(n), body) =~= resolve_all(ops, body).take(n));
    assert(resolve_all(ops.take(n), body) + resolve_all(ops.skip(n), body) =~= resolve_all(ops, body));
}

/// A run of operations inside `all` reads the same from two bodies that
/// agree on every extent of `all`.
proof fn same_part(all: Seq<SpecStoredOp>, part: Seq<SpecStoredOp>, lo: int, a: Seq<u8>, b: Seq<u8>)
    requires
        0 <= lo,
        lo + part.len() <= all.len(),
        part == all.subrange(lo, lo + part.len()),
        forall|i: int| 0 <= i < all.len() ==> extent(#[trigger] all[i]).of(a) == extent(all[i]).of(b),
    ensures
        batch_data(part, a) == batch_data(part, b),
        resolve_all(part, a) == resolve_all(part, b),
{
    assert forall|i: int| 0 <= i < part.len() implies extent(#[trigger] part[i]).of(a) == extent(part[i]).of(b) by {
        assert(part[i] == all[lo + i]);
    }
    same_extents_same_batch(part, a, b);
}

/// A head whose log and data are on stable storage is accepted after any
/// crash, as the history it stands for.
proof fn held_head_accepted(d: DiskView, c: Crashed, slot: u64, head: Head, base: Seq<SpecStoredOp>, last: Seq<SpecStoredOp>)
    requires
        settled(d, slot, head, base, last),
        d.may_crash_to(c),
    ensures
        accepted(head, c.body) == Some(resolve_all(base + last, d.body)),
        dec_head(c.head[slot as int]) == Some(head),
{
    let body = d.body;
    let at = Layout::of(body.len()).log_at(head.half);
    let log = log_in(body, head.half, head.len);
    let ops = base + last;
    dec_head_inverts_enc(head);
    d.held_bytes_survive_crash(c, at, log);
    assert(log_in(c.body, head.half, head.len) == log);
    assert(log_in(c.body, head.half, head.safe) =~= log.subrange(0, head.safe as int));
    assert(log_in(body, head.half, head.safe) =~= log.subrange(0, head.safe as int));
    assert(tail_in(c.body, head.half, head.safe, head.len) =~= log.subrange(head.safe as int, head.len as int));
    assert(tail_in(body, head.half, head.safe, head.len) =~= log.subrange(head.safe as int, head.len as int));
    assert forall|i: int| 0 <= i < ops.len() implies extent(#[trigger] ops[i]).of(c.body) == extent(ops[i]).of(body) by {
        let e = extent(ops[i]);
        if e.len > 0 {
            d.held_bytes_survive_crash(c, e.addr as int, e.of(body));
        }
        assert(e.of(c.body) =~= e.of(body));
    }
    assert forall|i: int| 0 <= i < last.len() implies extent(#[trigger] last[i]).of(c.body) == extent(last[i]).of(body)
        && extent(last[i]).within(c.body.len()) by {
        assert(last[i] == ops[base.len() + i]);
    }
    same_extents_same_batch(last, c.body, body);
    same_extents_same_batch(ops, c.body, body);
}

/// If a proposed head is accepted after a crash, it is accepted as the
/// history it was written for. The digests say the log and the batch's
/// data are the bytes that were hashed, and nothing else has those digests.
proof fn accepted_is_intended(
    d: DiskView,
    c: Crashed,
    slot: u64,
    head: Head,
    next: Head,
    old: Seq<SpecStoredOp>,
    new: Seq<SpecStoredOp>,
)
    requires
        d.wf(),
        proposed(d, slot, head, next, old, new),
        d.may_crash_to(c),
        accepted(next, c.body) is Some,
    ensures
        accepted(next, c.body) == Some(resolve_all(old + new, d.body)),
{
    let body = d.body;
    let log = log_in(body, next.half, next.len);
    let ops = old + new;
    no_collision(log_in(c.body, next.half, next.len), log);
    assert(log_in(c.body, next.half, next.safe) =~= log.subrange(0, next.safe as int));
    assert(log_in(body, next.half, next.safe) =~= log.subrange(0, next.safe as int));
    assert(tail_in(c.body, next.half, next.safe, next.len) =~= log.subrange(next.safe as int, next.len as int));
    assert(tail_in(body, next.half, next.safe, next.len) =~= log.subrange(next.safe as int, next.len as int));
    no_collision(batch_data(new, c.body), batch_data(new, body));
    same_batch_same_extents(new, c.body, body);
    assert forall|i: int| 0 <= i < ops.len() implies extent(#[trigger] ops[i]).of(c.body) == extent(ops[i]).of(body) by {
        let e = extent(ops[i]);
        if i < old.len() {
            assert(ops[i] == old[i]);
            if e.len > 0 {
                d.held_bytes_survive_crash(c, e.addr as int, e.of(body));
            }
            assert(e.of(c.body) =~= e.of(body));
        } else {
            assert(ops[i] == new[i - old.len()]);
        }
    }
    same_extents_same_batch(ops, c.body, body);
}

/// Recovery takes the head in `slot` when the other slot holds no head,
/// an older one, or one the device does not bear out.
proof fn recovered_is(c: Crashed, slot: u64, head: Head, history: Seq<SpecOp>)
    requires
        slot <= 1,
        c.head.len() == 2,
        dec_head(c.head[slot as int]) == Some(head),
        accepted(head, c.body) == Some(history),
        dec_head(c.head[1 - slot]) matches Some(other) ==> other.seq < head.seq || accepted(other, c.body) is None,
    ensures
        recovered(c) == Some(history),
{
}

/// After any crash, recovery returns the settled history, or the proposed
/// one if a head for it was written.
proof fn crash_keeps_or_takes(
    d: DiskView,
    c: Crashed,
    slot: u64,
    head: Head,
    base: Seq<SpecStoredOp>,
    last: Seq<SpecStoredOp>,
    flight: Option<(Head, Seq<SpecStoredOp>, Seq<SpecStoredOp>)>,
)
    requires
        settled(d, slot, head, base, last),
        d.may_crash_to(c),
        match flight {
            None => d.head[1 - slot] == d.stable_head[1 - slot] && older(d.head[1 - slot], head),
            Some((next, old, new)) => proposed(d, slot, head, next, old, new),
        },
    ensures
        recovered(c) == Some(resolve_all(base + last, d.body)) || (flight matches Some((_, old, new)) && recovered(c)
            == Some(resolve_all(old + new, d.body))),
{
    held_head_accepted(d, c, slot, head, base, last);
    let kept = resolve_all(base + last, d.body);
    let found = c.head[1 - slot];
    assert(d.slot_may(0, c.head[0]) && d.slot_may(1, c.head[1]));
    match flight {
        None => {
            recovered_is(c, slot, head, kept);
        },
        Some((next, old, new)) => {
            dec_head_inverts_enc(next);
            if found == enc_head(next) {
                if accepted(next, c.body) is Some {
                    accepted_is_intended(d, c, slot, head, next, old, new);
                    assert(recovered(c) == accepted(next, c.body));
                } else {
                    recovered_is(c, slot, head, kept);
                }
            } else {
                recovered_is(c, slot, head, kept);
            }
        },
    }
}

/// Decodes a whole log.
fn decode(buf: &[u8]) -> (out: Option<(Vec<StoredOp>, Ghost<Seq<SpecStoredOp>>)>)
    ensures
        match out {
            Some((ops, shown)) => {
                &&& dec_log(buf@) == Some(shown@)
                &&& ops@.len() == shown@.len()
                &&& forall|i: int| 0 <= i < ops@.len() ==> (#[trigger] ops@[i])@ == shown@[i]
            },
            None => dec_log(buf@) is None,
        },
{
    let mut ops: Vec<StoredOp> = Vec::new();
    let ghost mut shown = Seq::<SpecStoredOp>::empty();
    let mut pos: usize = 0;
    proof {
        assert(buf@.skip(0) =~= buf@);
        if let Some(rest) = dec_log(buf@) {
            assert(shown + rest =~= rest);
        }
    }
    while pos < buf.len()
        invariant
            pos <= buf.len(),
            ops@.len() == shown.len(),
            forall|i: int| 0 <= i < ops@.len() ==> (#[trigger] ops@[i])@ == shown[i],
            dec_log(buf@) == match dec_log(buf@.skip(pos as int)) {
                Some(rest) => Some(shown + rest),
                None => None,
            },
        decreases buf.len() - pos,
    {
        let Some((op, next)) = get_op(buf, pos) else {
            return None;
        };
        proof {
            let rest = buf@.skip(pos as int);
            assert(rest.skip(next - pos) =~= buf@.skip(next as int));
            if let Some(tail) = dec_log(buf@.skip(next as int)) {
                assert(shown + (seq![op@] + tail) =~= shown.push(op@) + tail);
            }
            shown = shown.push(op@);
        }
        ops.push(op);
        pos = next;
    }
    proof {
        assert(shown + Seq::<SpecStoredOp>::empty() =~= shown);
    }
    Some((ops, Ghost(shown)))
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
    disk: D,
    image: Image,
    layout: Layout,
    /// The newest durable head, and the slot it is in.
    head: Head,
    slot: u64,
    /// Has been fed the committed log.
    log: Hasher,
    /// Whether a batch is in flight. If so, `next` is its head, written to
    /// the other slot, and `next_log` has been fed the log with the batch.
    flying: bool,
    next: Head,
    next_log: Hasher,
    /// Whether a ticket is out, and its serial. A ticket with another
    /// serial is stale: the store finished that flush some other way.
    waiting: bool,
    serial: u64,
    /// Encoded pending operations, in three runs. `held`: those whose
    /// data is on stable storage. `wait`: those whose data the flush in
    /// progress covers. `pend`: the rest.
    held: Vec<u8>,
    wait: Vec<u8>,
    pend: Vec<u8>,
    /// While `hashing`, `data` has been fed the data the operations in
    /// `pend` wrote, and may be fed `spare` bytes more. A head can commit
    /// those with a digest. Without it they wait for a flush.
    hashing: bool,
    spare: u64,
    budget: u64,
    data: Hasher,
    /// Set by the first I/O error. Nothing touches the device afterwards.
    failed: bool,
    /// The durable history is `base`, then `last`, the batch `head`
    /// committed.
    #[allow(dead_code)]
    base: Ghost<Seq<SpecStoredOp>>,
    #[allow(dead_code)]
    last: Ghost<Seq<SpecStoredOp>>,
    #[allow(dead_code)]
    flushing: Ghost<Seq<SpecStoredOp>>,
    #[allow(dead_code)]
    pending: Ghost<Seq<SpecStoredOp>>,
    /// How many operations of the batch in flight had their data on stable
    /// storage before its head was written.
    #[allow(dead_code)]
    cut: Ghost<nat>,
    /// How many pending operations `held` encodes, and `held` with `wait`.
    #[allow(dead_code)]
    sure: Ghost<nat>,
    #[allow(dead_code)]
    mark: Ghost<nat>,
}

/// Data a commit will hash to avoid a second flush, per batch. Hashing
/// costs time per byte and a flush costs time per commit. This is about
/// what one core hashes in the time of a device round trip.
pub const HASH_BUDGET: u64 = 128 * 1024;

impl<D: Disk> View for Store<D> {
    type V = Tree;

    closed spec fn view(&self) -> Tree {
        self.image.tree(self.disk.model().body)
    }
}

impl<D: Disk> Store<D> {
    /// Operations a crash cannot lose.
    pub closed spec fn durable(&self) -> Seq<SpecOp> {
        resolve_all(self.base@ + self.last@, self.disk.model().body)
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

    /// Pending operations whose data is already on stable storage, so a
    /// commit can take them without a digest.
    pub closed spec fn carried(&self) -> Seq<SpecOp> {
        resolve_all(self.pending@.take(self.sure@ as int), self.disk.model().body)
    }

    /// Nothing is in flight and no flush is in progress.
    pub closed spec fn idle(&self) -> bool {
        !self.flying && !self.waiting
    }

    /// The next seal takes every pending operation.
    pub closed spec fn ripe(&self) -> bool {
        self.hashing
    }

    pub closed spec fn device(&self) -> DiskView {
        self.disk.model()
    }

    spec fn kept(&self) -> Seq<SpecStoredOp> {
        self.base@ + self.last@
    }

    spec fn all(&self) -> Seq<SpecStoredOp> {
        self.kept() + self.flushing@ + self.pending@
    }

    /// End of the log once the batch in flight is counted.
    spec fn reach(&self) -> u64 {
        if self.flying {
            self.next.len
        } else {
            self.head.len
        }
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
        &&& self.layout == Layout::of(d.body.len())
        &&& self.image.layout() == self.layout
        &&& self.layout.data_at == 2 * self.layout.room
        &&& self.image.inv(self.all(), d.body)
        &&& settled(d, self.slot, self.head, self.base@, self.last@)
        &&& self.head.seq < u64::MAX
        &&& self.log.fed() == log_in(d.body, self.head.half, self.head.len)
        &&& dec_log(log_in(d.body, self.head.half, self.head.len)) == Some(self.kept())
        &&& self.reach() + self.held@.len() + self.wait@.len() + self.pend@.len() <= self.layout.room
        &&& self.sure@ <= self.mark@ <= self.pending@.len()
        &&& self.held@ == enc_log(self.pending@.take(self.sure@ as int))
        &&& self.wait@ == enc_log(self.pending@.subrange(self.sure@ as int, self.mark@ as int))
        &&& self.pend@ == enc_log(self.pending@.skip(self.mark@ as int))
        &&& all_encodable(self.pending@)
        &&& held(d, self.pending@.take(self.sure@ as int))
        &&& self.hashing ==> self.data.fed() == batch_data(self.pending@.skip(self.mark@ as int), d.body)
        &&& self.waiting == d.late is Some
        &&& match d.late {
            Some(late) => Self::clear(
                late,
                self.layout,
                self.flushing@ + self.pending@.subrange(self.sure@ as int, self.mark@ as int),
            ),
            None => self.sure@ == self.mark@,
        }
        &&& self.cut@ <= self.flushing@.len()
        &&& if self.flying {
            &&& proposed(
                d,
                self.slot,
                self.head,
                self.next,
                self.kept() + self.flushing@.take(self.cut@ as int),
                self.flushing@.skip(self.cut@ as int),
            )
            &&& self.next.seq == self.head.seq + 1
            &&& self.next.seq < u64::MAX
            &&& self.next.half == self.head.half
            &&& self.head.len <= self.next.safe
            &&& self.next_log.fed() == log_in(d.body, self.head.half, self.next.len)
        } else {
            &&& self.flushing@.len() == 0
            &&& d.head[1 - self.slot] == d.stable_head[1 - self.slot]
            &&& older(d.head[1 - self.slot], self.head)
        }
    }

    /// What a crash from device state `d` recovers, given `inv_on(d)`.
    proof fn crash_on(&self, d: DiskView, c: Crashed)
        requires
            self.inv_on(d),
            d.may_crash_to(c),
        ensures
            recovered(c) == Some(resolve_all(self.kept(), d.body)) || recovered(c) == Some(
                resolve_all(self.kept() + self.flushing@, d.body),
            ),
    {
        let (mid, new) = (self.flushing@.take(self.cut@ as int), self.flushing@.skip(self.cut@ as int));
        let flight = if self.flying {
            Some((self.next, self.kept() + mid, new))
        } else {
            None
        };
        crash_keeps_or_takes(d, c, self.slot, self.head, self.base@, self.last@, flight);
        assert(self.kept() + mid + new =~= self.kept() + self.flushing@);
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
        assert(resolve_all(self.kept() + self.flushing@, d.body) =~= self.durable() + self.flushing());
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
                &&& store.flushing() == Seq::<SpecOp>::empty()
                &&& store.pending() == Seq::<SpecOp>::empty()
                &&& store@ == init()
            },
    {
        if disk.sync().is_err() {
            return Err(StoreError::Io);
        }
        let layout = Layout::new(disk.capacity());
        let log = Hasher::new();
        let empty = log.digest();
        // Both slots name the empty log. The older one is what a torn
        // first commit falls back to.
        let size = disk.capacity();
        let before = Head { seq: 1, half: 0, len: 0, safe: 0, size, flags: 0, log: empty, data: empty };
        let head = Head { seq: 2, ..before };
        proof {
            dec_head_inverts_enc(before);
            dec_head_inverts_enc(head);
        }
        if disk.write_head(1, put_head(&before).as_slice(), Ghost(allowed)).is_err() {
            return Err(StoreError::Io);
        }
        if disk.write_head(0, put_head(&head).as_slice(), Ghost(allowed)).is_err() {
            return Err(StoreError::Io);
        }
        if disk.sync().is_err() {
            return Err(StoreError::Io);
        }
        let ghost body = disk.model().body;
        let store = Store {
            image: Image::new(layout, Ghost(body)),
            disk,
            layout,
            head,
            slot: 0,
            log,
            flying: false,
            next: head,
            next_log: Hasher::new(),
            waiting: false,
            serial: 0,
            held: Vec::new(),
            wait: Vec::new(),
            pend: Vec::new(),
            hashing: true,
            spare: HASH_BUDGET,
            budget: HASH_BUDGET,
            data: Hasher::new(),
            failed: false,
            base: Ghost(Seq::empty()),
            last: Ghost(Seq::empty()),
            flushing: Ghost(Seq::empty()),
            pending: Ghost(Seq::empty()),
            cut: Ghost(0),
            sure: Ghost(0),
            mark: Ghost(0),
        };
        proof {
            let d = store.disk.model();
            let none = Seq::<SpecStoredOp>::empty();
            assert(store.kept() =~= none);
            assert(store.all() =~= none);
            assert(log_in(body, 0, 0) =~= Seq::<u8>::empty());
            assert(tail_in(body, 0, 0, 0) =~= Seq::<u8>::empty());
            d.quiet_bytes_are_held(layout.log_at(0), 0);
            assert(store.durable() =~= Seq::<SpecOp>::empty());
            assert(store.flushing() =~= Seq::<SpecOp>::empty());
            assert(store.pending() =~= Seq::<SpecOp>::empty());
        }
        Ok(store)
    }

    /// Reads a head's history off the device if the device bears the head
    /// out. `Ok(None)` is a head to pass over: one a crash tore the batch
    /// of, or one that damage made unreadable.
    fn accept(disk: &D, layout: Layout, h: &Head) -> (out: Result<
        Option<(Vec<StoredOp>, Ghost<Seq<SpecStoredOp>>, Ghost<Seq<SpecStoredOp>>, Hasher)>,
        StoreError,
    >)
        requires
            layout == Layout::of(disk.model().body.len()),
            layout.data_at == 2 * layout.room,
            layout.data_at <= disk.model().body.len(),
        ensures
            match out {
                Ok(Some((ops, old, new, log))) => {
                    let body = disk.model().body;
                    &&& accepted(*h, body) == Some(resolve_all(old@ + new@, body))
                    &&& h.size == body.len()
                    &&& h.flags == 0
                    &&& h.half <= 1
                    &&& h.safe <= h.len <= layout.room
                    &&& h.log == blake3(log_in(body, h.half, h.len))
                    &&& dec_log(log_in(body, h.half, h.safe)) == Some(old@)
                    &&& dec_log(tail_in(body, h.half, h.safe, h.len)) == Some(new@)
                    &&& h.data == blake3(batch_data(new@, body))
                    &&& log.fed() == log_in(body, h.half, h.len)
                    &&& ops@.len() == (old@ + new@).len()
                    &&& forall|i: int| 0 <= i < ops@.len() ==> (#[trigger] ops@[i])@ == (old@ + new@)[i]
                },
                Ok(None) => accepted(*h, disk.model().body) is None,
                Err(_) => true,
            },
    {
        let ghost body = disk.model().body;
        if h.size != disk.capacity() || h.flags != 0 || h.half > 1 || h.safe > h.len || h.len > layout.room {
            return Ok(None);
        }
        let at = if h.half == 0 {
            0
        } else {
            layout.room
        };
        let Ok(bytes) = disk.read(at, h.len as usize) else {
            return Err(StoreError::Io);
        };
        let mut log = Hasher::new();
        log.feed(bytes.as_slice());
        assert(log.fed() =~= log_in(body, h.half, h.len));
        if !log.digest().same(&h.log) {
            return Ok(None);
        }
        let safe = h.safe as usize;
        let ghost front = bytes@.subrange(0, safe as int);
        let ghost back = bytes@.subrange(safe as int, bytes@.len() as int);
        assert(front =~= log_in(body, h.half, h.safe));
        assert(back =~= tail_in(body, h.half, h.safe, h.len));
        let Some((mut ops, Ghost(old))) = decode(slice_subrange(bytes.as_slice(), 0, safe)) else {
            return Ok(None);
        };
        let Some((mut batch, Ghost(new))) = decode(slice_subrange(bytes.as_slice(), safe, bytes.len())) else {
            return Ok(None);
        };
        let cap = disk.capacity();
        let mut data = Hasher::new();
        let mut k: usize = 0;
        while k < batch.len()
            invariant
                k <= batch.len(),
                cap == body.len(),
                accepted(*h, body) is Some ==> fit(new, body.len()),
                batch@.len() == new.len(),
                forall|i: int| 0 <= i < batch@.len() ==> (#[trigger] batch@[i])@ == new[i],
                data.fed() == batch_data(new.take(k as int), body),
                fit(new.take(k as int), body.len()),
                body == disk.model().body,
            decreases batch.len() - k,
        {
            proof {
                assert(new.take(k + 1).drop_last() =~= new.take(k as int));
                assert(new.take(k + 1).last() == new[k as int]);
            }
            if let Op::Write { data: at, .. } = &batch[k] {
                assert(extent(new[k as int]) == *at);
                if at.addr > cap || at.len > cap - at.addr {
                    assert(!extent(new[k as int]).within(body.len()));
                    return Ok(None);
                }
                let Ok(chunk) = disk.read(at.addr, at.len as usize) else {
                    return Err(StoreError::Io);
                };
                data.feed(chunk.as_slice());
            } else {
                assert(extent(new[k as int]).of(body) =~= Seq::<u8>::empty());
                assert(data.fed() + Seq::<u8>::empty() =~= data.fed());
            }
            proof {
                assert forall|i: int| 0 <= i < new.take(k + 1).len() implies extent(
                    #[trigger] new.take(k + 1)[i],
                ).within(body.len()) by {
                    if i < k {
                        assert(new.take(k as int)[i] == new[i]);
                    }
                }
            }
            k += 1;
        }
        assert(new.take(k as int) =~= new);
        if !data.digest().same(&h.data) {
            return Ok(None);
        }
        ops.append(&mut batch);
        Ok(Some((ops, Ghost(old), Ghost(new), log)))
    }

    /// Picks the newest head the device bears out and reads its history.
    /// Also says whether the other slot holds a head that is not older.
    fn pick(disk: &D, layout: Layout) -> (out: Result<
        (Head, u64, Vec<StoredOp>, Ghost<Seq<SpecStoredOp>>, Ghost<Seq<SpecStoredOp>>, Hasher, bool),
        StoreError,
    >)
        requires
            disk.model().wf(),
            layout == Layout::of(disk.model().body.len()),
            layout.data_at == 2 * layout.room,
            layout.data_at <= disk.model().body.len(),
        ensures
            out matches Ok((head, slot, ops, old, new, log, stale)) ==> {
                let d = disk.model();
                let body = d.body;
                &&& recovered(Crashed { head: d.head, body }) == Some(resolve_all(old@ + new@, body))
                &&& slot <= 1
                &&& dec_head(d.head[slot as int]) == Some(head)
                &&& stale == !older(d.head[1 - slot], head)
                &&& head.size == body.len()
                &&& head.flags == 0
                &&& head.half <= 1
                &&& head.safe <= head.len <= layout.room
                &&& head.log == blake3(log_in(body, head.half, head.len))
                &&& dec_log(log_in(body, head.half, head.safe)) == Some(old@)
                &&& dec_log(tail_in(body, head.half, head.safe, head.len)) == Some(new@)
                &&& head.data == blake3(batch_data(new@, body))
                &&& log.fed() == log_in(body, head.half, head.len)
                &&& ops@.len() == (old@ + new@).len()
                &&& forall|i: int| 0 <= i < ops@.len() ==> (#[trigger] ops@[i])@ == (old@ + new@)[i]
            },
    {
        let (Ok(zero), Ok(one)) = (disk.read_head(0), disk.read_head(1)) else {
            return Err(StoreError::Io);
        };
        let (first, slot, second) = match (get_head(zero.as_slice()), get_head(one.as_slice())) {
            (Some(x), Some(y)) => if x.seq >= y.seq {
                (x, 0u64, Some(y))
            } else {
                (y, 1u64, Some(x))
            },
            (Some(x), None) => (x, 0u64, None),
            (None, Some(y)) => (y, 1u64, None),
            (None, None) => return Err(StoreError::Corrupt),
        };
        if first.flags != 0 {
            return Err(StoreError::Unsupported);
        }
        if first.size != disk.capacity() {
            return Err(StoreError::Resized);
        }
        if let Some((ops, old, new, log)) = Self::accept(disk, layout, &first)? {
            let stale = match second {
                Some(other) => other.seq >= first.seq,
                None => false,
            };
            return Ok((first, slot, ops, old, new, log, stale));
        }
        let Some(second) = second else {
            return Err(StoreError::Corrupt);
        };
        let Some((ops, old, new, log)) = Self::accept(disk, layout, &second)? else {
            return Err(StoreError::Corrupt);
        };
        Ok((second, 1 - slot, ops, old, new, log, true))
    }

    /// Replays a history read off the device into a fresh image.
    fn replayed(ops: &Vec<StoredOp>, layout: Layout, Ghost(kept): Ghost<Seq<SpecStoredOp>>, Ghost(body): Ghost<Seq<u8>>) -> (image:
        Result<Image, StoreError>)
        requires
            layout.data_at + layout.blocks * BLOCK <= body.len() <= u64::MAX,
            ops@.len() == kept.len(),
            forall|i: int| 0 <= i < ops@.len() ==> (#[trigger] ops@[i])@ == kept[i],
        ensures
            image matches Ok(image) ==> image.inv(kept, body) && image.layout() == layout,
    {
        let mut image = Image::new(layout, Ghost(body));
        let mut k: usize = 0;
        assert(kept.take(0) =~= Seq::<SpecStoredOp>::empty());
        while k < ops.len()
            invariant
                k <= ops.len(),
                ops@.len() == kept.len(),
                forall|i: int| 0 <= i < ops@.len() ==> (#[trigger] ops@[i])@ == kept[i],
                image.inv(kept.take(k as int), body),
                image.layout() == layout,
            decreases ops.len() - k,
        {
            if image.absorb(&ops[k], Ghost(kept.take(k as int)), Ghost(body)).is_err() {
                return Err(StoreError::Corrupt);
            }
            assert(kept.take(k as int).push(kept[k as int]) =~= kept.take(k + 1));
            k += 1;
        }
        assert(kept.take(k as int) =~= kept);
        Ok(image)
    }

    /// Replaces the head in the other slot with an older copy of `head`.
    fn demote(
        disk: &mut D,
        head: &Head,
        slot: u64,
        Ghost(layout): Ghost<Layout>,
        Ghost(image): Ghost<Image>,
        Ghost(base): Ghost<Seq<SpecStoredOp>>,
        Ghost(last): Ghost<Seq<SpecStoredOp>>,
        Ghost(allowed): Ghost<spec_fn(Crashed) -> bool>,
    ) -> (done: Result<(), StoreError>)
        requires
            old(disk).model().quiet(),
            layout == Layout::of(old(disk).model().body.len()),
            settled(old(disk).model(), slot, *head, base, last),
            image.inv(base + last, old(disk).model().body),
            head.seq > 0,
            recovered(Crashed { head: old(disk).model().head, body: old(disk).model().body }) == Some(
                resolve_all(base + last, old(disk).model().body),
            ),
            forall|c: Crashed|
                recovered(c) == Some(resolve_all(base + last, old(disk).model().body)) ==> #[trigger] allowed(c),
        ensures
            done is Ok ==> {
                let d = final(disk).model();
                &&& d.quiet()
                &&& d.body == old(disk).model().body
                &&& settled(d, slot, *head, base, last)
                &&& older(d.head[1 - slot], *head)
            },
    {
        let ghost quiet = disk.model();
        let below = Head { seq: head.seq - 1, ..*head };
        let bytes = put_head(&below);
        let ghost moved = quiet.write_head(1 - slot, bytes@);
        proof {
            dec_head_inverts_enc(below);
            assert(settled(moved, slot, *head, base, last));
            assert forall|c: Crashed| moved.may_crash_to(c) implies #[trigger] allowed(c) by {
                held_head_accepted(moved, c, slot, *head, base, last);
                assert(moved.slot_may(0, c.head[0]) && moved.slot_may(1, c.head[1]));
                assert(c.body =~= quiet.body);
                if c.head[1 - slot] == quiet.head[1 - slot] {
                    assert(c.head =~= quiet.head);
                } else {
                    recovered_is(c, slot, *head, resolve_all(base + last, quiet.body));
                }
            }
        }
        if disk.write_head(1 - slot, bytes.as_slice(), Ghost(allowed)).is_err() {
            return Err(StoreError::Io);
        }
        if disk.sync().is_err() {
            return Err(StoreError::Io);
        }
        proof {
            moved.synced_bytes_are_held(layout.log_at(head.half), head.len as int);
            Self::sync_holds_all(moved, image, base + last);
        }
        Ok(())
    }

    /// Rebuilds the tree from the newest head the device bears out. If
    /// the other slot holds a head that is not older, a crash tore that
    /// head's batch, and the head is replaced so that nothing written
    /// later can make it pass.
    pub fn recover_within(mut disk: D, Ghost(allowed): Ghost<spec_fn(Crashed) -> bool>) -> (store: Result<
        Store<D>,
        StoreError,
    >)
        requires
            forall|c: Crashed|
                recovered(c) == recovered(Crashed { head: disk.model().head, body: disk.model().body })
                    ==> #[trigger] allowed(c),
        ensures
            store matches Ok(store) ==> {
                &&& store.inv()
                &&& !store.failed()
                &&& recovered(Crashed { head: disk.model().head, body: disk.model().body }) == Some(
                    store.durable(),
                )
                &&& store.flushing() == Seq::<SpecOp>::empty()
                &&& store.pending() == Seq::<SpecOp>::empty()
            },
    {
        if disk.sync().is_err() {
            return Err(StoreError::Io);
        }
        let layout = Layout::new(disk.capacity());
        let ghost quiet = disk.model();
        let ghost body = quiet.body;
        let (head, slot, ops, Ghost(old), Ghost(new), log, stale) = Self::pick(&disk, layout)?;
        if head.seq == 0 || head.seq == u64::MAX {
            return Err(StoreError::Corrupt);
        }
        let ghost kept = old + new;
        let image = Self::replayed(&ops, layout, Ghost(kept), Ghost(body))?;
        proof {
            image.tree_is_replay(kept, body);
            quiet.quiet_bytes_are_held(layout.log_at(head.half), head.len as int);
            assert forall|i: int| 0 <= i < kept.len() && extent(#[trigger] kept[i]).len > 0 implies quiet.holds(
                extent(kept[i]).addr as int,
                extent(kept[i]).of(body),
            ) by {
                quiet.quiet_bytes_are_held(extent(kept[i]).addr as int, extent(kept[i]).len as int);
            }
            assert(log_in(body, head.half, head.len) =~= log_in(body, head.half, head.safe) + tail_in(
                body,
                head.half,
                head.safe,
                head.len,
            ));
            dec_log_concat(log_in(body, head.half, head.safe), tail_in(body, head.half, head.safe, head.len));
            assert(settled(quiet, slot, head, old, new));
        }
        if stale {
            Self::demote(&mut disk, &head, slot, Ghost(layout), Ghost(image), Ghost(old), Ghost(new), Ghost(allowed))?;
        }
        let store = Store {
            disk,
            image,
            layout,
            head,
            slot,
            log,
            flying: false,
            next: head,
            next_log: Hasher::new(),
            waiting: false,
            serial: 0,
            held: Vec::new(),
            wait: Vec::new(),
            pend: Vec::new(),
            hashing: true,
            spare: HASH_BUDGET,
            budget: HASH_BUDGET,
            data: Hasher::new(),
            failed: false,
            base: Ghost(old),
            last: Ghost(new),
            flushing: Ghost(Seq::empty()),
            pending: Ghost(Seq::empty()),
            cut: Ghost(0),
            sure: Ghost(0),
            mark: Ghost(0),
        };
        proof {
            let none = Seq::<SpecStoredOp>::empty();
            assert(store.all() =~= kept);
            assert(store.flushing() =~= Seq::<SpecOp>::empty());
            assert(store.pending() =~= Seq::<SpecOp>::empty());
            assert(batch_data(none, body) =~= Seq::<u8>::empty());
            assert(enc_log(none) =~= Seq::<u8>::empty());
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
        assert(resolve(op@, body) == resolve(op@, Seq::empty()));
        self.image.absorb(op, Ghost(ops), Ghost(body))?;
        put_op(&mut self.pend, op);
        proof {
            let pending = self.pending@;
            self.grown(op@);
            assert(self.kept() + self.flushing@ + pending.push(op@) =~= ops.push(op@));
            assert(resolve_all(pending.push(op@), body) =~= resolve_all(pending, body).push(resolve(op@, body)));
            assert(extent(op@).of(body) =~= Seq::<u8>::empty());
            self.pending@ = pending.push(op@);
        }
        Ok(())
    }

    /// Writes the start of `data` at `off` into one run of free blocks and
    /// queues the operation. Returns how many bytes it took; the caller
    /// repeats for the rest. Only free blocks are written, so a crash
    /// recovers the durable history, alone or with the batch in flight,
    /// whatever happens here.
    #[verifier::rlimit(30)]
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
            self.image.tree_is_replay(ops, idle.body);
            assert(self.image.marked(run.addr as int));
            self.data_write_keeps_flight(before, run.addr as int, chunk@);
            assert(resolve_all(self.kept() + self.flushing@, idle.body) =~= self.durable() + self.flushing());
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
        if self.hashing && n as u64 <= self.spare {
            self.data.feed(chunk);
            self.spare -= n as u64;
        } else {
            self.hashing = false;
        }
        proof {
            let pending = self.pending@;
            self.grown(op@);
            assert(self.kept() + self.flushing@ + pending.push(op@) =~= ops.push(op@));
            assert(resolve_all(pending.push(op@), body) =~= resolve_all(pending, body).push(resolve(op@, body)));
            self.pending@ = pending.push(op@);
        }
        Ok(n)
    }

    /// Hands pending work to the device and starts one flush for it.
    ///
    /// Data a batch names must be whole on the device if its head is. For
    /// data hashed as it was written, the head's digest says so, and the
    /// batch takes every pending operation. Otherwise the batch takes only
    /// the operations whose data an earlier flush made durable, and the
    /// rest ride this flush for the next seal. Hashing costs per byte and
    /// a flush per commit, so large writes are not hashed.
    ///
    /// `None` if a flush is in progress or nothing is pending.
    pub fn seal_within(&mut self, Ghost(allowed): Ghost<spec_fn(Crashed) -> bool>) -> (ticket: Result<
        Option<Ticket>,
        StoreError,
    >)
        requires
            old(self).inv(),
            forall|c: Crashed|
                (recovered(c) == Some(old(self).durable()) || recovered(c) == Some(
                    old(self).durable() + old(self).flushing(),
                ) || recovered(c) == Some(old(self).durable() + old(self).flushing() + old(self).carried())
                    || recovered(c) == Some(old(self).durable() + old(self).flushing() + old(self).pending()))
                    ==> #[trigger] allowed(c),
        ensures
            final(self).inv(),
            match ticket {
                Ok(Some(_)) => {
                    &&& !final(self).failed()
                    &&& old(self).idle()
                    &&& !final(self).idle()
                    &&& final(self)@ == old(self)@
                    &&& final(self).durable() == old(self).durable()
                    &&& final(self).flushing() + final(self).pending() == old(self).pending()
                    &&& final(self).flushing() == old(self).carried() || final(self).pending() == Seq::<SpecOp>::empty()
                    &&& old(self).ripe() ==> final(self).pending() == Seq::<SpecOp>::empty()
                },
                Ok(None) => {
                    &&& !final(self).failed()
                    &&& final(self)@ == old(self)@
                    &&& final(self).durable() == old(self).durable()
                    &&& final(self).flushing() == old(self).flushing()
                    &&& final(self).pending() == old(self).pending()
                    &&& final(self).carried() == old(self).carried()
                    &&& final(self).idle() == old(self).idle()
                    &&& old(self).idle() ==> old(self).pending() == Seq::<SpecOp>::empty()
                },
                Err(_) => final(self).failed(),
            },
    {
        if self.failed {
            return Err(StoreError::Io);
        }
        if self.flying || self.waiting {
            return Ok(None);
        }
        let ghost pending = self.pending@;
        let ghost sure = self.sure@ as int;
        let ghost body = self.disk.model().body;
        proof {
            Self::no_bytes_no_ops(pending.take(sure));
            Self::no_bytes_no_ops(pending.skip(sure));
            assert(pending.subrange(sure, sure) =~= Seq::<SpecStoredOp>::empty());
            assert(pending.take(sure) + pending.skip(sure) =~= pending);
        }
        if self.held.is_empty() && self.pend.is_empty() {
            assert(pending =~= Seq::<SpecStoredOp>::empty());
            assert(self.pending() =~= Seq::<SpecOp>::empty());
            return Ok(None);
        }
        let whole = self.hashing;
        if whole || !self.held.is_empty() {
            self.stage(whole, Ghost(allowed))?;
        } else {
            assert(self.flushing@ =~= pending.take(0));
            assert(pending.skip(0) =~= pending);
        }
        let ghost (batch, rest) = (self.flushing@, self.pending@);
        let ticket = self.ride(!whole);
        proof {
            let body = self.disk.model().body;
            assert(batch + rest =~= pending);
            assert(resolve_all(batch + rest, body) =~= resolve_all(batch, body) + resolve_all(rest, body));
            if whole {
                assert(rest =~= Seq::<SpecStoredOp>::empty());
                assert(self.pending() =~= Seq::<SpecOp>::empty());
            }
        }
        Ok(Some(ticket))
    }

    /// Starts a flush. Every pending operation rides it: its data will be
    /// on stable storage when the flush ends.
    fn ride(&mut self, partial: bool) -> (ticket: Ticket)
        requires
            !old(self).failed,
            !old(self).waiting,
            old(self).inv(),
            old(self).sure@ == 0,
        ensures
            final(self).inv(),
            !final(self).failed,
            final(self).waiting,
            final(self).flying == old(self).flying,
            final(self)@ == old(self)@,
            final(self).device().body == old(self).device().body,
            final(self).kept() == old(self).kept(),
            final(self).flushing@ == old(self).flushing@,
            final(self).pending@ == old(self).pending@,
    {
        let ghost rest = self.pending@;
        proof {
            assert(rest.take(0) =~= Seq::<SpecStoredOp>::empty());
            assert(rest.subrange(0, 0) =~= Seq::<SpecStoredOp>::empty());
            assert(rest.skip(0) =~= rest);
            assert(rest.subrange(0, rest.len() as int) =~= rest);
            assert(rest.skip(rest.len() as int) =~= Seq::<SpecStoredOp>::empty());
            assert(enc_log(Seq::<SpecStoredOp>::empty()) =~= Seq::<u8>::empty());
            assert(batch_data(Seq::<SpecStoredOp>::empty(), self.disk.model().body) =~= Seq::<u8>::empty());
        }
        self.wait.append(&mut self.pend);
        let flush = self.disk.flush_begin();
        self.waiting = true;
        self.serial = self.serial.wrapping_add(1);
        self.data = Hasher::new();
        self.hashing = true;
        self.spare = self.budget;
        proof {
            self.mark@ = rest.len();
            let late = Set::<int>::empty();
            let covered = self.flushing@ + rest;
            assert(Self::clear(late, self.layout, covered)) by {
                assert forall|i: int| 0 <= i < covered.len() implies late.disjoint(
                    set_int_range(
                        extent(#[trigger] covered[i]).addr as int,
                        extent(covered[i]).addr + extent(covered[i]).len,
                    ),
                ) by {}
            }
        }
        Ticket { serial: self.serial, pending: flush, partial }
    }

    /// Writes a batch's log and its head. The batch is the operations in
    /// `held`, and with `whole` those in `pend` too.
    #[verifier::rlimit(50)]
    fn stage(&mut self, whole: bool, Ghost(allowed): Ghost<spec_fn(Crashed) -> bool>) -> (done: Result<
        (),
        StoreError,
    >)
        requires
            old(self).inv(),
            !old(self).failed,
            !old(self).flying,
            !old(self).waiting,
            whole ==> old(self).hashing,
            old(self).held@.len() > 0 || (whole && old(self).pend@.len() > 0),
            forall|c: Crashed|
                (recovered(c) == Some(old(self).durable()) || recovered(c) == Some(
                    old(self).durable() + old(self).carried(),
                ) || recovered(c) == Some(old(self).durable() + old(self).pending())) ==> #[trigger] allowed(c),
        ensures
            match done {
                Ok(()) => {
                    let taken = if whole {
                        old(self).pending@.len() as int
                    } else {
                        old(self).sure@ as int
                    };
                    &&& !final(self).failed
                    &&& final(self).flying
                    &&& !final(self).waiting
                    &&& final(self).inv()
                    &&& final(self)@ == old(self)@
                    &&& final(self).kept() == old(self).kept()
                    &&& final(self).flushing@ == old(self).pending@.take(taken)
                    &&& final(self).pending@ == old(self).pending@.skip(taken)
                    &&& final(self).sure@ == 0
                    &&& final(self).durable() == old(self).durable()
                    &&& final(self).flushing() + final(self).pending() == old(self).pending()
                    &&& !whole ==> final(self).flushing() == old(self).carried()
                },
                Err(_) => final(self).failed && final(self).inv(),
            },
    {
        if self.head.seq >= u64::MAX - 1 {
            self.failed = true;
            return Err(StoreError::Io);
        }
        let ghost was = *self;
        let ghost idle = self.disk.model();
        let ghost (kept, pending) = (self.kept(), self.pending@);
        let ghost sure = self.sure@ as int;
        let ghost mid = pending.take(sure);
        let ghost new = if whole {
            pending.skip(sure)
        } else {
            Seq::<SpecStoredOp>::empty()
        };
        let half = self.head.half;
        let len = self.head.len;
        let at = self.log_at(half);
        let ghost tail = enc_log(mid) + enc_log(new);
        let ghost written = idle.write(at + len, tail);
        proof {
            assert(pending.subrange(sure, sure) =~= Seq::<SpecStoredOp>::empty());
            assert(enc_log(Seq::<SpecStoredOp>::empty()) =~= Seq::<u8>::empty());
            assert(self.flushing() =~= Seq::<SpecOp>::empty());
            self.log_write_keeps_inv(at + len, tail);
            assert(kept + self.flushing@ =~= kept);
            assert forall|c: Crashed| written.may_crash_to(c) implies #[trigger] allowed(c) by {
                self.crash_on(written, c);
            }
        }
        let safe = len + self.held.len() as u64;
        if whole {
            self.held.append(&mut self.pend);
        }
        assert(self.held@ =~= tail);
        if self.disk.write(at + len, self.held.as_slice(), Ghost(allowed)).is_err() {
            self.failed = true;
            return Err(StoreError::Io);
        }
        let mut next_log = self.log.fork();
        next_log.feed(self.held.as_slice());
        let data = if whole {
            self.data.digest()
        } else {
            Hasher::new().digest()
        };
        let next = Head {
            seq: self.head.seq + 1,
            half,
            len: len + self.held.len() as u64,
            safe,
            log: next_log.digest(),
            data,
            ..self.head
        };
        let bytes = put_head(&next);
        let ghost body = written.body;
        let ghost moved = written.write_head(1 - self.slot, bytes@);
        let ghost taken = (mid + new).len() as int;
        proof {
            dec_head_inverts_enc(next);
            written.held_bytes_read_back(at as int, log_in(idle.body, half, len));
            assert(log_in(body, half, next.len) =~= log_in(body, half, len) + enc_log(mid) + enc_log(new));
            assert(next_log.fed() =~= log_in(body, half, next.len));
            assert(batch_data(Seq::<SpecStoredOp>::empty(), body) =~= Seq::<u8>::empty());
            was.staged(written, next, mid, new);
            assert(mid + new =~= pending.take(taken));
            reads_split(kept, pending, taken, body);
            reads_split(kept, pending, sure, body);
            reads_split(kept, pending, sure, idle.body);
            assert(pending.take(pending.len() as int) =~= pending);
            assert(resolve_all(pending, body).take(pending.len() as int) =~= resolve_all(pending, body));
            assert forall|c: Crashed| moved.may_crash_to(c) implies #[trigger] allowed(c) by {
                crash_keeps_or_takes(moved, c, self.slot, self.head, self.base@, self.last@, Some((next, kept + mid, new)));
                assert(kept + mid + new =~= kept + pending.take(taken));
            }
        }
        if self.disk.write_head(1 - self.slot, bytes.as_slice(), Ghost(allowed)).is_err() {
            self.failed = true;
            return Err(StoreError::Io);
        }
        self.flying = true;
        self.next = next;
        self.next_log = next_log;
        self.held.clear();
        if whole {
            self.data = Hasher::new();
        }
        proof {
            let rest = pending.skip(taken);
            assert forall|i: int| 0 <= i < rest.len() implies encodable(#[trigger] rest[i]) by {
                assert(rest[i] == pending[taken + i]);
            }
            if whole {
                assert(rest =~= Seq::<SpecStoredOp>::empty());
            } else {
                assert(rest =~= pending.skip(sure));
            }
            assert(held(moved, Seq::<SpecStoredOp>::empty()));
            self.flushing@ = mid + new;
            self.cut@ = sure as nat;
            self.pending@ = rest;
            self.sure@ = 0;
            self.mark@ = 0;
            assert((mid + new).take(sure) =~= mid);
            assert((mid + new).skip(sure) =~= new);
            assert(self.all() =~= kept + pending);
            assert(rest.take(0) =~= Seq::<SpecStoredOp>::empty());
            assert(rest.subrange(0, 0) =~= Seq::<SpecStoredOp>::empty());
            assert(rest.skip(0) =~= rest);
        }
        Ok(())
    }

    /// With a batch's log written, in device state `w`, writing `next` to
    /// the other slot proposes the batch: a crash recovers the durable
    /// history with or without it. The batch is `mid`, whose data is on
    /// stable storage, then `new`, whose data `next` vouches for.
    proof fn staged(&self, w: DiskView, next: Head, mid: Seq<SpecStoredOp>, new: Seq<SpecStoredOp>)
        requires
            !self.flying,
            !self.waiting,
            self.inv_on(w),
            self.head.seq < u64::MAX - 1,
            mid == self.pending@.take(self.sure@ as int),
            new == self.pending@.skip(self.sure@ as int) || new == Seq::<SpecStoredOp>::empty(),
            next.seq == self.head.seq + 1,
            next.half == self.head.half,
            next.size == self.head.size,
            next.flags == self.head.flags,
            next.safe == self.head.len + enc_log(mid).len(),
            next.len == next.safe + enc_log(new).len(),
            next.len <= self.layout.room,
            log_in(w.body, next.half, next.len) == log_in(w.body, next.half, self.head.len) + enc_log(mid) + enc_log(
                new,
            ),
            next.log == blake3(log_in(w.body, next.half, next.len)),
            next.data == blake3(batch_data(new, w.body)),
        ensures
            ({
                let moved = w.write_head(1 - self.slot, enc_head(next));
                &&& settled(moved, self.slot, self.head, self.base@, self.last@)
                &&& proposed(moved, self.slot, self.head, next, self.kept() + mid, new)
            }),
    {
        let (kept, pending) = (self.kept(), self.pending@);
        let sure = self.sure@ as int;
        let half = self.head.half;
        let body = w.body;
        let moved = w.write_head(1 - self.slot, enc_head(next));
        let old_log = log_in(body, half, self.head.len);
        let whole = old_log + enc_log(mid) + enc_log(new);
        dec_head_inverts_enc(next);
        assert forall|i: int| 0 <= i < mid.len() implies encodable(#[trigger] mid[i]) by {
            assert(mid[i] == pending[i]);
        }
        assert forall|i: int| 0 <= i < new.len() implies encodable(#[trigger] new[i]) && extent(new[i]).within(
            body.len(),
        ) by {
            assert(new[i] == pending[sure + i]);
            assert(new[i] == self.all()[kept.len() + self.flushing@.len() + sure + i]);
            self.image.tree_is_replay(self.all(), body);
        }
        dec_log_inverts_enc(mid);
        dec_log_inverts_enc(new);
        assert(log_in(body, half, next.safe) =~= whole.subrange(0, next.safe as int));
        assert(whole.subrange(0, next.safe as int) =~= old_log + enc_log(mid));
        assert(tail_in(body, half, next.safe, next.len) =~= whole.subrange(next.safe as int, next.len as int));
        assert(whole.subrange(next.safe as int, next.len as int) =~= enc_log(new));
        dec_log_concat(old_log, enc_log(mid));
        assert(held(moved, kept));
        assert(held(moved, mid));
        held_append(moved, kept, mid);
    }

    /// Takes the batch in flight as durable. The device was in state
    /// `before` until a flush finished that covered the batch.
    fn land(&mut self, Ghost(before): Ghost<DiskView>)
        requires
            !old(self).failed,
            old(self).flying,
            old(self).inv_on(before),
            ({
                let d = old(self).disk.model();
                let next = old(self).next;
                &&& d.wf()
                &&& d.body == before.body
                &&& d.head == before.head
                &&& d.stable_head == before.head
                &&& d.holds(old(self).layout.log_at(next.half), log_in(d.body, next.half, next.len))
                &&& held(d, old(self).kept() + old(self).flushing@)
                &&& held(d, old(self).pending@.take(old(self).sure@ as int))
            }),
        ensures
            final(self).inv_on(DiskView { late: before.late, ..final(self).disk.model() }),
            !final(self).failed,
            !final(self).flying,
            final(self).disk.model() == old(self).disk.model(),
            final(self).image == old(self).image,
            final(self).kept() == old(self).kept() + old(self).flushing@,
            final(self).flushing@ == Seq::<SpecStoredOp>::empty(),
            final(self).pending@ == old(self).pending@,
            final(self).sure@ == old(self).sure@,
            final(self).mark@ == old(self).mark@,
            final(self).held@ == old(self).held@,
            final(self).wait@ == old(self).wait@,
            final(self).pend@ == old(self).pend@,
            final(self).hashing == old(self).hashing,
            final(self).data.fed() == old(self).data.fed(),
            final(self).budget == old(self).budget,
            final(self).waiting == old(self).waiting,
            final(self).head == old(self).next,
    {
        let ghost d = self.disk.model();
        let ghost (kept, flushing, pending) = (self.kept(), self.flushing@, self.pending@);
        let ghost (mid, new) = (flushing.take(self.cut@ as int), flushing.skip(self.cut@ as int));
        proof {
            dec_head_inverts_enc(self.next);
            let half = self.next.half;
            assert(log_in(d.body, half, self.next.len) =~= log_in(d.body, half, self.next.safe) + tail_in(
                d.body,
                half,
                self.next.safe,
                self.next.len,
            ));
            dec_log_concat(log_in(d.body, half, self.next.safe), tail_in(d.body, half, self.next.safe, self.next.len));
            assert(kept + mid + new =~= kept + flushing);
        }
        self.head = self.next;
        self.slot = 1 - self.slot;
        self.log = self.next_log.fork();
        self.flying = false;
        proof {
            self.base@ = kept + mid;
            self.last@ = new;
            self.flushing@ = Seq::empty();
            self.cut@ = 0;
            assert(self.all() =~= kept + flushing + pending);
            let rides = pending.subrange(self.sure@ as int, self.mark@ as int);
            assert(Seq::<SpecStoredOp>::empty() + rides =~= rides);
            if let Some(late) = before.late {
                assert forall|i: int| 0 <= i < rides.len() implies late.disjoint(
                    set_int_range(
                        extent(#[trigger] rides[i]).addr as int,
                        extent(rides[i]).addr + extent(rides[i]).len,
                    ),
                ) by {
                    assert(rides[i] == (flushing + rides)[flushing.len() + i]);
                }
            }
        }
    }

    /// Takes a finished flush into account: the batch in flight, if any,
    /// is durable, and so is the data of the operations that rode along.
    /// With `all`, the data of every pending operation is.
    ///
    /// The device was in state `before` until the flush finished.
    #[verifier::rlimit(30)]
    fn finish(&mut self, all: bool, Ghost(before): Ghost<DiskView>)
        requires
            !old(self).failed,
            old(self).inv_on(before),
            ({
                let d = old(self).disk.model();
                let next = old(self).next;
                &&& d.wf()
                &&& d.body == before.body
                &&& d.head == before.head
                &&& d.stable_head == before.head
                &&& d.late is None
                &&& old(self).flying ==> d.holds(
                    old(self).layout.log_at(next.half),
                    log_in(d.body, next.half, next.len),
                )
                &&& d.holds(
                    old(self).layout.log_at(old(self).head.half),
                    log_in(d.body, old(self).head.half, old(self).head.len),
                )
                &&& held(d, old(self).kept() + old(self).flushing@)
                &&& held(d, old(self).pending@.take(old(self).mark@ as int))
                &&& all ==> held(d, old(self).pending@)
            }),
        ensures
            final(self).inv(),
            !final(self).failed,
            final(self).idle(),
            final(self)@ == old(self)@,
            final(self).device() == old(self).device(),
            final(self).kept() == old(self).kept() + old(self).flushing@,
            final(self).flushing@ == Seq::<SpecStoredOp>::empty(),
            final(self).pending@ == old(self).pending@,
            all ==> final(self).hashing && final(self).sure@ == final(self).pending@.len(),
    {
        let ghost d = self.disk.model();
        let ghost pending = self.pending@;
        let ghost (sure, mark) = (self.sure@ as int, self.mark@ as int);
        proof {
            assert(pending.take(sure) =~= pending.take(mark).take(sure));
        }
        if self.flying {
            self.land(Ghost(before));
        } else {
            proof {
                assert(self.flushing@ =~= Seq::<SpecStoredOp>::empty());
                assert(self.kept() + self.flushing@ =~= self.kept());
                dec_head_inverts_enc(self.head);
            }
        }
        proof {
            enc_log_concat(pending.take(sure), pending.subrange(sure, mark));
            assert(pending.take(sure) + pending.subrange(sure, mark) =~= pending.take(mark));
            enc_log_concat(pending.take(mark), pending.skip(mark));
            assert(pending.take(mark) + pending.skip(mark) =~= pending);
            assert(pending.take(pending.len() as int) =~= pending);
            assert(pending.skip(pending.len() as int) =~= Seq::<SpecStoredOp>::empty());
            assert(pending.subrange(mark, mark) =~= Seq::<SpecStoredOp>::empty());
            assert(pending.subrange(pending.len() as int, pending.len() as int) =~= Seq::<SpecStoredOp>::empty());
            assert(batch_data(Seq::<SpecStoredOp>::empty(), d.body) =~= Seq::<u8>::empty());
            assert(enc_log(Seq::<SpecStoredOp>::empty()) =~= Seq::<u8>::empty());
        }
        self.held.append(&mut self.wait);
        if all {
            self.held.append(&mut self.pend);
            self.hashing = true;
            self.spare = self.budget;
            self.data = Hasher::new();
        }
        self.waiting = false;
        proof {
            self.sure@ = if all {
                pending.len()
            } else {
                mark as nat
            };
            self.mark@ = self.sure@;
        }
    }

    /// Makes the batch in flight durable, given that its flush is done.
    /// A stale ticket's result is ignored.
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
        if !self.waiting || flushed.serial != self.serial {
            return Ok(());
        }
        let Ok(done) = flushed.done else {
            self.failed = true;
            return Err(StoreError::Io);
        };
        let ghost d = self.disk.model();
        let ghost both = self.kept() + self.flushing@;
        proof {
            self.flush_holds(d);
        }
        self.disk.flush_end(done);
        self.finish(false, Ghost(d));
        proof {
            assert(resolve_all(both, d.body) =~= old(self).durable() + old(self).flushing());
            assert(self.flushing() =~= Seq::<SpecOp>::empty());
            assert(self.durable() + self.flushing() =~= self.durable());
        }
        Ok(())
    }

    /// Finishes whatever is in flight here and now, with a flush of its
    /// own. A ticket still out becomes stale.
    pub fn drain(&mut self) -> (done: Result<(), StoreError>)
        requires
            old(self).inv(),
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
                    &&& old(self).idle() ==> final(self).carried() == old(self).carried()
                    &&& !old(self).idle() ==> final(self).ripe() && final(self).carried() == final(self).pending()
                },
                Err(_) => final(self).failed(),
            },
    {
        if self.failed {
            return Err(StoreError::Io);
        }
        if !self.flying && !self.waiting {
            proof {
                assert(self.flushing() =~= Seq::<SpecOp>::empty());
                assert(self.durable() + self.flushing() =~= self.durable());
            }
            return Ok(());
        }
        let ghost d = self.disk.model();
        let ghost both = self.kept() + self.flushing@;
        if self.disk.sync().is_err() {
            self.failed = true;
            return Err(StoreError::Io);
        }
        proof {
            self.sync_holds(d);
        }
        self.finish(true, Ghost(d));
        proof {
            assert(resolve_all(both, d.body) =~= old(self).durable() + old(self).flushing());
            assert(self.flushing() =~= Seq::<SpecOp>::empty());
            assert(self.pending@.take(self.pending@.len() as int) =~= self.pending@);
        }
        Ok(())
    }

    /// Makes every operation applied so far durable before it returns.
    /// `allowed` is the caller's crash contract: recovery must see the
    /// durable history, alone or with the batch in flight, and after that
    /// with the carried or with all the pending operations.
    pub fn commit_within(&mut self, Ghost(allowed): Ghost<spec_fn(Crashed) -> bool>) -> (done: Result<
        (),
        StoreError,
    >)
        requires
            old(self).inv(),
            forall|c: Crashed|
                (recovered(c) == Some(old(self).durable()) || recovered(c) == Some(
                    old(self).durable() + old(self).flushing(),
                ) || recovered(c) == Some(old(self).durable() + old(self).flushing() + old(self).carried())
                    || recovered(c) == Some(old(self).durable() + old(self).flushing() + old(self).pending()))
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
        let ghost none = Seq::<SpecOp>::empty();
        let ghost (durable, pending) = (self.durable() + self.flushing(), self.pending());
        self.drain()?;
        assert(self.durable() + self.flushing() =~= durable);
        // The tickets are dropped: the drains below do the flushing.
        let Some(_) = self.seal_within(Ghost(allowed))? else {
            assert(durable + none =~= durable);
            return Ok(());
        };
        let ghost first = self.flushing();
        assert(durable + first + none =~= durable + first);
        self.drain()?;
        assert(self.durable() + self.flushing() =~= durable + first);
        assert(durable + first + self.pending() =~= durable + pending);
        let _ = self.seal_within(Ghost(allowed))?;
        assert(self.flushing() + none =~= self.flushing());
        self.drain()
    }

    /// Replays a planned history into a fresh image and checks that it
    /// rebuilds the current tree. Returns the image, its encoded log, and
    /// the history. Touches nothing.
    fn rebuild(&self) -> (out: Result<(Image, Vec<u8>, Ghost<Seq<SpecStoredOp>>), StoreError>)
        requires
            self.inv(),
            !self.failed,
            !self.flying,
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
        let ghost mine = self.kept() + self.pending@;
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
        if self.drain().is_err() {
            return Err(StoreError::Io);
        }
        self.switch(Ghost(allowed))
    }

    /// The checkpoint proper, with nothing in flight. The new log goes to
    /// the other half and is flushed before a head names it, so the head
    /// commits no batch.
    fn switch(&mut self, Ghost(allowed): Ghost<spec_fn(Crashed) -> bool>) -> (done: Result<(), StoreError>)
        requires
            old(self).inv(),
            !old(self).failed,
            !old(self).flying,
            !old(self).waiting,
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
        if self.head.seq >= u64::MAX - 1 {
            self.failed = true;
            return Err(StoreError::Io);
        }
        if self.park(&log, Ghost(image), Ghost(ops), Ghost(allowed)).is_err() {
            return Err(StoreError::Io);
        }
        let mut hasher = Hasher::new();
        hasher.feed(log.as_slice());
        if self.turn(image, log.len() as u64, hasher, Ghost(ops), Ghost(allowed)).is_err() {
            return Err(StoreError::Io);
        }
        Ok(())
    }

    /// Writes a rebuilt log to the half not in use and flushes it.
    fn park(
        &mut self,
        log: &Vec<u8>,
        Ghost(image): Ghost<Image>,
        Ghost(ops): Ghost<Seq<SpecStoredOp>>,
        Ghost(allowed): Ghost<spec_fn(Crashed) -> bool>,
    ) -> (done: Result<(), StoreError>)
        requires
            old(self).inv(),
            !old(self).failed,
            !old(self).flying,
            !old(self).waiting,
            image.inv(ops, old(self).disk.model().body),
            image.layout() == old(self).layout,
            log@.len() <= old(self).layout.room,
            forall|c: Crashed| recovered(c) == Some(old(self).durable()) ==> #[trigger] allowed(c),
        ensures
            final(self).inv(),
            match done {
                Ok(()) => {
                    let (was, now) = (old(self).disk.model().body, final(self).disk.model().body);
                    &&& !final(self).failed
                    &&& !final(self).flying
                    &&& final(self).disk.model().quiet()
                    &&& final(self).head == old(self).head
                    &&& final(self).layout == old(self).layout
                    &&& final(self)@ == old(self)@
                    &&& final(self).durable() == old(self).durable()
                    &&& image.inv(ops, now)
                    &&& image.tree(now) == image.tree(was)
                    &&& log_in(now, (1 - old(self).head.half) as u64, log@.len() as u64) == log@
                },
                Err(_) => final(self).failed,
            },
    {
        let other = 1 - self.head.half;
        let at = self.log_at(other);
        let ghost idle = self.disk.model();
        if !log.is_empty() {
            let ghost written = idle.write(at as int, log@);
            proof {
                self.log_write_keeps_inv(at as int, log@);
                assert(self.kept() + self.flushing@ =~= self.kept());
                assert forall|c: Crashed| written.may_crash_to(c) implies #[trigger] allowed(c) by {
                    self.crash_on(written, c);
                }
            }
            if self.disk.write(at, log.as_slice(), Ghost(allowed)).is_err() {
                self.failed = true;
                return Err(StoreError::Io);
            }
        }
        let ghost written = self.disk.model();
        if self.disk.sync().is_err() {
            self.failed = true;
            return Err(StoreError::Io);
        }
        proof {
            let body = written.body;
            let synced = written.sync();
            image.tree_is_replay(ops, idle.body);
            assert forall|i: int| image.marked(i) implies idle.body[i] == body[i] by {
                assert(image.layout().in_data(i));
            }
            image.ignores_unmarked(ops, idle.body, body);
            assert(log_in(body, other, log@.len() as u64) =~= log@);
            written.synced_bytes_are_held(self.layout.log_at(self.head.half), self.head.len as int);
            Self::sync_holds_all(written, self.image, self.all());
            self.sync_keeps(written);
        }
        Ok(())
    }

    /// Points a new head at a log that `park` wrote, and takes `image`,
    /// the replay of that log, as the tree.
    fn turn(
        &mut self,
        image: Image,
        len: u64,
        log: Hasher,
        Ghost(ops): Ghost<Seq<SpecStoredOp>>,
        Ghost(allowed): Ghost<spec_fn(Crashed) -> bool>,
    ) -> (done: Result<(), StoreError>)
        requires
            old(self).inv(),
            !old(self).failed,
            !old(self).flying,
            old(self).disk.model().quiet(),
            old(self).head.seq < u64::MAX - 1,
            image.inv(ops, old(self).disk.model().body),
            image.layout() == old(self).layout,
            image.tree(old(self).disk.model().body) == old(self)@,
            len <= old(self).layout.room,
            log.fed() == log_in(old(self).disk.model().body, (1 - old(self).head.half) as u64, len),
            log.fed() == enc_log(ops),
            all_encodable(ops),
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
                Err(_) => final(self).failed(),
            },
    {
        let other = 1 - self.head.half;
        let next = Head {
            seq: self.head.seq + 1,
            half: other,
            len,
            safe: len,
            log: log.digest(),
            data: Hasher::new().digest(),
            ..self.head
        };
        let bytes = put_head(&next);
        let ghost quiet = self.disk.model();
        let ghost body = quiet.body;
        let ghost none = Seq::<SpecStoredOp>::empty();
        let ghost moved = quiet.write_head(1 - self.slot, bytes@);
        let ghost at = self.layout.log_at(other);
        proof {
            dec_head_inverts_enc(next);
            dec_log_inverts_enc(ops);
            dec_log_inverts_enc(none);
            self.image.tree_is_replay(self.all(), body);
            image.tree_is_replay(ops, body);
            assert(tail_in(body, other, len, len) =~= enc_log(none));
            assert(batch_data(none, body) =~= Seq::<u8>::empty());
            assert(ops + none =~= ops);
            quiet.quiet_bytes_are_held(at, len as int);
            assert forall|i: int| 0 <= i < ops.len() && extent(#[trigger] ops[i]).len > 0 implies quiet.holds(
                extent(ops[i]).addr as int,
                extent(ops[i]).of(body),
            ) by {
                quiet.quiet_bytes_are_held(extent(ops[i]).addr as int, extent(ops[i]).len as int);
            }
            assert(settled(moved, self.slot, self.head, self.base@, self.last@));
            assert(proposed(moved, self.slot, self.head, next, ops, none));
            assert forall|c: Crashed| moved.may_crash_to(c) implies #[trigger] allowed(c) by {
                crash_keeps_or_takes(moved, c, self.slot, self.head, self.base@, self.last@, Some((next, ops, none)));
            }
        }
        if self.disk.write_head(1 - self.slot, bytes.as_slice(), Ghost(allowed)).is_err() {
            self.failed = true;
            return Err(StoreError::Io);
        }
        if self.disk.sync().is_err() {
            self.failed = true;
            return Err(StoreError::Io);
        }
        self.image = image;
        self.head = next;
        self.slot = 1 - self.slot;
        self.log = log;
        self.held.clear();
        self.pend.clear();
        self.hashing = true;
        self.spare = self.budget;
        self.data = Hasher::new();
        proof {
            self.base@ = ops;
            self.last@ = none;
            self.pending@ = none;
            self.sure@ = 0;
            self.mark@ = 0;
            assert(none.take(0) =~= none && none.skip(0) =~= none && none.subrange(0, 0) =~= none);
            assert(enc_log(none) =~= Seq::<u8>::empty());
            assert(self.kept() =~= ops);
            assert(self.all() =~= ops);
            assert(self.flushing() =~= Seq::<SpecOp>::empty());
            assert(self.pending() =~= Seq::<SpecOp>::empty());
            assert(tail_in(body, other, len, len) =~= Seq::<u8>::empty());
            assert(settled(self.disk.model(), self.slot, self.head, ops, none));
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


    /// The size of a file.
    pub fn size(&self, ino: Ino) -> (size: Result<u64, StoreError>)
        requires
            self.inv(),
        ensures
            match size {
                Ok(size) => !self.failed() && file_at(self@, ino) is Ok && size == self@[ino].data().len(),
                Err(StoreError::Fs(e)) => !self.failed() && file_at(self@, ino) == Err::<(), Error>(e),
                Err(_) => true,
            },
    {
        if self.failed {
            return Err(StoreError::Io);
        }
        match self.image.size(ino, Ghost(self.all()), Ghost(self.disk.model().body)) {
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


    /// The invariant moves from device state `d` to `w` when everything it
    /// reads off the device is the same in both.
    proof fn same_bytes_keep(&self, d: DiskView, w: DiskView)
        requires
            self.inv_on(d),
            w.wf(),
            w.body.len() == d.body.len(),
            w.head == d.head,
            w.stable_head == d.stable_head,
            self.image.inv(self.all(), w.body),
            forall|i: int|
                0 <= i < self.all().len() ==> extent(#[trigger] self.all()[i]).of(w.body) == extent(self.all()[i]).of(
                    d.body,
                ),
            log_in(w.body, self.head.half, self.reach()) == log_in(d.body, self.head.half, self.reach()),
            w.holds(self.layout.log_at(self.head.half), log_in(d.body, self.head.half, self.head.len)),
            held(w, self.kept()),
            held(w, self.flushing@.take(self.cut@ as int)),
            held(w, self.pending@.take(self.sure@ as int)),
            self.waiting == w.late is Some,
            match w.late {
                Some(late) => Self::clear(
                    late,
                    self.layout,
                    self.flushing@ + self.pending@.subrange(self.sure@ as int, self.mark@ as int),
                ),
                None => self.sure@ == self.mark@,
            },
        ensures
            self.inv_on(w),
            resolve_all(self.kept(), w.body) == resolve_all(self.kept(), d.body),
            resolve_all(self.flushing@, w.body) == resolve_all(self.flushing@, d.body),
            resolve_all(self.pending@, w.body) == resolve_all(self.pending@, d.body),
    {
        let all = self.all();
        let (kept, flushing, pending) = (self.kept(), self.flushing@, self.pending@);
        let rest = pending.skip(self.mark@ as int);
        let (k, f) = (kept.len() as int, flushing.len() as int);
        assert(kept =~= all.subrange(0, k));
        assert(flushing =~= all.subrange(k, k + f));
        assert(pending =~= all.subrange(k + f, all.len() as int));
        assert(rest =~= all.subrange(k + f + self.mark@, all.len() as int));
        same_part(all, kept, 0, w.body, d.body);
        same_part(all, flushing, k, w.body, d.body);
        same_part(all, pending, k + f, w.body, d.body);
        same_part(all, rest, k + f + self.mark@, w.body, d.body);
        self.head_keeps(d, w);
        if self.flying {
            self.flight_keeps(d, w);
        }
    }

    /// The durable head stays settled from device state `d` to `w` when
    /// its log and the data of its history are the same in both.
    proof fn head_keeps(&self, d: DiskView, w: DiskView)
        requires
            self.inv_on(d),
            w.wf(),
            w.body.len() == d.body.len(),
            w.head == d.head,
            w.stable_head == d.stable_head,
            forall|i: int|
                0 <= i < self.all().len() ==> extent(#[trigger] self.all()[i]).of(w.body) == extent(self.all()[i]).of(
                    d.body,
                ),
            log_in(w.body, self.head.half, self.reach()) == log_in(d.body, self.head.half, self.reach()),
            w.holds(self.layout.log_at(self.head.half), log_in(d.body, self.head.half, self.head.len)),
            held(w, self.kept()),
        ensures
            settled(w, self.slot, self.head, self.base@, self.last@),
            log_in(w.body, self.head.half, self.head.len) == log_in(d.body, self.head.half, self.head.len),
    {
        let all = self.all();
        let last = self.last@;
        let half = self.head.half;
        let (safe, len, reach) = (self.head.safe, self.head.len, self.reach());
        let (was, now) = (log_in(d.body, half, reach), log_in(w.body, half, reach));
        assert(last =~= all.subrange(self.base@.len() as int, self.kept().len() as int));
        same_part(all, last, self.base@.len() as int, w.body, d.body);
        assert(log_in(w.body, half, len) =~= now.subrange(0, len as int));
        assert(log_in(d.body, half, len) =~= was.subrange(0, len as int));
        assert(log_in(w.body, half, safe) =~= now.subrange(0, safe as int));
        assert(log_in(d.body, half, safe) =~= was.subrange(0, safe as int));
        assert(tail_in(w.body, half, safe, len) =~= now.subrange(safe as int, len as int));
        assert(tail_in(d.body, half, safe, len) =~= was.subrange(safe as int, len as int));
    }

    /// The head in flight stays proposed from device state `d` to `w` when
    /// its log and the data of its batch are the same in both.
    proof fn flight_keeps(&self, d: DiskView, w: DiskView)
        requires
            self.flying,
            self.inv_on(d),
            w.body.len() == d.body.len(),
            w.head == d.head,
            w.stable_head == d.stable_head,
            forall|i: int|
                0 <= i < self.all().len() ==> extent(#[trigger] self.all()[i]).of(w.body) == extent(self.all()[i]).of(
                    d.body,
                ),
            log_in(w.body, self.head.half, self.reach()) == log_in(d.body, self.head.half, self.reach()),
            held(w, self.kept()),
            held(w, self.flushing@.take(self.cut@ as int)),
        ensures
            proposed(
                w,
                self.slot,
                self.head,
                self.next,
                self.kept() + self.flushing@.take(self.cut@ as int),
                self.flushing@.skip(self.cut@ as int),
            ),
    {
        let all = self.all();
        let (kept, flushing) = (self.kept(), self.flushing@);
        let cut = self.cut@ as int;
        let (mid, new) = (flushing.take(cut), flushing.skip(cut));
        let half = self.head.half;
        let (far, reach) = (self.next.safe, self.reach());
        let (was, now) = (log_in(d.body, half, reach), log_in(w.body, half, reach));
        assert(log_in(w.body, half, far) =~= now.subrange(0, far as int));
        assert(log_in(d.body, half, far) =~= was.subrange(0, far as int));
        assert(tail_in(w.body, half, far, reach) =~= now.subrange(far as int, reach as int));
        assert(tail_in(d.body, half, far, reach) =~= was.subrange(far as int, reach as int));
        assert(new =~= all.subrange(kept.len() + cut, (kept.len() + flushing.len()) as int));
        same_part(all, new, kept.len() + cut, w.body, d.body);
        assert forall|i: int| 0 <= i < (kept + mid).len() implies extent(#[trigger] (kept + mid)[i]).within(
            w.body.len(),
        ) && (extent((kept + mid)[i]).len > 0 ==> w.holds(
            extent((kept + mid)[i]).addr as int,
            extent((kept + mid)[i]).of(w.body),
        )) by {
            if i < kept.len() {
                assert((kept + mid)[i] == kept[i]);
            } else {
                assert((kept + mid)[i] == mid[i - kept.len()]);
            }
        }
    }

    /// An encodable run with no bytes has no operations.
    proof fn no_bytes_no_ops(ops: Seq<SpecStoredOp>)
        requires
            all_encodable(ops),
        ensures
            enc_log(ops).len() == 0 ==> ops.len() == 0,
    {
        if ops.len() > 0 {
            dec_inverts_enc_op(ops.last(), Seq::empty());
        }
    }

    /// Adding `op` to the pending operations leaves the three runs as they
    /// are, but for `op` at the end of the last. Its data, if any, has not
    /// been hashed yet.
    proof fn grown(&self, op: SpecStoredOp)
        requires
            self.sure@ <= self.mark@ <= self.pending@.len(),
        ensures
            ({
                let (was, now) = (self.pending@, self.pending@.push(op));
                let (sure, mark) = (self.sure@ as int, self.mark@ as int);
                &&& now.take(sure) == was.take(sure)
                &&& now.subrange(sure, mark) == was.subrange(sure, mark)
                &&& now.skip(mark) == was.skip(mark).push(op)
                &&& enc_log(now.skip(mark)) == enc_log(was.skip(mark)) + crate::wire::enc_op(op)
                &&& forall|body: Seq<u8>|
                    #[trigger] batch_data(now.skip(mark), body) == batch_data(was.skip(mark), body) + extent(op).of(
                        body,
                    )
            }),
    {
        let (was, now) = (self.pending@, self.pending@.push(op));
        let (sure, mark) = (self.sure@ as int, self.mark@ as int);
        assert(now.take(sure) =~= was.take(sure));
        assert(now.subrange(sure, mark) =~= was.subrange(sure, mark));
        assert(now.skip(mark) =~= was.skip(mark).push(op));
        assert(was.skip(mark).push(op).drop_last() =~= was.skip(mark));
    }

    /// A write that misses every byte `image` has marked leaves on stable
    /// storage the data that was there: of the durable history, of the
    /// batch in flight where its head does not vouch for it, and of the
    /// pending operations a commit may take as they are.
    proof fn held_parts_survive(&self, image: Image, at: int, data: Seq<u8>)
        requires
            self.inv_on(self.disk.model()),
            image.inv(self.all(), self.disk.model().body),
            0 <= at,
            data.len() > 0,
            at + data.len() <= self.disk.model().body.len(),
            forall|a: int| at <= a < at + data.len() ==> !image.marked(a),
        ensures
            ({
                let w = self.disk.model().write(at, data);
                &&& held(w, self.kept())
                &&& self.flying ==> held(w, self.flushing@.take(self.cut@ as int))
                &&& held(w, self.pending@.take(self.sure@ as int))
            }),
    {
        let d = self.disk.model();
        let w = d.write(at, data);
        let all = self.all();
        let (kept, flushing, pending) = (self.kept(), self.flushing@, self.pending@);
        let mid = flushing.take(self.cut@ as int);
        let sure = pending.take(self.sure@ as int);
        image.tree_is_replay(all, d.body);
        Self::write_misses(d, image, all, at, data);
        assert forall|i: int| 0 <= i < all.len() && extent(#[trigger] all[i]).len > 0 && d.holds(
            extent(all[i]).addr as int,
            extent(all[i]).of(d.body),
        ) implies w.holds(extent(all[i]).addr as int, extent(all[i]).of(w.body)) by {
            let e = extent(all[i]);
            // An overlap would be a byte both marked and not.
            let a = if e.addr > at {
                e.addr as int
            } else {
                at
            };
            if !(at + data.len() <= e.addr || e.addr + e.len <= at) {
                assert(image.allowed()(a));
            }
            d.held_bytes_survive_write(e.addr as int, e.of(d.body), at, data);
        }
        assert forall|i: int| 0 <= i < kept.len() implies #[trigger] kept[i] == all[i] by {}
        assert forall|i: int| 0 <= i < sure.len() implies #[trigger] sure[i] == all[kept.len() + flushing.len() + i] by {}
        if self.flying {
            assert forall|i: int| 0 <= i < mid.len() implies #[trigger] mid[i] == all[kept.len() + i] by {}
            assert forall|i: int| 0 <= i < mid.len() implies #[trigger] mid[i] == (kept + mid)[kept.len() + i] by {}
        }
    }

    /// What `finish` needs of the device once the flush in progress in
    /// state `d` has ended.
    proof fn flush_holds(&self, d: DiskView)
        requires
            self.inv_on(d),
            d.late is Some,
        ensures
            ({
                let e = d.flush_end();
                &&& e.wf()
                &&& e.body == d.body
                &&& e.head == d.head
                &&& e.stable_head == d.head
                &&& e.late is None
                &&& self.flying ==> e.holds(
                    self.layout.log_at(self.next.half),
                    log_in(d.body, self.next.half, self.next.len),
                )
                &&& e.holds(self.layout.log_at(self.head.half), log_in(d.body, self.head.half, self.head.len))
                &&& held(e, self.kept() + self.flushing@)
                &&& held(e, self.pending@.take(self.mark@ as int))
            }),
    {
        let e = d.flush_end();
        let late = d.late.unwrap();
        let all = self.all();
        let (kept, flushing, pending) = (self.kept(), self.flushing@, self.pending@);
        let (sure, mark) = (self.sure@ as int, self.mark@ as int);
        let covered = flushing + pending.subrange(sure, mark);
        self.image.tree_is_replay(all, d.body);
        d.held_bytes_survive_flush(self.layout.log_at(self.head.half), log_in(d.body, self.head.half, self.head.len));
        if self.flying {
            let at = self.layout.log_at(self.next.half);
            assert(late.disjoint(set_int_range(at, at + self.next.len))) by {
                range_set_properties::<int>(at, at + self.next.len);
            }
            d.flushed_bytes_are_held(at, self.next.len as int);
        }
        assert forall|i: int| 0 <= i < covered.len() && extent(#[trigger] covered[i]).len > 0 implies e.holds(
            extent(covered[i]).addr as int,
            extent(covered[i]).of(d.body),
        ) && extent(covered[i]).within(d.body.len()) by {
            if i < flushing.len() {
                assert(covered[i] == all[kept.len() + i]);
            } else {
                assert(covered[i] == all[kept.len() + sure + i]);
            }
            d.flushed_bytes_are_held(extent(covered[i]).addr as int, extent(covered[i]).len as int);
        }
        let both = kept + flushing;
        assert forall|i: int| 0 <= i < both.len() implies extent(#[trigger] both[i]).within(d.body.len()) && (extent(
            both[i],
        ).len > 0 ==> e.holds(extent(both[i]).addr as int, extent(both[i]).of(d.body))) by {
            assert(both[i] == all[i]);
            if i < kept.len() {
                assert(both[i] == kept[i]);
                if extent(both[i]).len > 0 {
                    d.held_bytes_survive_flush(extent(both[i]).addr as int, extent(both[i]).of(d.body));
                }
            } else {
                assert(both[i] == covered[i - kept.len()]);
            }
        }
        let first = pending.take(mark);
        assert forall|i: int| 0 <= i < first.len() implies extent(#[trigger] first[i]).within(d.body.len()) && (extent(
            first[i],
        ).len > 0 ==> e.holds(extent(first[i]).addr as int, extent(first[i]).of(d.body))) by {
            assert(first[i] == all[kept.len() + flushing.len() + i]);
            if i < sure {
                assert(first[i] == pending.take(sure)[i]);
                if extent(first[i]).len > 0 {
                    d.held_bytes_survive_flush(extent(first[i]).addr as int, extent(first[i]).of(d.body));
                }
            } else {
                assert(first[i] == covered[flushing.len() + i - sure]);
            }
        }
    }

    /// With nothing in flight, a sync leaves the invariant standing.
    proof fn sync_keeps(&self, d: DiskView)
        requires
            self.inv_on(d),
            !self.flying,
            !self.waiting,
        ensures
            self.inv_on(d.sync()),
    {
        let synced = d.sync();
        self.sync_holds(d);
        assert(synced.stable_head =~= d.stable_head);
        assert(self.flushing@.take(self.cut@ as int) =~= Seq::<SpecStoredOp>::empty());
        assert(self.pending@.take(self.sure@ as int) =~= self.pending@.take(self.mark@ as int));
        assert(held(synced, Seq::<SpecStoredOp>::empty()));
        self.same_bytes_keep(d, synced);
    }

    /// What `finish` needs of the device after a sync from state `d`.
    proof fn sync_holds(&self, d: DiskView)
        requires
            self.inv_on(d),
        ensures
            ({
                let e = d.sync();
                &&& e.wf()
                &&& e.holds(self.layout.log_at(self.head.half), log_in(d.body, self.head.half, self.reach()))
                &&& e.holds(self.layout.log_at(self.head.half), log_in(d.body, self.head.half, self.head.len))
                &&& held(e, self.kept() + self.flushing@)
                &&& held(e, self.pending@.take(self.mark@ as int))
                &&& held(e, self.pending@)
            }),
    {
        let all = self.all();
        let (kept, flushing, pending) = (self.kept(), self.flushing@, self.pending@);
        self.image.tree_is_replay(all, d.body);
        Self::sync_holds_all(d, self.image, all);
        d.synced_bytes_are_held(self.layout.log_at(self.head.half), self.reach() as int);
        d.synced_bytes_are_held(self.layout.log_at(self.head.half), self.head.len as int);
        assert forall|i: int| 0 <= i < (kept + flushing).len() implies #[trigger] (kept + flushing)[i] == all[i] by {}
        assert forall|i: int| 0 <= i < pending.len() implies #[trigger] pending[i] == all[kept.len() + flushing.len() + i] by {}
        assert forall|i: int| 0 <= i < self.mark@ implies #[trigger] pending.take(self.mark@ as int)[i] == pending[i] by {}
    }

    /// Every extent of `ops` reads the same after a write that misses the
    /// marked bytes.
    proof fn write_misses(d: DiskView, image: Image, ops: Seq<SpecStoredOp>, at: int, data: Seq<u8>)
        requires
            image.inv(ops, d.body),
            0 <= at,
            at + data.len() <= d.body.len(),
            forall|a: int| at <= a < at + data.len() ==> !image.marked(a),
        ensures
            forall|i: int|
                0 <= i < ops.len() ==> extent(#[trigger] ops[i]).of(d.write(at, data).body) == extent(ops[i]).of(
                    d.body,
                ),
    {
        let w = d.write(at, data);
        image.tree_is_replay(ops, d.body);
        assert forall|i: int| 0 <= i < ops.len() implies extent(#[trigger] ops[i]).of(w.body) == extent(ops[i]).of(
            d.body,
        ) by {
            let e = extent(ops[i]);
            assert forall|a: int| e.addr <= a < e.addr + e.len implies w.body[a] == d.body[a] by {
                assert(image.allowed()(a));
            }
            assert(e.of(w.body) =~= e.of(d.body));
        }
    }

    /// A write below the data region that misses the committed log leaves
    /// the invariant standing and every history reading as before.
    proof fn log_write_keeps_inv(&self, at: int, data: Seq<u8>)
        requires
            !self.failed,
            self.inv(),
            !self.flying,
            !self.waiting,
            data.len() > 0,
            0 <= at,
            at + data.len() <= self.layout.data_at,
            ({
                let log = self.layout.log_at(self.head.half);
                at + data.len() <= log || log + self.head.len <= at
            }),
        ensures
            ({
                let d = self.disk.model();
                let w = d.write(at, data);
                &&& self.inv_on(w)
                &&& w.body.len() == d.body.len()
                &&& self.image.tree(w.body) == self.image.tree(d.body)
                &&& resolve_all(self.kept(), w.body) == resolve_all(self.kept(), d.body)
                &&& resolve_all(self.flushing@, w.body) == resolve_all(self.flushing@, d.body)
                &&& resolve_all(self.pending@, w.body) == resolve_all(self.pending@, d.body)
            }),
    {
        let d = self.disk.model();
        let w = d.write(at, data);
        let (kept, rest) = (self.kept(), self.flushing@ + self.pending@);
        let log = log_in(d.body, self.head.half, self.head.len);
        assert(self.all() =~= kept + rest);
        self.image.tree_is_replay(self.all(), d.body);
        Self::log_write_keeps(d, self.image, kept, rest, self.layout, at, data);
        assert forall|a: int| at <= a < at + data.len() implies !self.image.marked(a) by {
            if self.image.marked(a) {
                assert(self.layout.in_data(a));
            }
        }
        Self::write_misses(d, self.image, self.all(), at, data);
        d.held_bytes_survive_write(self.layout.log_at(self.head.half), log, at, data);
        w.held_bytes_read_back(self.layout.log_at(self.head.half), log);
        assert forall|i: int| 0 <= i < kept.len() implies extent(#[trigger] kept[i]).of(w.body) == extent(kept[i]).of(
            d.body,
        ) by {
            assert(kept[i] == self.all()[i]);
        }
        self.held_parts_survive(self.image, at, data);
        assert(self.flushing@.take(self.cut@ as int) =~= Seq::<SpecStoredOp>::empty());
        self.same_bytes_keep(d, w);
    }

    /// A data write to blocks that were free leaves the invariant standing
    /// and every history reading as before. `before` is the image before
    /// the blocks were taken.
    #[verifier::rlimit(30)]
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
                &&& resolve_all(self.kept(), w.body) == resolve_all(self.kept(), d.body)
                &&& resolve_all(self.flushing@, w.body) == resolve_all(self.flushing@, d.body)
                &&& resolve_all(self.pending@, w.body) == resolve_all(self.pending@, d.body)
                &&& forall|c: Crashed|
                    w.may_crash_to(c) ==> recovered(c) == Some(resolve_all(self.kept(), d.body)) || #[trigger] recovered(c)
                        == Some(resolve_all(self.kept() + self.flushing@, d.body))
            }),
    {
        let d = self.disk.model();
        let w = d.write(at, data);
        let (kept, flushing) = (self.kept(), self.flushing@);
        let rest = flushing + self.pending@;
        let half = self.head.half;
        assert(self.all() =~= kept + rest);
        before.tree_is_replay(self.all(), d.body);
        Self::data_write_keeps(d, before, self.image, kept, rest, self.layout, half, self.head.len, at, data);
        Self::write_misses(d, before, self.all(), at, data);
        assert(log_in(w.body, half, self.reach()) =~= log_in(d.body, half, self.reach()));
        if let Some(late) = d.late {
            let run = set_int_range(at, at + data.len());
            let covered = flushing + self.pending@.subrange(self.sure@ as int, self.mark@ as int);
            range_set_properties::<int>(at, at + data.len());
            assert forall|i: int| 0 <= i < covered.len() implies late.union(run).disjoint(
                set_int_range(
                    extent(#[trigger] covered[i]).addr as int,
                    extent(covered[i]).addr + extent(covered[i]).len,
                ),
            ) by {
                let e = extent(covered[i]);
                range_set_properties::<int>(e.addr as int, e.addr + e.len);
                if i < flushing.len() {
                    assert(covered[i] == self.all()[kept.len() + i]);
                } else {
                    assert(covered[i] == self.all()[kept.len() + self.sure@ + i]);
                }
                assert forall|a: int| e.addr <= a < e.addr + e.len implies !run.contains(a) by {
                    assert(before.allowed()(a));
                }
            }
        }
        self.held_parts_survive(before, at, data);
        self.same_bytes_keep(d, w);
        assert(resolve_all(kept + flushing, w.body) =~= resolve_all(kept, w.body) + resolve_all(flushing, w.body));
        assert(resolve_all(kept + flushing, d.body) =~= resolve_all(kept, d.body) + resolve_all(flushing, d.body));
        assert forall|c: Crashed| w.may_crash_to(c) implies recovered(c) == Some(resolve_all(kept, d.body))
            || #[trigger] recovered(c) == Some(resolve_all(kept + flushing, d.body)) by {
            self.crash_on(w, c);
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
            held(d, durable),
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
            held(d.sync(), ops),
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
            held(d, durable),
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
                &&& held(w, durable)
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
