//! Why a crash recovers a committed history: the facts a head rests on,
//! and what any crash leaves of them.

#[cfg(verus_keep_ghost)]
use super::image::Image;
#[cfg(verus_keep_ghost)]
use super::layout::Layout;
#[cfg(verus_keep_ghost)]
#[cfg(verus_keep_ghost)]
use super::recovered::*;
#[cfg(verus_keep_ghost)]
use super::store::*;
#[cfg(verus_keep_ghost)]
use crate::disk::{Crashed, DiskView};
#[cfg(verus_keep_ghost)]
use crate::hash::{blake3, no_collision};
#[cfg(verus_keep_ghost)]
use crate::model::SpecOp;
#[cfg(verus_keep_ghost)]
use crate::stored::SpecStoredOp;
#[cfg(verus_keep_ghost)]
use crate::stored::{covered, extent, resolve_all};
#[cfg(verus_keep_ghost)]
use crate::wire::Head;
#[cfg(verus_keep_ghost)]
use crate::wire::{dec_head, dec_head_inverts_enc, dec_log, enc_head};
use vstd::prelude::*;

verus! {

/// Every extent `stored` refers to is on stable storage.
pub(super) open spec fn held(d: DiskView, stored: Seq<SpecStoredOp>) -> bool {
    forall|i: int|
        0 <= i < stored.len() ==> extent(#[trigger] stored[i]).within(d.body.len()) && (extent(stored[i]).len > 0
            ==> d.holds(extent(stored[i]).addr as int, extent(stored[i]).of(d.body)))
}

pub(super) open spec fn older(found: Seq<u8>, head: Head) -> bool {
    dec_head(found) matches Some(other) ==> other.seq < head.seq
}

/// `head` sits intact in `slot`, and all it names is on stable storage:
/// its log, and the data of `base`, then of `last`, the batch it committed.
pub(super) open spec fn settled(d: DiskView, slot: u64, head: Head, base: Seq<SpecStoredOp>, last: Seq<SpecStoredOp>) -> bool {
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
pub(super) open spec fn proposed(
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

pub(super) proof fn held_append(d: DiskView, a: Seq<SpecStoredOp>, b: Seq<SpecStoredOp>)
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

/// Data on stable storage stays there across a write that misses every
/// byte `image` has marked, for operations `image` covers.
pub(super) proof fn held_survives(
    d: DiskView,
    image: Image,
    all: Seq<SpecStoredOp>,
    part: Seq<SpecStoredOp>,
    at: int,
    data: Seq<u8>,
)
    requires
        image.inv(all, d.body),
        held(d, part),
        forall|i: int| 0 <= i < part.len() ==> all.contains(#[trigger] part[i]),
        0 <= at,
        data.len() > 0,
        at + data.len() <= d.body.len(),
        forall|a: int| at <= a < at + data.len() ==> !image.marked(a),
    ensures
        held(d.write(at, data), part),
{
    let w = d.write(at, data);
    image.space_is_replay(all, d.body);
    assert forall|i: int| 0 <= i < part.len() && extent(#[trigger] part[i]).len > 0 implies w.holds(
        extent(part[i]).addr as int,
        extent(part[i]).of(w.body),
    ) by {
        let e = extent(part[i]);
        let j = choose|j: int| 0 <= j < all.len() && all[j] == part[i];
        assert(covered(all[j], image.allowed()));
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
        w.held_bytes_read_back(e.addr as int, e.of(d.body));
    }
}

/// What is on stable storage before a flush ends is there after it.
pub(super) proof fn held_through_flush(d: DiskView, part: Seq<SpecStoredOp>)
    requires
        held(d, part),
        d.late is Some,
    ensures
        held(d.flush_end(), part),
{
    assert forall|i: int| 0 <= i < part.len() && extent(#[trigger] part[i]).len > 0 implies d.flush_end().holds(
        extent(part[i]).addr as int,
        extent(part[i]).of(d.body),
    ) by {
        d.held_bytes_survive_flush(extent(part[i]).addr as int, extent(part[i]).of(d.body));
    }
}

/// A head whose log and data are on stable storage is accepted after any
/// crash, as the history it stands for.
pub(super) proof fn held_head_accepted(d: DiskView, c: Crashed, slot: u64, head: Head, base: Seq<SpecStoredOp>, last: Seq<SpecStoredOp>)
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
pub(super) proof fn accepted_is_intended(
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
pub(super) proof fn recovered_is(c: Crashed, slot: u64, head: Head, history: Seq<SpecOp>)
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
pub(super) proof fn crash_keeps_or_takes(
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

} // verus!
