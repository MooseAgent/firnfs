//! what recovery reads: the spec every write is checked against

#[cfg(verus_keep_ghost)]
use super::crash::*;
#[cfg(verus_keep_ghost)]
use super::layout::Layout;
#[cfg(verus_keep_ghost)]
use super::store::*;
#[cfg(verus_keep_ghost)]
use crate::disk::Crashed;
#[cfg(verus_keep_ghost)]
use crate::hash::blake3;
#[cfg(verus_keep_ghost)]
use crate::model::read;
#[cfg(verus_keep_ghost)]
use crate::model::SpecOp;
#[cfg(verus_keep_ghost)]
use crate::stored::SpecStoredOp;
#[cfg(verus_keep_ghost)]
use crate::stored::{
    data, joined_apart, joined_len, resolve, resolve_all, resolve_depends_on_runs, runs,
};
#[cfg(verus_keep_ghost)]
use crate::wire::Head;
#[cfg(verus_keep_ghost)]
use crate::wire::{dec_head, dec_log};
use vstd::prelude::*;

verus! {

pub open spec fn log_in(body: Seq<u8>, half: u64, len: u64) -> Seq<u8> {
    let at = Layout::of(body.len()).log_at(half);
    body.subrange(at, at + len)
}

pub open spec fn tail_in(body: Seq<u8>, half: u64, from: u64, to: u64) -> Seq<u8> {
    let at = Layout::of(body.len()).log_at(half);
    body.subrange(at + from, at + to)
}

/// in log order
pub open spec fn batch_data(ops: Seq<SpecStoredOp>, body: Seq<u8>) -> Seq<u8>
    decreases ops.len(),
{
    if ops.len() == 0 {
        Seq::empty()
    } else {
        batch_data(ops.drop_last(), body) + data(ops.last(), body)
    }
}

pub open spec fn fit(ops: Seq<SpecStoredOp>, size: nat) -> bool {
    forall|i: int, r: int| 0 <= i < ops.len() && 0 <= r < runs(ops[i]).len() ==> (#[trigger] runs(ops[i])[r]).within(size)
}

/// log and batch data must hash to head's digests.
/// log before batch was durable already: not rehashed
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

/// newer head if it checks out, else older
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

pub(super) proof fn batch_len(ops: Seq<SpecStoredOp>, a: Seq<u8>, b: Seq<u8>)
    requires
        a.len() == b.len(),
        fit(ops, a.len()),
    ensures
        batch_data(ops, a).len() == batch_data(ops, b).len(),
    decreases ops.len(),
{
    if ops.len() > 0 {
        let (front, op) = (ops.drop_last(), ops.last());
        assert(op == ops[ops.len() - 1]);
        assert forall|i: int, r: int| 0 <= i < front.len() && 0 <= r < runs(front[i]).len() implies (#[trigger] runs(
            front[i],
        )[r]).within(a.len()) by {
            assert(front[i] == ops[i]);
        }
        batch_len(front, a, b);
        joined_len(runs(op), a);
        joined_len(runs(op), b);
    }
}

pub(super) proof fn same_extents_same_batch(ops: Seq<SpecStoredOp>, a: Seq<u8>, b: Seq<u8>)
    requires
        forall|i: int, r: int|
            0 <= i < ops.len() && 0 <= r < runs(ops[i]).len() ==> (#[trigger] runs(ops[i])[r]).of(a) == runs(
                ops[i],
            )[r].of(b),
    ensures
        batch_data(ops, a) == batch_data(ops, b),
        resolve_all(ops, a) == resolve_all(ops, b),
    decreases ops.len(),
{
    assert forall|i: int| 0 <= i < ops.len() implies resolve(ops[i], a) == resolve(ops[i], b) by {
        resolve_depends_on_runs(ops[i], a, b);
    }
    assert(resolve_all(ops, a) =~= resolve_all(ops, b));
    if ops.len() > 0 {
        let front = ops.drop_last();
        assert(ops.last() == ops[ops.len() - 1]);
        assert forall|i: int, r: int| 0 <= i < front.len() && 0 <= r < runs(front[i]).len() implies (#[trigger] runs(
            front[i],
        )[r]).of(a) == runs(front[i])[r].of(b) by {
            assert(front[i] == ops[i]);
        }
        same_extents_same_batch(front, a, b);
        resolve_depends_on_runs(ops.last(), a, b);
    }
}

/// converse: run lengths known
pub(super) proof fn same_batch_same_extents(ops: Seq<SpecStoredOp>, a: Seq<u8>, b: Seq<u8>)
    requires
        a.len() == b.len(),
        fit(ops, a.len()),
        batch_data(ops, a) == batch_data(ops, b),
    ensures
        forall|i: int, r: int|
            0 <= i < ops.len() && 0 <= r < runs(ops[i]).len() ==> (#[trigger] runs(ops[i])[r]).of(a) == runs(
                ops[i],
            )[r].of(b),
    decreases ops.len(),
{
    if ops.len() > 0 {
        let (front, op) = (ops.drop_last(), ops.last());
        assert(op == ops[ops.len() - 1]);
        assert forall|i: int, r: int| 0 <= i < front.len() && 0 <= r < runs(front[i]).len() implies (#[trigger] runs(
            front[i],
        )[r]).within(a.len()) by {
            assert(front[i] == ops[i]);
        }
        batch_len(front, a, b);
        joined_len(runs(op), a);
        joined_len(runs(op), b);
        let (x, y) = (batch_data(front, a), batch_data(front, b));
        let (p, q) = (data(op, a), data(op, b));
        assert(x =~= (x + p).subrange(0, x.len() as int));
        assert(y =~= (y + q).subrange(0, y.len() as int));
        assert(p =~= (x + p).subrange(x.len() as int, (x + p).len() as int));
        assert(q =~= (y + q).subrange(y.len() as int, (y + q).len() as int));
        same_batch_same_extents(front, a, b);
        joined_apart(runs(op), a, b);
        assert forall|i: int, r: int| 0 <= i < ops.len() && 0 <= r < runs(ops[i]).len() implies (#[trigger] runs(
            ops[i],
        )[r]).of(a) == runs(ops[i])[r].of(b) by {
            if i < front.len() {
                assert(front[i] == ops[i]);
            }
        }
    }
}

pub(super) proof fn reads_split(kept: Seq<SpecStoredOp>, ops: Seq<SpecStoredOp>, n: int, body: Seq<u8>)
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

pub(super) proof fn log_splits(body: Seq<u8>, half: u64, safe: u64, len: u64, front: Seq<u8>, a: Seq<u8>, b: Seq<u8>)
    requires
        Layout::of(body.len()).log_at(half) + len <= body.len(),
        safe == front.len() + a.len(),
        len == safe + b.len(),
        log_in(body, half, len) == front + (a + b),
    ensures
        log_in(body, half, safe) == front + a,
        tail_in(body, half, safe, len) == b,
{
    let whole = front + (a + b);
    assert(log_in(body, half, safe) =~= whole.subrange(0, safe as int));
    assert(whole.subrange(0, safe as int) =~= front + a);
    assert(tail_in(body, half, safe, len) =~= whole.subrange(safe as int, len as int));
    assert(whole.subrange(safe as int, len as int) =~= b);
}

pub(super) proof fn reads_append(a: Seq<SpecStoredOp>, b: Seq<SpecStoredOp>, body: Seq<u8>)
    ensures
        resolve_all(a + b, body) == resolve_all(a, body) + resolve_all(b, body),
{
    assert(resolve_all(a + b, body) =~= resolve_all(a, body) + resolve_all(b, body));
}

pub(super) proof fn same_members(all: Seq<SpecStoredOp>, part: Seq<SpecStoredOp>, a: Seq<u8>, b: Seq<u8>)
    requires
        forall|i: int| 0 <= i < part.len() ==> all.contains(#[trigger] part[i]),
        forall|i: int, r: int| 0 <= i < all.len() && 0 <= r < runs(all[i]).len() ==> (#[trigger] runs(all[i])[r]).of(a) == runs(all[i])[r].of(b),
    ensures
        batch_data(part, a) == batch_data(part, b),
        resolve_all(part, a) == resolve_all(part, b),
{
    assert forall|i: int, r: int| 0 <= i < part.len() && 0 <= r < runs(part[i]).len() implies (#[trigger] runs(part[i])[r]).of(a) == runs(part[i])[r].of(b) by {
        let j = choose|j: int| 0 <= j < all.len() && all[j] == part[i];
        assert(runs(all[j])[r].of(a) == runs(all[j])[r].of(b));
    }
    same_extents_same_batch(part, a, b);
}

pub(super) proof fn same_part(all: Seq<SpecStoredOp>, part: Seq<SpecStoredOp>, lo: int, a: Seq<u8>, b: Seq<u8>)
    requires
        0 <= lo,
        lo + part.len() <= all.len(),
        part == all.subrange(lo, lo + part.len()),
        forall|i: int, r: int| 0 <= i < all.len() && 0 <= r < runs(all[i]).len() ==> (#[trigger] runs(all[i])[r]).of(a) == runs(all[i])[r].of(b),
    ensures
        batch_data(part, a) == batch_data(part, b),
        resolve_all(part, a) == resolve_all(part, b),
{
    assert forall|i: int, r: int| 0 <= i < part.len() && 0 <= r < runs(part[i]).len() implies (#[trigger] runs(part[i])[r]).of(a) == runs(part[i])[r].of(b) by {
        assert(part[i] == all[lo + i]);
    }
    same_extents_same_batch(part, a, b);
}

} // verus!
