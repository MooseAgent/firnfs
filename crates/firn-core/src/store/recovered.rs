//! What recovery reads from a device: the specification every write is
//! checked against.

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
use crate::stored::{extent, resolve_all};
#[cfg(verus_keep_ghost)]
use crate::wire::Head;
#[cfg(verus_keep_ghost)]
use crate::wire::{dec_head, dec_log};
use vstd::prelude::*;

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

pub(super) proof fn batch_len(ops: Seq<SpecStoredOp>, a: Seq<u8>, b: Seq<u8>)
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
pub(super) proof fn same_extents_same_batch(ops: Seq<SpecStoredOp>, a: Seq<u8>, b: Seq<u8>)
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
pub(super) proof fn same_batch_same_extents(ops: Seq<SpecStoredOp>, a: Seq<u8>, b: Seq<u8>)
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

/// How a history that ends in the first `n` of `ops` reads.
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

/// A log that ends in two runs, split where they meet.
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

/// Histories read end to end.
pub(super) proof fn reads_append(a: Seq<SpecStoredOp>, b: Seq<SpecStoredOp>, body: Seq<u8>)
    ensures
        resolve_all(a + b, body) == resolve_all(a, body) + resolve_all(b, body),
{
    assert(resolve_all(a + b, body) =~= resolve_all(a, body) + resolve_all(b, body));
}

/// Operations found in `all` read the same from two bodies that agree on
/// every extent of `all`.
pub(super) proof fn same_members(all: Seq<SpecStoredOp>, part: Seq<SpecStoredOp>, a: Seq<u8>, b: Seq<u8>)
    requires
        forall|i: int| 0 <= i < part.len() ==> all.contains(#[trigger] part[i]),
        forall|i: int| 0 <= i < all.len() ==> extent(#[trigger] all[i]).of(a) == extent(all[i]).of(b),
    ensures
        batch_data(part, a) == batch_data(part, b),
        resolve_all(part, a) == resolve_all(part, b),
{
    assert forall|i: int| 0 <= i < part.len() implies extent(#[trigger] part[i]).of(a) == extent(part[i]).of(b) by {
        let j = choose|j: int| 0 <= j < all.len() && all[j] == part[i];
        assert(extent(all[j]).of(a) == extent(all[j]).of(b));
    }
    same_extents_same_batch(part, a, b);
}

/// A run of operations inside `all` reads the same from two bodies that
/// agree on every extent of `all`.
pub(super) proof fn same_part(all: Seq<SpecStoredOp>, part: Seq<SpecStoredOp>, lo: int, a: Seq<u8>, b: Seq<u8>)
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

} // verus!
