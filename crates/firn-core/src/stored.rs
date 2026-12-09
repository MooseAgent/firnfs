//! Operations as the device and the tree hold them: written data is an
//! extent of the device, not bytes.

use crate::disk::Extent;
use crate::model::Op;
#[cfg(verus_keep_ghost)]
use crate::model::{Link, SpecOp};
use vstd::prelude::*;

verus! {

pub type StoredOp = Op<Vec<u8>, Extent>;

pub type SpecStoredOp = Op<Seq<u8>, Extent>;

impl View for StoredOp {
    type V = SpecStoredOp;

    open spec fn view(&self) -> SpecStoredOp {
        match *self {
            Op::Create { at, ino, dir, meta } => Op::Create { at: at@, ino, dir, meta },
            Op::Unlink { at } => Op::Unlink { at: at@ },
            Op::Rename { from, to } => Op::Rename { from: from@, to: to@ },
            Op::Write { ino, off, data, mtime } => Op::Write { ino, off, data, mtime },
            Op::Truncate { ino, len, mtime } => Op::Truncate { ino, len, mtime },
            Op::SetMeta { ino, meta } => Op::SetMeta { ino, meta },
            Op::Reap { ino } => Op::Reap { ino },
        }
    }
}

/// The extent an operation's data sits in, empty for all but `Write`.
pub open spec fn extent(op: SpecStoredOp) -> Extent {
    match op {
        Op::Write { data, .. } => data,
        _ => Extent { addr: 0, len: 0 },
    }
}

/// The model operation a stored one stands for, given the device body.
pub open spec fn resolve(op: SpecStoredOp, body: Seq<u8>) -> SpecOp {
    match op {
        Op::Create { at, ino, dir, meta } => Op::Create { at, ino, dir, meta },
        Op::Unlink { at } => Op::Unlink { at },
        Op::Rename { from, to } => Op::Rename { from, to },
        Op::Write { ino, off, data, mtime } => Op::Write { ino, off, data: data.of(body), mtime },
        Op::Truncate { ino, len, mtime } => Op::Truncate { ino, len, mtime },
        Op::SetMeta { ino, meta } => Op::SetMeta { ino, meta },
        Op::Reap { ino } => Op::Reap { ino },
    }
}

pub open spec fn resolve_all(ops: Seq<SpecStoredOp>, body: Seq<u8>) -> Seq<SpecOp> {
    Seq::new(ops.len(), |i: int| resolve(ops[i], body))
}

/// Every byte the operation's data occupies is at an allowed address.
pub open spec fn covered(op: SpecStoredOp, allowed: spec_fn(int) -> bool) -> bool {
    forall|i: int| extent(op).addr <= i < extent(op).addr + extent(op).len ==> #[trigger] allowed(i)
}

pub proof fn resolve_depends_on_covered(op: SpecStoredOp, allowed: spec_fn(int) -> bool, a: Seq<u8>, b: Seq<u8>)
    requires
        covered(op, allowed),
        extent(op).within(a.len()),
        a.len() == b.len(),
        forall|i: int| allowed(i) ==> a[i] == b[i],
    ensures
        resolve(op, a) == resolve(op, b),
{
    assert(extent(op).of(a) =~= extent(op).of(b));
}

} // verus!
