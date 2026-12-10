//! Operations as the device and the tree hold them: written data is an
//! extent of the device, not bytes.

use crate::disk::Extent;
use crate::model::{Edit, Op};
#[cfg(verus_keep_ghost)]
use crate::model::{Link, SpecEdit, SpecOp};
use vstd::prelude::*;

verus! {

pub type StoredEdit = Edit<Vec<u8>, Extent>;

pub type SpecStoredEdit = Edit<Seq<u8>, Extent>;

pub type StoredOp = Op<Vec<u8>, Extent>;

pub type SpecStoredOp = Op<Seq<u8>, Extent>;

impl View for StoredEdit {
    type V = SpecStoredEdit;

    open spec fn view(&self) -> SpecStoredEdit {
        match *self {
            Edit::Create { at, ino, dir, meta } => Edit::Create { at: at@, ino, dir, meta },
            Edit::Unlink { at, time } => Edit::Unlink { at: at@, time },
            Edit::Rename { from, to, time } => Edit::Rename { from: from@, to: to@, time },
            Edit::Link { ino, at, time } => Edit::Link { ino, at: at@, time },
            Edit::Write { ino, off, data, mtime } => Edit::Write { ino, off, data, mtime },
            Edit::Truncate { ino, len, mtime } => Edit::Truncate { ino, len, mtime },
            Edit::SetMeta { ino, meta } => Edit::SetMeta { ino, meta },
            Edit::SetXattr { ino, name, value, time } => Edit::SetXattr {
                ino,
                time,
                name: name@,
                value: match value {
                    Some(value) => Some(value@),
                    None => None,
                },
            },
            Edit::Reap { ino } => Edit::Reap { ino },
        }
    }
}

impl View for StoredOp {
    type V = SpecStoredOp;

    open spec fn view(&self) -> SpecStoredOp {
        match *self {
            Op::Edit { vol, edit } => Op::Edit { vol, edit: edit@ },
            Op::Fork { from, to } => Op::Fork { from, to },
            Op::Seal { vol } => Op::Seal { vol },
            Op::Drop { vol } => Op::Drop { vol },
        }
    }
}

/// The extent an edit's data sits in, empty for all but `Write`.
pub open spec fn edit_extent(e: SpecStoredEdit) -> Extent {
    match e {
        Edit::Write { data, .. } => data,
        _ => Extent { addr: 0, len: 0 },
    }
}

pub open spec fn extent(op: SpecStoredOp) -> Extent {
    match op {
        Op::Edit { edit, .. } => edit_extent(edit),
        _ => Extent { addr: 0, len: 0 },
    }
}

/// The model edit a stored one stands for, given the device body.
pub open spec fn resolve_edit(e: SpecStoredEdit, body: Seq<u8>) -> SpecEdit {
    match e {
        Edit::Create { at, ino, dir, meta } => Edit::Create { at, ino, dir, meta },
        Edit::Unlink { at, time } => Edit::Unlink { at, time },
        Edit::Rename { from, to, time } => Edit::Rename { from, to, time },
        Edit::Link { ino, at, time } => Edit::Link { ino, at, time },
        Edit::Write { ino, off, data, mtime } => Edit::Write { ino, off, data: data.of(body), mtime },
        Edit::Truncate { ino, len, mtime } => Edit::Truncate { ino, len, mtime },
        Edit::SetMeta { ino, meta } => Edit::SetMeta { ino, meta },
        Edit::SetXattr { ino, name, value, time } => Edit::SetXattr { ino, name, value, time },
        Edit::Reap { ino } => Edit::Reap { ino },
    }
}

pub open spec fn resolve(op: SpecStoredOp, body: Seq<u8>) -> SpecOp {
    match op {
        Op::Edit { vol, edit } => Op::Edit { vol, edit: resolve_edit(edit, body) },
        Op::Fork { from, to } => Op::Fork { from, to },
        Op::Seal { vol } => Op::Seal { vol },
        Op::Drop { vol } => Op::Drop { vol },
    }
}

pub open spec fn resolve_all(ops: Seq<SpecStoredOp>, body: Seq<u8>) -> Seq<SpecOp> {
    Seq::new(ops.len(), |i: int| resolve(ops[i], body))
}

/// Every byte the edit's data occupies is at an allowed address.
pub open spec fn edit_covered(e: SpecStoredEdit, allowed: spec_fn(int) -> bool) -> bool {
    forall|i: int| edit_extent(e).addr <= i < edit_extent(e).addr + edit_extent(e).len ==> #[trigger] allowed(i)
}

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
