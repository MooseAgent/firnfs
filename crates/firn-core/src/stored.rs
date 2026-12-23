//! ops with data as device runs, not bytes

use crate::disk::Extent;
use crate::model::{Edit, Op};
#[cfg(verus_keep_ghost)]
use crate::model::{Link, SpecEdit, SpecOp, BLOCK};
use vstd::prelude::*;

verus! {

/// a write's data: device runs in file order, and a sum of what it
/// puts in each block
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Placed {
    pub runs: Vec<Extent>,
    /// see `disk/sum.rs`. nothing proved rests on them
    pub sums: Vec<u32>,
}

pub ghost struct SpecPlaced {
    pub runs: Seq<Extent>,
    pub sums: Seq<u32>,
}

impl View for Placed {
    type V = SpecPlaced;

    open spec fn view(&self) -> SpecPlaced {
        SpecPlaced { runs: self.runs@, sums: self.sums@ }
    }
}

pub type StoredEdit = Edit<Vec<u8>, Placed>;

pub type SpecStoredEdit = Edit<Seq<u8>, SpecPlaced>;

pub type StoredOp = Op<Vec<u8>, Placed>;

pub type SpecStoredOp = Op<Seq<u8>, SpecPlaced>;

impl View for StoredEdit {
    type V = SpecStoredEdit;

    open spec fn view(&self) -> SpecStoredEdit {
        match *self {
            Edit::Create { at, ino, dir, meta } => Edit::Create { at: at@, ino, dir, meta },
            Edit::Unlink { at, time } => Edit::Unlink { at: at@, time },
            Edit::Rename { from, to, time } => Edit::Rename { from: from@, to: to@, time },
            Edit::Link { ino, at, time } => Edit::Link { ino, at: at@, time },
            Edit::Write { ino, off, data, time } => Edit::Write { ino, off, data: data@, time },
            Edit::Truncate { ino, len, time } => Edit::Truncate { ino, len, time },
            Edit::Punch { ino, off, len, time } => Edit::Punch { ino, off, len, time },
            Edit::Reserve { ino, off, len, time } => Edit::Reserve { ino, off, len, time },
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

/// device runs a Write names, in file order
pub open spec fn edit_runs(e: SpecStoredEdit) -> Seq<Extent> {
    match e {
        Edit::Write { data, .. } => data.runs,
        _ => Seq::empty(),
    }
}

pub open spec fn runs(op: SpecStoredOp) -> Seq<Extent> {
    match op {
        Op::Edit { edit, .. } => edit_runs(edit),
        _ => Seq::empty(),
    }
}

pub open spec fn joined(runs: Seq<Extent>, body: Seq<u8>) -> Seq<u8>
    decreases runs.len(),
{
    if runs.len() == 0 {
        Seq::empty()
    } else {
        joined(runs.drop_last(), body) + runs.last().of(body)
    }
}

pub open spec fn total(runs: Seq<Extent>) -> nat
    decreases runs.len(),
{
    if runs.len() == 0 {
        0
    } else {
        total(runs.drop_last()) + runs.last().len as nat
    }
}

/// all but the last end on a block edge
pub open spec fn shaped(runs: Seq<Extent>) -> bool {
    forall|r: int| 0 <= r < runs.len() - 1 ==> (#[trigger] runs[r]).len % BLOCK == 0
}

pub proof fn total_grows(runs: Seq<Extent>, k: int)
    requires
        0 <= k <= runs.len(),
    ensures
        total(runs.take(k)) <= total(runs),
        k < runs.len() ==> total(runs.take(k + 1)) == total(runs.take(k)) + runs[k].len,
    decreases runs.len() - k,
{
    if k < runs.len() {
        assert(runs.take(k + 1).drop_last() =~= runs.take(k));
        total_grows(runs, k + 1);
    } else {
        assert(runs.take(k) =~= runs);
    }
}

/// bytes the op writes
pub open spec fn data(op: SpecStoredOp, body: Seq<u8>) -> Seq<u8> {
    joined(runs(op), body)
}

pub open spec fn within(op: SpecStoredOp, size: nat) -> bool {
    forall|r: int| 0 <= r < runs(op).len() ==> (#[trigger] runs(op)[r]).within(size)
}

pub open spec fn resolve_edit(e: SpecStoredEdit, body: Seq<u8>) -> SpecEdit {
    match e {
        Edit::Create { at, ino, dir, meta } => Edit::Create { at, ino, dir, meta },
        Edit::Unlink { at, time } => Edit::Unlink { at, time },
        Edit::Rename { from, to, time } => Edit::Rename { from, to, time },
        Edit::Link { ino, at, time } => Edit::Link { ino, at, time },
        Edit::Write { ino, off, data, time } => Edit::Write { ino, off, data: joined(data.runs, body), time },
        Edit::Truncate { ino, len, time } => Edit::Truncate { ino, len, time },
        Edit::Punch { ino, off, len, time } => Edit::Punch { ino, off, len, time },
        Edit::Reserve { ino, off, len, time } => Edit::Reserve { ino, off, len, time },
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

pub open spec fn edit_within(e: SpecStoredEdit, size: nat) -> bool {
    forall|r: int| 0 <= r < edit_runs(e).len() ==> (#[trigger] edit_runs(e)[r]).within(size)
}

pub open spec fn edit_covered(e: SpecStoredEdit, allowed: spec_fn(int) -> bool) -> bool {
    forall|r: int, a: int|
        #![trigger edit_runs(e)[r], allowed(a)]
        0 <= r < edit_runs(e).len() && edit_runs(e)[r].holds(a) ==> allowed(a)
}

pub open spec fn covered(op: SpecStoredOp, allowed: spec_fn(int) -> bool) -> bool {
    forall|r: int, a: int|
        #![trigger runs(op)[r], allowed(a)]
        0 <= r < runs(op).len() && runs(op)[r].holds(a) ==> allowed(a)
}

pub proof fn joined_len(runs: Seq<Extent>, body: Seq<u8>)
    requires
        forall|r: int| 0 <= r < runs.len() ==> (#[trigger] runs[r]).within(body.len()),
    ensures
        joined(runs, body).len() == total(runs),
    decreases runs.len(),
{
    if runs.len() > 0 {
        assert(runs.last() == runs[runs.len() - 1]);
        assert forall|r: int| 0 <= r < runs.drop_last().len() implies (#[trigger] runs.drop_last()[r]).within(
            body.len(),
        ) by {
            assert(runs.drop_last()[r] == runs[r]);
        }
        joined_len(runs.drop_last(), body);
    }
}

pub proof fn joined_same(runs: Seq<Extent>, a: Seq<u8>, b: Seq<u8>)
    requires
        forall|r: int| 0 <= r < runs.len() ==> (#[trigger] runs[r]).of(a) == runs[r].of(b),
    ensures
        joined(runs, a) == joined(runs, b),
    decreases runs.len(),
{
    if runs.len() > 0 {
        assert(runs.last() == runs[runs.len() - 1]);
        assert forall|r: int| 0 <= r < runs.drop_last().len() implies (#[trigger] runs.drop_last()[r]).of(a)
            == runs.drop_last()[r].of(b) by {
            assert(runs.drop_last()[r] == runs[r]);
        }
        joined_same(runs.drop_last(), a, b);
    }
}

/// converse: run lengths known
pub proof fn joined_apart(runs: Seq<Extent>, a: Seq<u8>, b: Seq<u8>)
    requires
        a.len() == b.len(),
        forall|r: int| 0 <= r < runs.len() ==> (#[trigger] runs[r]).within(a.len()),
        joined(runs, a) == joined(runs, b),
    ensures
        forall|r: int| 0 <= r < runs.len() ==> (#[trigger] runs[r]).of(a) == runs[r].of(b),
    decreases runs.len(),
{
    if runs.len() > 0 {
        let (front, e) = (runs.drop_last(), runs.last());
        assert(e == runs[runs.len() - 1]);
        assert forall|r: int| 0 <= r < front.len() implies (#[trigger] front[r]).within(a.len()) by {
            assert(front[r] == runs[r]);
        }
        joined_len(front, a);
        joined_len(front, b);
        let (x, y) = (joined(front, a), joined(front, b));
        assert(x =~= (x + e.of(a)).subrange(0, x.len() as int));
        assert(y =~= (y + e.of(b)).subrange(0, y.len() as int));
        assert(e.of(a) =~= (x + e.of(a)).subrange(x.len() as int, (x + e.of(a)).len() as int));
        assert(e.of(b) =~= (y + e.of(b)).subrange(y.len() as int, (y + e.of(b)).len() as int));
        joined_apart(front, a, b);
        assert forall|r: int| 0 <= r < runs.len() implies (#[trigger] runs[r]).of(a) == runs[r].of(b) by {
            if r < front.len() {
                assert(front[r] == runs[r]);
            }
        }
    }
}

pub proof fn resolve_depends_on_runs(op: SpecStoredOp, a: Seq<u8>, b: Seq<u8>)
    requires
        forall|r: int| 0 <= r < runs(op).len() ==> (#[trigger] runs(op)[r]).of(a) == runs(op)[r].of(b),
    ensures
        resolve(op, a) == resolve(op, b),
        data(op, a) == data(op, b),
{
    joined_same(runs(op), a, b);
}

pub proof fn resolve_depends_on_covered(op: SpecStoredOp, allowed: spec_fn(int) -> bool, a: Seq<u8>, b: Seq<u8>)
    requires
        covered(op, allowed),
        within(op, a.len()),
        a.len() == b.len(),
        forall|i: int| allowed(i) ==> a[i] == b[i],
    ensures
        resolve(op, a) == resolve(op, b),
{
    assert forall|r: int| 0 <= r < runs(op).len() implies (#[trigger] runs(op)[r]).of(a) == runs(op)[r].of(b) by {
        let e = runs(op)[r];
        assert forall|k: int| 0 <= k < e.len implies e.of(a)[k] == e.of(b)[k] by {
            assert(e.holds(e.addr + k));
            assert(allowed(e.addr + k));
        }
        assert(e.of(a) =~= e.of(b));
    }
    resolve_depends_on_runs(op, a, b);
}

} // verus!
