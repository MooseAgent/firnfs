#[cfg(verus_keep_ghost)]
use super::op::*;
#[cfg(verus_keep_ghost)]
use crate::model::SpecOp;
use vstd::prelude::*;

verus! {

pub open spec fn enc_log(ops: Seq<SpecOp>) -> Seq<u8>
    decreases ops.len(),
{
    if ops.len() == 0 {
        Seq::empty()
    } else {
        enc_log(ops.drop_last()) + enc_op(ops.last())
    }
}

/// `None` unless `b` is exactly a sequence of operations.
pub open spec fn dec_log(b: Seq<u8>) -> Option<Seq<SpecOp>>
    decreases b.len(),
{
    if b.len() == 0 {
        Some(Seq::empty())
    } else {
        match dec_op(b) {
            Some((op, len)) if 0 < len <= b.len() => match dec_log(b.skip(len)) {
                Some(ops) => Some(seq![op] + ops),
                None => None,
            },
            _ => None,
        }
    }
}

pub open spec fn all_encodable(ops: Seq<SpecOp>) -> bool {
    forall|i: int| 0 <= i < ops.len() ==> encodable(#[trigger] ops[i])
}

pub proof fn enc_log_concat(a: Seq<SpecOp>, b: Seq<SpecOp>)
    ensures
        enc_log(a + b) == enc_log(a) + enc_log(b),
    decreases b.len(),
{
    if b.len() == 0 {
        assert(a + b =~= a);
        assert(enc_log(a) + enc_log(b) =~= enc_log(a));
    } else {
        enc_log_concat(a, b.drop_last());
        assert((a + b).drop_last() =~= a + b.drop_last());
        assert(enc_log(a + b) =~= enc_log(a) + enc_log(b));
    }
}

pub proof fn dec_log_inverts_enc(ops: Seq<SpecOp>)
    requires
        all_encodable(ops),
    ensures
        dec_log(enc_log(ops)) == Some(ops),
    decreases ops.len(),
{
    if ops.len() > 0 {
        let (head, tail) = (ops[0], ops.skip(1));
        assert(ops =~= seq![head] + tail);
        enc_log_concat(seq![head], tail);
        assert(seq![head].drop_last() =~= Seq::<SpecOp>::empty());
        assert(enc_log(Seq::<SpecOp>::empty()) =~= Seq::<u8>::empty());
        assert(enc_log(seq![head]) =~= enc_op(head));
        dec_inverts_enc_op(head, enc_log(tail));
        assert((enc_op(head) + enc_log(tail)).skip(enc_op(head).len() as int) =~= enc_log(tail));
        dec_log_inverts_enc(tail);
    }
}

} // verus!
