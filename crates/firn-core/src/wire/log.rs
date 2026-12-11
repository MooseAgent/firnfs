//! A log: operations one after another.

#[cfg(verus_keep_ghost)]
use super::{frame::dec_ignores_rest, op::*};
#[cfg(verus_keep_ghost)]
use crate::stored::SpecStoredOp;
use vstd::prelude::*;

verus! {

pub open spec fn enc_log(ops: Seq<SpecStoredOp>) -> Seq<u8>
    decreases ops.len(),
{
    if ops.len() == 0 {
        Seq::empty()
    } else {
        enc_log(ops.drop_last()) + enc_op(ops.last())
    }
}

/// `None` unless `b` is exactly a sequence of operations.
pub open spec fn dec_log(b: Seq<u8>) -> Option<Seq<SpecStoredOp>>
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

pub open spec fn all_encodable(ops: Seq<SpecStoredOp>) -> bool {
    forall|i: int| 0 <= i < ops.len() ==> encodable(#[trigger] ops[i])
}

pub proof fn enc_log_concat(a: Seq<SpecStoredOp>, b: Seq<SpecStoredOp>)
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

pub proof fn dec_log_inverts_enc(ops: Seq<SpecStoredOp>)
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
        assert(seq![head].drop_last() =~= Seq::<SpecStoredOp>::empty());
        assert(enc_log(Seq::<SpecStoredOp>::empty()) =~= Seq::<u8>::empty());
        assert(enc_log(seq![head]) =~= enc_op(head));
        dec_inverts_enc_op(head, enc_log(tail));
        assert((enc_op(head) + enc_log(tail)).skip(enc_op(head).len() as int) =~= enc_log(tail));
        dec_log_inverts_enc(tail);
    }
}

pub proof fn dec_log_concat(a: Seq<u8>, b: Seq<u8>)
    requires
        dec_log(a) is Some,
        dec_log(b) is Some,
    ensures
        dec_log(a + b) == Some(dec_log(a).unwrap() + dec_log(b).unwrap()),
    decreases a.len(),
{
    if a.len() == 0 {
        assert(a + b =~= b);
        assert(dec_log(a).unwrap() + dec_log(b).unwrap() =~= dec_log(b).unwrap());
    } else {
        let (op, len) = dec_op(a).unwrap();
        dec_ignores_rest(a, b);
        assert((a + b).skip(len) =~= a.skip(len) + b);
        dec_log_concat(a.skip(len), b);
        let (x, y) = (dec_log(a.skip(len)).unwrap(), dec_log(b).unwrap());
        assert(seq![op] + (x + y) =~= (seq![op] + x) + y);
    }
}

} // verus!
