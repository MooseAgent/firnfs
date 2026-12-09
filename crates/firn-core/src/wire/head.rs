use super::int::*;
#[cfg(verus_keep_ghost)]
use crate::digest::digest;
use crate::digest::{mix_more, START};
use vstd::prelude::*;
use vstd::slice::slice_subrange;

verus! {

/// "firnfs", NUL, format version 2.
pub const MAGIC: u64 = 0x0200_7366_6e72_6966;

pub const HEAD_LEN: usize = 40;

pub const SUMMED: usize = 32;

/// The head names the live log: which half of the body holds it, how much
/// of it is committed, and the digest of that much. Its last word is the
/// digest of the words before it.
pub open spec fn enc_head(half: u64, len: u64, sum: u64) -> Seq<u8> {
    let named = le64(MAGIC) + le64(half) + le64(len) + le64(sum);
    named + le64(digest(named))
}

pub open spec fn dec_head(b: Seq<u8>) -> Option<(u64, u64, u64)> {
    if b.len() == HEAD_LEN && u64_at(b, 0) == MAGIC && u64_at(b, 32) == digest(b.subrange(0, SUMMED as int)) {
        Some((u64_at(b, 8), u64_at(b, 16), u64_at(b, 24)))
    } else {
        None
    }
}

pub proof fn dec_head_inverts_enc(half: u64, len: u64, sum: u64)
    ensures
        dec_head(enc_head(half, len, sum)) == Some((half, len, sum)),
        enc_head(half, len, sum).len() == HEAD_LEN,
{
    le_inverts();
    let named = le64(MAGIC) + le64(half) + le64(len) + le64(sum);
    let b = enc_head(half, len, sum);
    assert(b.subrange(0, 32) =~= named);
    assert(b.subrange(0, 8) =~= le64(MAGIC));
    assert(b.subrange(8, 16) =~= le64(half));
    assert(b.subrange(16, 24) =~= le64(len));
    assert(b.subrange(24, 32) =~= le64(sum));
    assert(b.subrange(32, 40) =~= le64(digest(named)));
}

pub fn put_head(half: u64, len: u64, sum: u64) -> (out: Vec<u8>)
    ensures
        out@ == enc_head(half, len, sum),
{
    let mut out = Vec::with_capacity(HEAD_LEN);
    put_u64(&mut out, MAGIC);
    put_u64(&mut out, half);
    put_u64(&mut out, len);
    put_u64(&mut out, sum);
    let check = mix_more(START, out.as_slice());
    put_u64(&mut out, check);
    out
}

pub fn get_head(buf: &[u8]) -> (head: Option<(u64, u64, u64)>)
    ensures
        head == dec_head(buf@),
{
    if buf.len() != HEAD_LEN {
        return None;
    }
    assert(buf@.skip(0) =~= buf@);
    let named = slice_subrange(buf, 0, SUMMED);
    if get_u64(buf, 0, 0) != MAGIC || get_u64(buf, 0, 32) != mix_more(START, named) {
        return None;
    }
    Some((get_u64(buf, 0, 8), get_u64(buf, 0, 16), get_u64(buf, 0, 24)))
}

} // verus!
