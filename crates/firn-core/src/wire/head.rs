use super::int::*;
use vstd::prelude::*;

verus! {

/// "firnfs", NUL, format version 1.
pub const MAGIC: u64 = 0x0100_7366_6e72_6966;

pub const HEAD_LEN: usize = 24;

/// The head names the live log: which half of the body holds it and how
/// much of it is committed.
pub open spec fn enc_head(half: u64, len: u64) -> Seq<u8> {
    le64(MAGIC) + le64(half) + le64(len)
}

pub open spec fn dec_head(b: Seq<u8>) -> Option<(u64, u64)> {
    if b.len() == HEAD_LEN && u64_at(b, 0) == MAGIC {
        Some((u64_at(b, 8), u64_at(b, 16)))
    } else {
        None
    }
}

pub proof fn dec_head_inverts_enc(half: u64, len: u64)
    ensures
        dec_head(enc_head(half, len)) == Some((half, len)),
        enc_head(half, len).len() == HEAD_LEN,
{
    le_inverts();
    let b = enc_head(half, len);
    assert(b.subrange(0, 8) =~= le64(MAGIC));
    assert(b.subrange(8, 16) =~= le64(half));
    assert(b.subrange(16, 24) =~= le64(len));
}

pub fn put_head(half: u64, len: u64) -> (out: Vec<u8>)
    ensures
        out@ == enc_head(half, len),
{
    let mut out = Vec::with_capacity(HEAD_LEN);
    put_u64(&mut out, MAGIC);
    put_u64(&mut out, half);
    put_u64(&mut out, len);
    out
}

pub fn get_head(buf: &[u8]) -> (head: Option<(u64, u64)>)
    ensures
        head == dec_head(buf@),
{
    if buf.len() != HEAD_LEN {
        return None;
    }
    assert(buf@.skip(0) =~= buf@);
    if get_u64(buf, 0, 0) != MAGIC {
        return None;
    }
    Some((get_u64(buf, 0, 8), get_u64(buf, 0, 16)))
}

} // verus!
