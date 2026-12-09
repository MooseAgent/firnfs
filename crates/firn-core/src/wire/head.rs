use super::int::*;
use vstd::prelude::*;

verus! {

/// "firnfs", NUL, format version 1.
pub const MAGIC: u64 = 0x0100_7366_6e72_6966;

pub const HEAD_LEN: usize = 16;

/// The head names how much of the log is committed.
pub open spec fn enc_head(len: u64) -> Seq<u8> {
    le64(MAGIC) + le64(len)
}

pub open spec fn dec_head(b: Seq<u8>) -> Option<u64> {
    if b.len() == HEAD_LEN && u64_at(b, 0) == MAGIC {
        Some(u64_at(b, 8))
    } else {
        None
    }
}

pub proof fn dec_head_inverts_enc(len: u64)
    ensures
        dec_head(enc_head(len)) == Some(len),
        enc_head(len).len() == HEAD_LEN,
{
    le_inverts();
    let b = enc_head(len);
    assert(b.subrange(0, 8) =~= le64(MAGIC));
    assert(b.subrange(8, 16) =~= le64(len));
}

pub fn put_head(len: u64) -> (out: Vec<u8>)
    ensures
        out@ == enc_head(len),
{
    let mut out = Vec::with_capacity(HEAD_LEN);
    put_u64(&mut out, MAGIC);
    put_u64(&mut out, len);
    out
}

pub fn get_head(buf: &[u8]) -> (len: Option<u64>)
    ensures
        len == dec_head(buf@),
{
    if buf.len() != HEAD_LEN {
        return None;
    }
    assert(buf@.skip(0) =~= buf@);
    if get_u64(buf, 0, 0) != MAGIC {
        return None;
    }
    Some(get_u64(buf, 0, 8))
}

} // verus!
