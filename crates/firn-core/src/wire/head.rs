//! The head: the small record that names a committed log.

use super::int::*;
#[cfg(verus_keep_ghost)]
use crate::hash::{blake3, dec_digest, dec_digest_inverts_enc, enc_digest, sealed};
use crate::hash::{Digest, Hasher};
use vstd::prelude::*;
use vstd::slice::slice_subrange;

verus! {

/// "firnfs", NUL, and the format version: 7.
pub const MAGIC: u64 = 0x0700_7366_6e72_6966;

/// Bytes before the seal.
pub const NAMED_LEN: usize = 120;

pub const HEAD_LEN: usize = 152;

/// A head names one committed state. The device has two slots for heads;
/// each commit writes the one that does not hold the newest.
#[derive(Clone, Copy)]
pub struct Head {
    /// Counts commits. The head with the larger one is newer.
    pub seq: u64,
    /// Which half of the body holds the log.
    pub half: u64,
    /// How much of the log is committed.
    pub len: u64,
    /// The log up to here was durable, data included, before this head was
    /// written. Past it is the batch this head commits.
    pub safe: u64,
    /// Size of the body the filesystem was made for. The layout follows
    /// from it, so a body of another size is another layout.
    pub size: u64,
    /// One bit per format feature a reader must know to read this
    /// filesystem. None is defined yet.
    pub flags: u64,
    /// Digest of the committed log.
    pub log: Digest,
    /// Digest of the data the batch's writes refer to, in log order.
    pub data: Digest,
}

pub open spec fn enc_named(h: Head) -> Seq<u8> {
    le64(MAGIC) + le64(h.seq) + le64(h.half) + le64(h.len) + le64(h.safe) + le64(h.size) + le64(h.flags)
        + enc_digest(h.log) + enc_digest(h.data)
}

/// The named fields, then their digest. A slot torn by a crash does not
/// carry a matching digest, so it does not decode.
pub open spec fn enc_head(h: Head) -> Seq<u8> {
    enc_named(h) + enc_digest(blake3(enc_named(h)))
}

pub open spec fn dec_head(b: Seq<u8>) -> Option<Head> {
    if b.len() == HEAD_LEN && sealed(b) && u64_at(b, 0) == MAGIC {
        Some(
            Head {
                seq: u64_at(b, 8),
                half: u64_at(b, 16),
                len: u64_at(b, 24),
                safe: u64_at(b, 32),
                size: u64_at(b, 40),
                flags: u64_at(b, 48),
                log: dec_digest(b.subrange(56, 88)),
                data: dec_digest(b.subrange(88, 120)),
            },
        )
    } else {
        None
    }
}

pub proof fn dec_head_inverts_enc(h: Head)
    ensures
        dec_head(enc_head(h)) == Some(h),
        enc_head(h).len() == HEAD_LEN,
        sealed(enc_head(h)),
{
    le_inverts();
    dec_digest_inverts_enc(h.log);
    dec_digest_inverts_enc(h.data);
    dec_digest_inverts_enc(blake3(enc_named(h)));
    let b = enc_head(h);
    assert(b.subrange(0, NAMED_LEN as int) =~= enc_named(h));
    assert(b.subrange(NAMED_LEN as int, HEAD_LEN as int) =~= enc_digest(blake3(enc_named(h))));
    assert(b.subrange(0, 8) =~= le64(MAGIC));
    assert(b.subrange(8, 16) =~= le64(h.seq));
    assert(b.subrange(16, 24) =~= le64(h.half));
    assert(b.subrange(24, 32) =~= le64(h.len));
    assert(b.subrange(32, 40) =~= le64(h.safe));
    assert(b.subrange(40, 48) =~= le64(h.size));
    assert(b.subrange(48, 56) =~= le64(h.flags));
    assert(b.subrange(56, 88) =~= enc_digest(h.log));
    assert(b.subrange(88, 120) =~= enc_digest(h.data));
}

pub fn put_head(h: &Head) -> (out: Vec<u8>)
    ensures
        out@ == enc_head(*h),
{
    let mut out = Vec::with_capacity(HEAD_LEN);
    put_u64(&mut out, MAGIC);
    put_u64(&mut out, h.seq);
    put_u64(&mut out, h.half);
    put_u64(&mut out, h.len);
    put_u64(&mut out, h.safe);
    put_u64(&mut out, h.size);
    put_u64(&mut out, h.flags);
    h.log.put(&mut out);
    h.data.put(&mut out);
    assert(out@ =~= enc_named(*h));
    let mut hasher = Hasher::new();
    hasher.feed(out.as_slice());
    assert(hasher.fed() =~= out@);
    hasher.digest().put(&mut out);
    out
}

pub fn get_head(buf: &[u8]) -> (head: Option<Head>)
    ensures
        head == dec_head(buf@),
{
    if buf.len() != HEAD_LEN {
        return None;
    }
    assert(buf@.skip(0) =~= buf@);
    let mut hasher = Hasher::new();
    hasher.feed(slice_subrange(buf, 0, NAMED_LEN));
    assert(hasher.fed() =~= buf@.subrange(0, NAMED_LEN as int));
    if !Digest::get(buf, 0, NAMED_LEN).same(&hasher.digest()) || get_u64(buf, 0, 0) != MAGIC {
        return None;
    }
    Some(
        Head {
            seq: get_u64(buf, 0, 8),
            half: get_u64(buf, 0, 16),
            len: get_u64(buf, 0, 24),
            safe: get_u64(buf, 0, 32),
            size: get_u64(buf, 0, 40),
            flags: get_u64(buf, 0, 48),
            log: Digest::get(buf, 0, 56),
            data: Digest::get(buf, 0, 88),
        },
    )
}

} // verus!
