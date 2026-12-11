//! BLAKE3. trusted: the crate, and `no_collision`.
//! crash safety rests on both

use crate::wire::{get_u64, put_u64};
#[cfg(verus_keep_ghost)]
use crate::wire::{le64, le_inverts, u64_at};
use vstd::prelude::*;

verus! {

/// four words, stored order
#[derive(Clone, Copy, Debug)]
pub struct Digest {
    pub a: u64,
    pub b: u64,
    pub c: u64,
    pub d: u64,
}

pub const DIGEST_LEN: usize = 32;

pub uninterp spec fn blake3(bytes: Seq<u8>) -> Digest;

#[verifier::external_body]
pub proof fn no_collision(x: Seq<u8>, y: Seq<u8>)
    requires
        blake3(x) == blake3(y),
    ensures
        x == y,
{
}

pub open spec fn enc_digest(d: Digest) -> Seq<u8> {
    le64(d.a) + le64(d.b) + le64(d.c) + le64(d.d)
}

pub open spec fn dec_digest(b: Seq<u8>) -> Digest {
    Digest { a: u64_at(b, 0), b: u64_at(b, 8), c: u64_at(b, 16), d: u64_at(b, 24) }
}

pub proof fn dec_digest_inverts_enc(d: Digest)
    ensures
        dec_digest(enc_digest(d)) == d,
        enc_digest(d).len() == DIGEST_LEN,
{
    le_inverts();
    let b = enc_digest(d);
    assert(b.subrange(0, 8) =~= le64(d.a));
    assert(b.subrange(8, 16) =~= le64(d.b));
    assert(b.subrange(16, 24) =~= le64(d.c));
    assert(b.subrange(24, 32) =~= le64(d.d));
}

/// ends with digest of the rest
pub open spec fn sealed(b: Seq<u8>) -> bool {
    let body = b.len() - DIGEST_LEN;
    body >= 0 && dec_digest(b.subrange(body, b.len() as int)) == blake3(b.subrange(0, body))
}

impl Digest {
    pub fn same(&self, other: &Digest) -> (same: bool)
        ensures
            same == (*self == *other),
    {
        self.a == other.a && self.b == other.b && self.c == other.c && self.d == other.d
    }

    pub fn put(&self, out: &mut Vec<u8>)
        ensures
            final(out)@ == old(out)@ + enc_digest(*self),
    {
        put_u64(out, self.a);
        put_u64(out, self.b);
        put_u64(out, self.c);
        put_u64(out, self.d);
        assert(out@ =~= old(out)@ + enc_digest(*self));
    }

    /// spec relative to suffix at `base`
    pub fn get(buf: &[u8], base: usize, i: usize) -> (d: Digest)
        requires
            base + i + DIGEST_LEN <= buf.len(),
        ensures
            d == dec_digest(buf@.skip(base as int).subrange(i as int, i + DIGEST_LEN)),
    {
        let ghost whole = buf@.skip(base as int);
        let ghost part = whole.subrange(i as int, i + DIGEST_LEN);
        assert(part.subrange(0, 8) =~= whole.subrange(i as int, i + 8));
        assert(part.subrange(8, 16) =~= whole.subrange(i + 8, i + 16));
        assert(part.subrange(16, 24) =~= whole.subrange(i + 16, i + 24));
        assert(part.subrange(24, 32) =~= whole.subrange(i + 24, i + 32));
        Digest {
            a: get_u64(buf, base, i),
            b: get_u64(buf, base, i + 8),
            c: get_u64(buf, base, i + 16),
            d: get_u64(buf, base, i + 24),
        }
    }
}

/// readable mid-stream
#[verifier::external_body]
pub struct Hasher {
    inner: ::blake3::Hasher,
}

impl Hasher {
    pub uninterp spec fn fed(&self) -> Seq<u8>;

    #[verifier::external_body]
    pub fn new() -> (hasher: Hasher)
        ensures
            hasher.fed() == Seq::<u8>::empty(),
    {
        Hasher { inner: ::blake3::Hasher::new() }
    }

    #[verifier::external_body]
    pub fn feed(&mut self, bytes: &[u8])
        ensures
            final(self).fed() == old(self).fed() + bytes@,
    {
        self.inner.update(bytes);
    }

    #[verifier::external_body]
    pub fn digest(&self) -> (digest: Digest)
        ensures
            digest == blake3(self.fed()),
    {
        let bytes = self.inner.finalize();
        let word = |at: usize| u64::from_le_bytes(bytes.as_bytes()[at..at + 8].try_into().expect("eight bytes"));
        Digest { a: word(0), b: word(8), c: word(16), d: word(24) }
    }

    #[verifier::external_body]
    pub fn fork(&self) -> (hasher: Hasher)
        ensures
            hasher.fed() == self.fed(),
    {
        Hasher { inner: self.inner.clone() }
    }
}

} // verus!
