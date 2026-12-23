//! little-endian

use vstd::bytes::*;
use vstd::prelude::*;
use vstd::slice::slice_subrange;

verus! {

pub open spec fn le64(x: u64) -> Seq<u8> {
    spec_u64_to_le_bytes(x)
}

pub open spec fn u64_at(b: Seq<u8>, i: int) -> u64 {
    spec_u64_from_le_bytes(b.subrange(i, i + 8))
}

pub proof fn le_inverts()
    ensures
        forall|x: u64| #[trigger] le64(x).len() == 8 && spec_u64_from_le_bytes(le64(x)) == x,
{
    lemma_auto_spec_u64_to_from_le_bytes();
}

pub open spec fn le32(x: u32) -> Seq<u8> {
    spec_u32_to_le_bytes(x)
}

pub open spec fn u32_at(b: Seq<u8>, i: int) -> u32 {
    spec_u32_from_le_bytes(b.subrange(i, i + 4))
}

pub proof fn le32_inverts()
    ensures
        forall|x: u32| #[trigger] le32(x).len() == 4 && spec_u32_from_le_bytes(le32(x)) == x,
{
    lemma_auto_spec_u32_to_from_le_bytes();
}

/// `lo` in low half
pub open spec fn pair(lo: u32, hi: u32) -> u64 {
    lo as u64 | (hi as u64) << 32
}

pub open spec fn lo(x: u64) -> u32 {
    (x & 0xffff_ffff) as u32
}

pub open spec fn hi(x: u64) -> u32 {
    (x >> 32) as u32
}

pub proof fn pair_inverts()
    ensures
        forall|a: u32, b: u32| lo(#[trigger] pair(a, b)) == a && hi(pair(a, b)) == b,
{
    assert forall|a: u32, b: u32| lo(#[trigger] pair(a, b)) == a && hi(pair(a, b)) == b by {
        assert(((a as u64 | (b as u64) << 32) & 0xffff_ffff) as u32 == a && ((a as u64 | (b as u64) << 32) >> 32) as u32
            == b) by (bit_vector);
    }
}

pub fn paired(a: u32, b: u32) -> (x: u64)
    ensures
        x == pair(a, b),
{
    a as u64 | (b as u64) << 32
}

pub fn halves(x: u64) -> (ab: (u32, u32))
    ensures
        ab == (lo(x), hi(x)),
{
    ((x & 0xffff_ffff) as u32, (x >> 32) as u32)
}

pub fn put_u64(out: &mut Vec<u8>, x: u64)
    ensures
        final(out)@ == old(out)@ + le64(x),
{
    proof {
        spec_u64_to_le_bytes_to_open(x);
    }
    out.push((x & 0xff) as u8);
    out.push(((x >> 8) & 0xff) as u8);
    out.push(((x >> 16) & 0xff) as u8);
    out.push(((x >> 24) & 0xff) as u8);
    out.push(((x >> 32) & 0xff) as u8);
    out.push(((x >> 40) & 0xff) as u8);
    out.push(((x >> 48) & 0xff) as u8);
    out.push(((x >> 56) & 0xff) as u8);
    assert(out@ =~= old(out)@ + le64(x));
}

pub fn put_u32(out: &mut Vec<u8>, x: u32)
    ensures
        final(out)@ == old(out)@ + le32(x),
{
    let mut bytes = u32_to_le_bytes(x);
    out.append(&mut bytes);
}

pub fn get_u32(buf: &[u8], i: usize) -> (x: u32)
    requires
        i + 4 <= buf.len(),
    ensures
        x == u32_at(buf@, i as int),
{
    u32_from_le_bytes(slice_subrange(buf, i, i + 4))
}

/// spec relative to suffix at `base`
pub fn get_u64(buf: &[u8], base: usize, i: usize) -> (x: u64)
    requires
        base + i + 8 <= buf.len(),
    ensures
        x == u64_at(buf@.skip(base as int), i as int),
{
    assert(buf@.skip(base as int).subrange(i as int, i + 8) =~= buf@.subrange(base + i, base + i + 8));
    u64_from_le_bytes(slice_subrange(buf, base + i, base + i + 8))
}

} // verus!
