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

/// Reads at `base + i`, specified relative to the suffix starting at `base`.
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
