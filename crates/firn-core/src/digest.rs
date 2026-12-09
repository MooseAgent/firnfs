//! FNV-1a over bytes, resumable. It spreads names over buckets and detects
//! damaged metadata; it is not a defence against an adversary.

use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::wrapping::u64_specs::wrapping_mul;

verus! {

pub const START: u64 = 0xcbf2_9ce4_8422_2325;

const PRIME: u64 = 0x0000_0100_0000_01b3;

pub closed spec fn mix(state: u64, bytes: Seq<u8>) -> u64
    decreases bytes.len(),
{
    if bytes.len() == 0 {
        state
    } else {
        wrapping_mul(mix(state, bytes.drop_last()) ^ bytes.last() as u64, PRIME)
    }
}

pub open spec fn digest(bytes: Seq<u8>) -> u64 {
    mix(START, bytes)
}

pub proof fn mix_nothing(state: u64)
    ensures
        mix(state, Seq::empty()) == state,
{
}

pub proof fn mix_resumes(state: u64, a: Seq<u8>, b: Seq<u8>)
    ensures
        mix(state, a + b) == mix(mix(state, a), b),
    decreases b.len(),
{
    if b.len() == 0 {
        assert(a + b =~= a);
    } else {
        mix_resumes(state, a, b.drop_last());
        assert((a + b).drop_last() =~= a + b.drop_last());
    }
}

pub fn mix_more(state: u64, bytes: &[u8]) -> (out: u64)
    ensures
        out == mix(state, bytes@),
{
    let mut out = state;
    let mut i = 0;
    while i < bytes.len()
        invariant
            i <= bytes.len(),
            out == mix(state, bytes@.take(i as int)),
        decreases bytes.len() - i,
    {
        assert(bytes@.take(i + 1).drop_last() =~= bytes@.take(i as int));
        out = (out ^ bytes[i] as u64).wrapping_mul(PRIME);
        i += 1;
    }
    assert(bytes@.take(i as int) =~= bytes@);
    out
}

} // verus!
