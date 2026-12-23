//! arithmetic of trees that branch 64 ways. span: keys below one slot

#[cfg(verus_keep_ghost)]
use vstd::arithmetic::div_mod::{
    lemma_div_by_multiple_is_strongly_ordered, lemma_div_multiples_vanish,
    lemma_fundamental_div_mod,
};
#[cfg(verus_keep_ghost)]
use vstd::bits::*;
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::std_specs::bits::axiom_u64_trailing_zeros;

verus! {

pub const FAN: usize = 64;

/// power of 64
pub open spec fn tiered(span: nat) -> bool
    decreases span,
{
    span == 1 || (span > 1 && span % 64 == 0 && tiered(span / 64))
}

/// (key / span, key % span). a power of two needs no division
pub fn split(key: u64, span: u64) -> (at: (u64, u64))
    requires
        span > 0,
    ensures
        at.0 == key / span,
        at.1 == key % span,
{
    let mask = span - 1;
    if span & mask != 0 {
        return (key / span, key % span);
    }
    let bits = span.trailing_zeros() as u64;
    proof {
        axiom_u64_trailing_zeros(span);
        assert(span == 1u64 << bits) by (bit_vector)
            requires
                span & mask == 0,
                mask == sub(span, 1),
                bits < 64,
                (span >> bits) & 1u64 == 1u64,
        ;
        lemma_u64_pow2_no_overflow(bits as nat);
        lemma_u64_shl_is_mul(1, bits);
        lemma_u64_shr_is_div(key, bits);
        lemma_u64_low_bits_mask_is_mod(key, bits as nat);
    }
    (key >> bits, key & mask)
}

pub proof fn slot_in_range(span: nat, key: nat)
    requires
        span > 0,
        key < 64 * span,
    ensures
        key / span < 64,
{
    lemma_div_by_multiple_is_strongly_ordered(key as int, 64 * span as int, 64, span as int);
    lemma_div_multiples_vanish(64, span as int);
}

pub proof fn key_splits(span: nat, a: nat, b: nat)
    requires
        span > 0,
    ensures
        (a == b) == (a / span == b / span && a % span == b % span),
{
    lemma_fundamental_div_mod(a as int, span as int);
    lemma_fundamental_div_mod(b as int, span as int);
}

/// no power of 64 lies strictly between
pub proof fn tier_above(span: nat, top: nat)
    requires
        tiered(span),
        tiered(top),
        span < top,
    ensures
        64 * span <= top,
        tiered(64 * span),
    decreases span,
{
    if span > 1 {
        tier_above(span / 64, top / 64);
    }
    assert((64 * span) / 64 == span);
}

/// what is below slot `i` of `room`, and what is not
pub proof fn slot_holds(span: nat, room: nat, i: nat, key: nat)
    requires
        span > 0,
    ensures
        i * span <= key < i * span + span <==> key / span == i,
        key / span == i ==> key % span == key - i * span,
        key / span < i <==> key < i * span,
        i <= room ==> i * span <= room * span,
        (i + 1) * span == i * span + span,
{
    lemma_fundamental_div_mod(key as int, span as int);
    let (s, r) = (key / span, key % span);
    assert(key == span * s + r && 0 <= r < span);
    assert(span * s == s * span) by (nonlinear_arith);
    assert((i + 1) * span == i * span + span) by (nonlinear_arith);
    assert(i <= room ==> i * span <= room * span) by (nonlinear_arith);
    assert(s < i ==> s * span + span <= i * span) by (nonlinear_arith);
    assert(i < s ==> i * span + span <= s * span) by (nonlinear_arith);
}

} // verus!
