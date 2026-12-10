//! What the proofs assume of `Arc`. None of it is verified.

use std::sync::Arc;
use vstd::prelude::*;

verus! {

/// The value behind `a`, to change in place. Not verified: `Arc::make_mut`
/// hands out the value itself when nothing else holds it and a copy of it
/// otherwise, and a copy equals what it was copied from.
#[verifier::external_body]
pub fn edit<T: Clone>(a: &mut Arc<T>) -> (t: &mut T)
    ensures
        *t == **old(a),
        **final(a) == *final(t),
{
    Arc::make_mut(a)
}

/// The value behind `a`, moved out if nothing else holds it and copied
/// otherwise. Not verified, for the same reason as `edit`.
#[verifier::external_body]
pub fn own<T: Clone>(a: Arc<T>) -> (t: T)
    ensures
        t == *a,
{
    Arc::unwrap_or_clone(a)
}

/// Not verified: two handles to one allocation hold one value.
#[verifier::external_body]
pub fn shared<T>(a: &Arc<T>, b: &Arc<T>) -> (same: bool)
    ensures
        same ==> **a == **b,
{
    Arc::ptr_eq(a, b)
}

} // verus!
