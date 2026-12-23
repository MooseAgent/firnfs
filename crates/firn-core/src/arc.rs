//! trusted Arc facts

use std::sync::Arc;
use vstd::prelude::*;

verus! {

/// trusted: make_mut gives the value or an equal copy
#[verifier::external_body]
pub fn edit<T: Clone>(a: &mut Arc<T>) -> (t: &mut T)
    ensures
        *t == **old(a),
        **final(a) == *final(t),
{
    Arc::make_mut(a)
}

/// trusted, as `edit`
#[verifier::external_body]
pub fn own<T: Clone>(a: Arc<T>) -> (t: T)
    ensures
        t == *a,
{
    Arc::unwrap_or_clone(a)
}

/// trusted: one allocation, one value
#[verifier::external_body]
pub fn shared<T>(a: &Arc<T>, b: &Arc<T>) -> (same: bool)
    ensures
        same ==> **a == **b,
{
    Arc::ptr_eq(a, b)
}

} // verus!
/// their counts are apart in memory. loads of them overlap, the locked
/// increments would wait for one miss after another
pub fn copied<T>(kids: &[Option<Arc<T>>]) -> Vec<Option<Arc<T>>> {
    let counts: usize = kids.iter().flatten().map(Arc::strong_count).sum();
    std::hint::black_box(counts);
    kids.to_vec()
}
