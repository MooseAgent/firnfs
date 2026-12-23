#[cfg(verus_keep_ghost)]
use super::{lineage::*, space::*};
use vstd::prelude::*;

verus! {

/// None if any op fails
pub open spec fn replay(ops: Seq<SpecOp>) -> Option<Space>
    decreases ops.len(),
{
    if ops.len() == 0 {
        Some(init())
    } else {
        match replay(ops.drop_last()) {
            Some(space) => match apply(space, ops.last()) {
                Ok(space) => Some(space),
                Err(_) => None,
            },
            None => None,
        }
    }
}

/// what follows equal states gives equal states
pub proof fn replay_goes_on(a: Seq<SpecOp>, b: Seq<SpecOp>, rest: Seq<SpecOp>)
    requires
        replay(a) == replay(b),
    ensures
        replay(a + rest) == replay(b + rest),
    decreases rest.len(),
{
    if rest.len() == 0 {
        assert(a + rest =~= a);
        assert(b + rest =~= b);
    } else {
        replay_goes_on(a, b, rest.drop_last());
        assert((a + rest).drop_last() =~= a + rest.drop_last());
        assert((b + rest).drop_last() =~= b + rest.drop_last());
    }
}

pub proof fn replay_sound(ops: Seq<SpecOp>)
    ensures
        replay(ops) matches Some(space) ==> sound(space),
    decreases ops.len(),
{
    if ops.len() == 0 {
        init_sound();
    } else {
        replay_sound(ops.drop_last());
        if let Some(space) = replay(ops.drop_last()) {
            apply_preserves_sound(space, ops.last());
        }
    }
}

} // verus!
