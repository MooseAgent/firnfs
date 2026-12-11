//! Histories: the volumes a sequence of operations builds from nothing.

#[cfg(verus_keep_ghost)]
use super::{lineage::*, space::*};
use vstd::prelude::*;

verus! {

/// The volumes a history of operations builds from an empty device, if
/// every operation in it succeeds.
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
