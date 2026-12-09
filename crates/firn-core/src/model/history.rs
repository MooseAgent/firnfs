#[cfg(verus_keep_ghost)]
use super::{laws::*, op::*, state::*};
use vstd::prelude::*;

verus! {

/// The tree a history of operations builds from an empty filesystem, if
/// every operation in it succeeds.
pub open spec fn replay(ops: Seq<SpecOp>) -> Option<Tree>
    decreases ops.len(),
{
    if ops.len() == 0 {
        Some(init())
    } else {
        match replay(ops.drop_last()) {
            Some(tree) => match apply(tree, ops.last()) {
                Ok(tree) => Some(tree),
                Err(_) => None,
            },
            None => None,
        }
    }
}

pub proof fn replay_wf(ops: Seq<SpecOp>)
    ensures
        replay(ops) matches Some(tree) ==> wf(tree),
    decreases ops.len(),
{
    if ops.len() == 0 {
        init_wf();
    } else {
        replay_wf(ops.drop_last());
        if let Some(tree) = replay(ops.drop_last()) {
            apply_preserves_wf(tree, ops.last());
        }
    }
}

} // verus!
