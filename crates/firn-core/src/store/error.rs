use crate::model::Error;
use vstd::prelude::*;

verus! {

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum StoreError {
    Fs(Error),
    NoSpace,
    Io,
    Corrupt,
    /// The checkpoint planner produced a history that does not rebuild the
    /// tree. Nothing was changed.
    BadPlan,
}

} // verus!
