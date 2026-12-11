use crate::model::Error;
use vstd::prelude::*;

verus! {

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum StoreError {
    Fs(Error),
    NoSpace,
    Io,
    Corrupt,
    /// device size differs from mkfs
    Resized,
    /// unknown format feature
    Unsupported,
    /// planner's history did not rebuild the volumes. nothing changed
    BadPlan,
}

} // verus!
