//! Why the store refuses.

use crate::model::Error;
use vstd::prelude::*;

verus! {

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum StoreError {
    Fs(Error),
    NoSpace,
    Io,
    Corrupt,
    /// The device is not the size the filesystem was made for.
    Resized,
    /// The filesystem uses a format feature this code does not know.
    Unsupported,
    /// The checkpoint planner produced a history that does not rebuild the
    /// volumes. Nothing was changed.
    BadPlan,
}

} // verus!
