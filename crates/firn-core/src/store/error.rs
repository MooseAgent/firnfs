use crate::model::Error;
use vstd::prelude::*;

verus! {

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum StoreError {
    Fs(Error),
    /// no free block
    NoSpace,
    /// no log room this op may use
    LogFull,
    Io,
    /// data block at this address is not what was written there
    Damaged(u64),
    Corrupt,
    /// device size differs from mkfs
    Resized,
    /// unknown format feature
    Unsupported,
    /// planner's history did not rebuild the volumes. nothing changed
    BadPlan,
    /// a draft for a log that is no longer in use. nothing changed
    Overtaken,
}

} // verus!
impl std::fmt::Display for StoreError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(match self {
            StoreError::Fs(e) => return write!(f, "{e:?}"),
            StoreError::NoSpace => "no free block",
            StoreError::LogFull => "the metadata log is full",
            StoreError::Io => "the device failed a read or a write",
            StoreError::Damaged(_) => "a data block does not match its checksum",
            StoreError::Corrupt => {
                "damaged, or not a firnfs image: no head block names a log that matches its digest"
            }
            StoreError::Resized => "its size is not what mkfs made it",
            StoreError::Unsupported => "it uses a feature this firnfs does not know",
            StoreError::BadPlan => "the checkpoint planner is wrong about this filesystem, a bug",
            StoreError::Overtaken => "another checkpoint came first",
        })
    }
}

impl std::error::Error for StoreError {}
