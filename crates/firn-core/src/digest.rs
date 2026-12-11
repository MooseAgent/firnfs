//! keyed hash of names. trusted: a function of the bytes while the process lives

use std::hash::{BuildHasher, RandomState};
use std::sync::OnceLock;
use vstd::prelude::*;

static KEY: OnceLock<RandomState> = OnceLock::new();

verus! {

pub uninterp spec fn digest(bytes: Seq<u8>) -> u64;

/// SipHash under a per-process random key: names cannot be aimed at one bucket.
/// top bit clear: `h + 3` is a readdir offset
#[verifier::external_body]
pub fn hash(bytes: &[u8]) -> (h: u64)
    ensures
        h == digest(bytes@),
{
    KEY.get_or_init(RandomState::new).hash_one(bytes) >> 1
}

} // verus!
