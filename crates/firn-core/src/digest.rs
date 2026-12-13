//! keyed hash of names. trusted: deterministic within one process

use std::hash::{BuildHasher, RandomState};
use std::sync::OnceLock;
use vstd::prelude::*;

static KEY: OnceLock<RandomState> = OnceLock::new();

verus! {

pub uninterp spec fn digest(bytes: Seq<u8>) -> u64;

/// per-process key: names cannot aim at one bucket
#[verifier::external_body]
pub fn hash(bytes: &[u8]) -> (h: u64)
    ensures
        h == digest(bytes@),
{
    // top bit clear: `h + 3` is a readdir offset
    KEY.get_or_init(RandomState::new).hash_one(bytes) >> 1
}

} // verus!
