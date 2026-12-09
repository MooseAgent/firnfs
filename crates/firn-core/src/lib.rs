//! Verified core of firnfs.
//!
//! `model` is the specification. The rest is executable code proved against
//! it, except the device model in `disk` and the planner in `tree`, which
//! say why they need no proof.

use vstd::prelude::*;

pub mod digest;
pub mod disk;
pub mod hash;
pub mod model;
pub mod store;
pub mod stored;
pub mod tree;
pub mod wire;

#[allow(unused_braces)]
mod layout {
    use super::*;

    verus! {

    global layout usize is size == 8;

    } // verus!
}
