//! verified core. `model` is the spec.
//! unproved: `disk` model, planner, blake3, name hash, Arc helpers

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
