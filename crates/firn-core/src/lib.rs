//! verified core. `model` is the spec

use vstd::prelude::*;

mod arc;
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
