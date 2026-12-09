//! Verified core of firnfs.
//!
//! `model` is the specification. Everything else is executable code proved
//! against it.

use vstd::prelude::*;

pub mod digest;
pub mod disk;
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
