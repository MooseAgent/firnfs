//! Durability: an image of the tree, a log of operations that rebuilds it,
//! and the protocols that move the device forward.
//!
//! The body is two log halves followed by data blocks. One half holds the
//! live log; the head says which and how much of it is committed. Written
//! data goes straight to free data blocks and the log records where. A
//! commit appends to the live half. A checkpoint writes a fresh, shorter log
//! to the other half and switches.

mod error;
mod image;
mod layout;
mod marks;
mod posix;
mod store;

pub use error::*;
pub use image::*;
pub use layout::*;
pub use marks::*;
pub use store::*;
