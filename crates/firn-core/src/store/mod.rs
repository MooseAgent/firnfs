//! Durability: an image of the volumes, a log of operations that rebuilds it,
//! and the protocols that move the device forward.
//!
//! The body is two log halves followed by data blocks. One half holds the
//! live log; the head says which and how much of it is committed. Written
//! data goes straight to free data blocks and the log records where. A
//! commit appends to the live half. A checkpoint writes a fresh, shorter log
//! to the other half and switches.

mod checkpoint;
mod commit;
mod crash;
mod error;
mod frame;
mod image;
mod layout;
mod marks;
mod posix;
mod recover;
mod recovered;
mod store;

pub use error::*;
pub use image::*;
pub use layout::*;
pub use marks::*;
#[cfg(verus_keep_ghost)]
pub use recovered::*;
pub use store::*;
