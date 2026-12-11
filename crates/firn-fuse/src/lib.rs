//! FUSE protocol, direct to kernel. trusted, unverified.
//! `/dev/fuse`: several reader threads.
//! io_uring when offered: one pinned thread per CPU, no cross-core wakeup

pub mod abi;
mod mount;
mod request;
mod session;
mod uring;

pub use mount::mount;
pub use request::{forgets, Errno, Op, Out};
pub use session::{serve, Kernel, Options, Serve, MAX_IO};
