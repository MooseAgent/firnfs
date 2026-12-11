//! The FUSE protocol, spoken directly to the kernel.
//!
//! Requests arrive over `/dev/fuse`, read by several threads. Where the
//! kernel offers it, they move to io_uring queues, one per CPU, each
//! served by a thread pinned to that CPU. A request is then answered on
//! the core its caller runs on, which avoids a cross-core wakeup in each
//! direction.
//!
//! Nothing here is verified. It is trusted to carry requests and replies
//! unchanged.

pub mod abi;
mod mount;
mod request;
mod session;
mod uring;

pub use mount::mount;
pub use request::{forgets, Errno, Op, Out};
pub use session::{serve, Kernel, Options, Serve, MAX_IO};
