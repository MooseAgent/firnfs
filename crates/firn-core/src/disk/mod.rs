//! The device as the proofs see it.
//!
//! Trusted: this model is an assumption about hardware and the kernel. A
//! device has a small head, written atomically, and a body, where an
//! unsynced write may leave any bytes in the range it touched.

#[cfg(verus_keep_ghost)]
use crate::wire::HEAD_LEN;
use vstd::prelude::*;

mod file;

pub use file::FileDisk;

verus! {

pub ghost struct DiskView {
    /// Head as read back now.
    pub head: Seq<u8>,
    /// Every head a crash may leave: the last synced one and each one
    /// written since.
    pub heads: Set<Seq<u8>>,
    /// Body as read back now.
    pub body: Seq<u8>,
    /// Body as of the last sync.
    pub stable: Seq<u8>,
    /// Body offsets written since the last sync.
    pub dirty: Set<int>,
}

/// What is on the device after a crash.
pub ghost struct Crashed {
    pub head: Seq<u8>,
    pub body: Seq<u8>,
}

impl DiskView {
    pub open spec fn may_crash_to(self, c: Crashed) -> bool {
        &&& self.heads.contains(c.head)
        &&& c.body.len() == self.stable.len()
        &&& forall|i: int|
            0 <= i < c.body.len() && !self.dirty.contains(i) ==> #[trigger] c.body[i] == self.stable[i]
    }

    /// Nothing is in flight: a crash leaves exactly what is read back now.
    pub open spec fn quiet(self) -> bool {
        &&& self.heads == set![self.head]
        &&& self.dirty == Set::<int>::empty()
        &&& self.stable == self.body
    }

    pub open spec fn write(self, off: int, data: Seq<u8>) -> DiskView {
        DiskView {
            body: self.body.subrange(0, off) + data + self.body.subrange(
                off + data.len(),
                self.body.len() as int,
            ),
            dirty: self.dirty.union(vstd::set_lib::set_int_range(off, off + data.len())),
            ..self
        }
    }

    pub open spec fn write_head(self, head: Seq<u8>) -> DiskView {
        DiskView { head, heads: self.heads.insert(head), ..self }
    }

    pub open spec fn sync(self) -> DiskView {
        DiskView { heads: set![self.head], stable: self.body, dirty: Set::empty(), ..self }
    }
}

pub struct IoError;

/// Every write names the crash states its caller allows, and must show
/// that each state the write can leave is among them. Callers cannot
/// forge `allowed`, so a write that type-checks is one whose crash states
/// were proved acceptable.
pub trait Disk: Sized {
    spec fn model(&self) -> DiskView;

    fn capacity(&self) -> (cap: u64)
        ensures
            cap == self.model().body.len(),
            self.model().stable.len() == cap,
    ;

    fn read_head(&self) -> (head: Result<Vec<u8>, IoError>)
        ensures
            head matches Ok(head) ==> head@ == self.model().head,
    ;

    fn read(&self, off: u64, len: usize) -> (data: Result<Vec<u8>, IoError>)
        requires
            off + len <= self.model().body.len(),
        ensures
            data matches Ok(data) ==> data@ == self.model().body.subrange(off as int, off + len),
    ;

    fn write(&mut self, off: u64, data: &[u8], Ghost(allowed): Ghost<spec_fn(Crashed) -> bool>) -> (done:
        Result<(), IoError>)
        requires
            off + data.len() <= old(self).model().body.len(),
            forall|c: Crashed|
                old(self).model().write(off as int, data@).may_crash_to(c) ==> #[trigger] allowed(c),
        ensures
            done is Ok ==> final(self).model() == old(self).model().write(off as int, data@),
    ;

    fn write_head(&mut self, head: &[u8], Ghost(allowed): Ghost<spec_fn(Crashed) -> bool>) -> (done:
        Result<(), IoError>)
        requires
            head.len() == HEAD_LEN,
            forall|c: Crashed|
                old(self).model().write_head(head@).may_crash_to(c) ==> #[trigger] allowed(c),
        ensures
            done is Ok ==> final(self).model() == old(self).model().write_head(head@),
    ;

    fn sync(&mut self) -> (done: Result<(), IoError>)
        ensures
            done is Ok ==> final(self).model() == old(self).model().sync(),
    ;
}

} // verus!
