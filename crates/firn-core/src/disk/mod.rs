//! The device as the proofs see it.
//!
//! Trusted: this model is an assumption about hardware and the kernel. A
//! device has two small head slots and a body. An unflushed write to the
//! body may leave any bytes in the range it touched. An unflushed write to
//! a slot may leave the old head, the new one, or bytes that do not pass
//! for a head.

#[cfg(verus_keep_ghost)]
#[cfg(verus_keep_ghost)]
use crate::hash::sealed;
#[cfg(verus_keep_ghost)]
use crate::wire::HEAD_LEN;
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::set_lib::{range_set_properties, set_int_range};

mod file;

pub use file::FileDisk;

/// A flush that has begun. Waiting for it needs no access to the device,
/// so other work can use the device meanwhile.
pub struct Pending {
    wait: Box<dyn FnOnce() -> Result<(), IoError>>,
}

/// Proof that a flush finished. Only `Pending::wait` makes one.
pub struct Done {
    _made_by_wait: (),
}

impl Pending {
    pub fn new(wait: impl FnOnce() -> Result<(), IoError> + 'static) -> Pending {
        Pending {
            wait: Box::new(wait),
        }
    }

    pub fn wait(self) -> Result<Done, IoError> {
        (self.wait)().map(|()| Done { _made_by_wait: () })
    }
}

verus! {

pub ghost struct DiskView {
    /// The two head slots as read back now.
    pub head: Seq<Seq<u8>>,
    /// The head slots as of the last flush.
    pub stable_head: Seq<Seq<u8>>,
    /// Body as read back now.
    pub body: Seq<u8>,
    /// Body as of the last sync.
    pub stable: Seq<u8>,
    /// Body offsets written since the last sync.
    pub dirty: Set<int>,
    /// While a flush is in progress, the body offsets written since it
    /// began. The flush does not cover those.
    pub late: Option<Set<int>>,
}

/// What is on the device after a crash.
pub ghost struct Crashed {
    pub head: Seq<Seq<u8>>,
    pub body: Seq<u8>,
}

impl DiskView {
    pub open spec fn wf(self) -> bool {
        self.head.len() == 2 && self.stable_head.len() == 2 && self.stable.len() == self.body.len()
    }

    /// What a crash may leave in slot `k`: what the last flush made
    /// durable, or, if the slot was written since, the new head or a torn
    /// mix. A torn slot is not sealed: its last bytes are not the digest
    /// of the rest. That is the assumption that replaces an atomic write.
    pub open spec fn slot_may(self, k: int, found: Seq<u8>) -> bool {
        found == self.stable_head[k] || (self.head[k] != self.stable_head[k] && (found == self.head[k]
            || !sealed(found)))
    }

    pub open spec fn may_crash_to(self, c: Crashed) -> bool {
        &&& c.head.len() == 2
        &&& self.slot_may(0, c.head[0])
        &&& self.slot_may(1, c.head[1])
        &&& c.body.len() == self.stable.len()
        &&& forall|i: int|
            #![trigger c.body[i]]
            0 <= i < c.body.len() && !self.dirty.contains(i) ==> c.body[i] == self.stable[i]
    }

    /// Nothing is in flight: a crash leaves exactly what is read back now.
    pub open spec fn quiet(self) -> bool {
        &&& self.stable_head == self.head
        &&& self.dirty == Set::<int>::empty()
        &&& self.stable == self.body
        &&& self.late is None
    }

    pub open spec fn write(self, off: int, data: Seq<u8>) -> DiskView {
        DiskView {
            body: self.body.subrange(0, off) + data + self.body.subrange(
                off + data.len(),
                self.body.len() as int,
            ),
            dirty: self.dirty.union(set_int_range(off, off + data.len())),
            late: match self.late {
                Some(late) => Some(late.union(set_int_range(off, off + data.len()))),
                None => None,
            },
            ..self
        }
    }

    pub open spec fn write_head(self, k: int, head: Seq<u8>) -> DiskView {
        DiskView { head: self.head.update(k, head), ..self }
    }

    /// A flush with nothing written while it ran.
    pub open spec fn sync(self) -> DiskView {
        DiskView { stable_head: self.head, stable: self.body, dirty: Set::empty(), late: None, ..self }
    }

    pub open spec fn flush_begin(self) -> DiskView {
        DiskView { late: Some(Set::empty()), ..self }
    }

    /// The flush made durable what was written before it began. Offsets
    /// written since then stay as they were: possibly torn.
    pub open spec fn flush_end(self) -> DiskView {
        let late = self.late.unwrap();
        DiskView {
            stable_head: self.head,
            stable: Seq::new(
                self.stable.len(),
                |i: int|
                    if late.contains(i) {
                        self.stable[i]
                    } else {
                        self.body[i]
                    },
            ),
            dirty: self.dirty.intersect(late),
            late: None,
            ..self
        }
    }

    /// `bytes` sit at `at`, on stable storage, with no write over them in
    /// flight.
    pub open spec fn holds(self, at: int, bytes: Seq<u8>) -> bool {
        let end = at + bytes.len();
        &&& 0 <= at
        &&& end <= self.stable.len() == self.body.len()
        &&& self.stable.subrange(at, end) == bytes
        &&& self.body.subrange(at, end) == bytes
        &&& self.dirty.disjoint(set_int_range(at, end))
    }

    pub proof fn held_bytes_read_back(self, at: int, bytes: Seq<u8>)
        requires
            self.holds(at, bytes),
        ensures
            self.body.subrange(at, at + bytes.len()) == bytes,
    {
    }

    pub proof fn held_bytes_survive_crash(self, c: Crashed, at: int, bytes: Seq<u8>)
        requires
            self.holds(at, bytes),
            self.may_crash_to(c),
        ensures
            c.body.subrange(at, at + bytes.len()) == bytes,
    {
        let end = at + bytes.len();
        range_set_properties::<int>(at, end);
        let kept = c.body.subrange(at, end);
        assert forall|j: int| 0 <= j < bytes.len() implies kept[j] == bytes[j] by {
            assert(set_int_range(at, end).contains(at + j));
            assert(c.body[at + j] == self.stable[at + j]);
            assert(self.stable.subrange(at, end)[j] == self.stable[at + j]);
        }
        assert(kept =~= bytes);
    }

    pub proof fn held_bytes_survive_write(self, at: int, bytes: Seq<u8>, off: int, data: Seq<u8>)
        requires
            self.holds(at, bytes),
            0 <= off,
            off + data.len() <= self.body.len(),
            off + data.len() <= at || at + bytes.len() <= off,
        ensures
            self.write(off, data).holds(at, bytes),
    {
        let end = at + bytes.len();
        let after = self.write(off, data);
        range_set_properties::<int>(at, end);
        range_set_properties::<int>(off, off + data.len());
        assert(after.body.subrange(at, end) =~= self.body.subrange(at, end));
    }

    pub proof fn quiet_bytes_are_held(self, at: int, len: int)
        requires
            self.quiet(),
            0 <= at,
            0 <= len,
            at + len <= self.body.len(),
        ensures
            self.holds(at, self.body.subrange(at, at + len)),
    {
    }

    pub proof fn flushed_bytes_are_held(self, at: int, len: int)
        requires
            0 <= at,
            0 <= len,
            at + len <= self.body.len() == self.stable.len(),
            self.late matches Some(late) && late.disjoint(set_int_range(at, at + len)),
        ensures
            self.flush_end().holds(at, self.body.subrange(at, at + len)),
    {
        range_set_properties::<int>(at, at + len);
        assert(self.flush_end().stable.subrange(at, at + len) =~= self.body.subrange(at, at + len));
    }

    pub proof fn held_bytes_survive_flush(self, at: int, bytes: Seq<u8>)
        requires
            self.holds(at, bytes),
            self.late is Some,
        ensures
            self.flush_end().holds(at, bytes),
    {
        let end = at + bytes.len();
        assert forall|j: int| 0 <= j < bytes.len() implies self.flush_end().stable.subrange(at, end)[j]
            == bytes[j] by {
            assert(self.stable.subrange(at, end)[j] == self.stable[at + j]);
            assert(self.body.subrange(at, end)[j] == self.body[at + j]);
        }
        assert(self.flush_end().stable.subrange(at, end) =~= bytes);
    }

    pub proof fn synced_bytes_are_held(self, at: int, len: int)
        requires
            0 <= at,
            0 <= len,
            at + len <= self.body.len(),
        ensures
            self.sync().holds(at, self.body.subrange(at, at + len)),
    {
    }
}

pub struct IoError;

#[verifier::external_type_specification]
#[verifier::external_body]
#[allow(dead_code)]
pub struct ExPending(Pending);

#[verifier::external_type_specification]
#[verifier::external_body]
#[allow(dead_code)]
pub struct ExDone(Done);

pub assume_specification[ Pending::wait ](pending: Pending) -> Result<Done, IoError>;

/// Addresses below `n`, as a predicate value.
pub open spec fn below(n: nat) -> spec_fn(int) -> bool {
    |i: int| 0 <= i < n
}

/// A run of bytes in the body.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Extent {
    pub addr: u64,
    pub len: u64,
}

impl Extent {
    pub open spec fn of(self, body: Seq<u8>) -> Seq<u8> {
        body.subrange(self.addr as int, self.addr + self.len)
    }

    pub open spec fn within(self, size: nat) -> bool {
        self.addr + self.len <= size
    }
}

/// Every write names the crash states its caller allows, and must show
/// that each state the write can leave is among them. Callers cannot
/// forge `allowed`, so a write that type-checks is one whose crash states
/// were proved acceptable.
pub trait Disk: Sized {
    spec fn model(&self) -> DiskView;

    fn capacity(&self) -> (cap: u64)
        ensures
            cap == self.model().body.len(),
            self.model().wf(),
    ;

    fn read_head(&self, slot: u64) -> (head: Result<Vec<u8>, IoError>)
        requires
            slot < 2,
        ensures
            head matches Ok(head) ==> head@ == self.model().head[slot as int],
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

    /// At most one write to a slot between flushes, and none while a flush
    /// is in progress.
    fn write_head(&mut self, slot: u64, head: &[u8], Ghost(allowed): Ghost<spec_fn(Crashed) -> bool>) -> (done:
        Result<(), IoError>)
        requires
            slot < 2,
            head.len() == HEAD_LEN,
            old(self).model().late is None,
            old(self).model().head[slot as int] == old(self).model().stable_head[slot as int],
            forall|c: Crashed|
                old(self).model().write_head(slot as int, head@).may_crash_to(c) ==> #[trigger] allowed(c),
        ensures
            done is Ok ==> final(self).model() == old(self).model().write_head(slot as int, head@),
    ;

    fn sync(&mut self) -> (done: Result<(), IoError>)
        ensures
            done is Ok ==> final(self).model() == old(self).model().sync(),
    ;

    /// Starts a flush of everything written so far. Trusted: the `Done`
    /// later given to `flush_end` comes from waiting on this `Pending`.
    fn flush_begin(&mut self) -> (pending: Pending)
        requires
            old(self).model().late is None,
        ensures
            final(self).model() == old(self).model().flush_begin(),
    ;

    fn flush_end(&mut self, done: Done)
        requires
            old(self).model().late is Some,
        ensures
            final(self).model() == old(self).model().flush_end(),
    ;
}

} // verus!
