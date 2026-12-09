//! Durability: the tree, a log of operations that rebuilds it, and the
//! protocols that move the log on the device forward.
//!
//! The body is two halves. One holds the live log; the head says which and
//! how much of it is committed. A commit appends to the live half. A
//! checkpoint writes a fresh, shorter log to the other half and switches.

#[cfg(verus_keep_ghost)]
use crate::disk::DiskView;
use crate::disk::{Crashed, Disk};
#[cfg(verus_keep_ghost)]
use crate::model::{apply, apply_adds_only_created, created, init, replay};
#[cfg(verus_keep_ghost)]
use crate::model::ROOT;
use crate::model::{Error, Ino, Op, SpecOp, Tree};
use crate::tree::{expand, plan, Fs};
use crate::wire::{get_head, get_op, op_len, put_head, put_op};
#[cfg(verus_keep_ghost)]
use crate::wire::{all_encodable, dec_head, dec_head_inverts_enc, dec_log, enc_log};
#[cfg(verus_keep_ghost)]
use crate::wire::{dec_inverts_enc_op, dec_log_concat, dec_log_inverts_enc};
use vstd::prelude::*;

verus! {

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum StoreError {
    Fs(Error),
    NoSpace,
    Io,
    Corrupt,
    /// The checkpoint planner produced a history that does not rebuild the
    /// tree. Nothing was changed.
    BadPlan,
}

/// Where a half of a body starts.
pub open spec fn start_of(half: u64, size: nat) -> int {
    if half == 0 {
        0
    } else {
        size as int / 2
    }
}

/// The committed log in a body, given what the head says.
pub open spec fn log_in(body: Seq<u8>, half: u64, len: u64) -> Seq<u8> {
    let at = start_of(half, body.len());
    body.subrange(at, at + len)
}

/// The history recovery reads from a crashed device.
pub open spec fn recovered(c: Crashed) -> Option<Seq<SpecOp>> {
    match dec_head(c.head) {
        Some((half, len)) if half <= 1 && len <= c.body.len() / 2 => dec_log(
            log_in(c.body, half, len),
        ),
        _ => None,
    }
}

pub struct Store<D: Disk> {
    disk: D,
    fs: Fs,
    /// Size of each half of the body.
    room: u64,
    /// Which half holds the live log: 0 or 1.
    half: u64,
    /// Committed length of the live log.
    len: u64,
    /// Encoded pending operations.
    pend: Vec<u8>,
    /// Set by the first I/O error. Nothing touches the device afterwards.
    failed: bool,
    #[allow(dead_code)]
    durable: Ghost<Seq<SpecOp>>,
    #[allow(dead_code)]
    pending: Ghost<Seq<SpecOp>>,
}

impl<D: Disk> View for Store<D> {
    type V = Tree;

    closed spec fn view(&self) -> Tree {
        self.fs@
    }
}

impl<D: Disk> Store<D> {
    /// Operations a crash cannot lose.
    pub closed spec fn durable(&self) -> Seq<SpecOp> {
        self.durable@
    }

    /// Operations applied in memory and not yet committed.
    pub closed spec fn pending(&self) -> Seq<SpecOp> {
        self.pending@
    }

    pub closed spec fn failed(&self) -> bool {
        self.failed
    }

    pub closed spec fn device(&self) -> DiskView {
        self.disk.model()
    }

    /// The live log is on stable storage and no head write is in flight.
    /// The other half may hold anything.
    spec fn settled(d: DiskView, half: u64, len: u64) -> bool {
        &&& d.heads == set![d.head]
        &&& d.holds(start_of(half, d.body.len()), log_in(d.body, half, len))
    }

    pub closed spec fn inv(&self) -> bool {
        self.failed || {
            let d = self.disk.model();
            &&& self.fs.inv()
            &&& replay(self.durable@ + self.pending@) == Some(self.fs@)
            &&& self.room == d.body.len() / 2
            &&& d.body.len() <= u64::MAX
            &&& self.half <= 1
            &&& self.len + self.pend@.len() <= self.room
            &&& Self::settled(d, self.half, self.len)
            &&& dec_head(d.head) == Some((self.half, self.len))
            &&& dec_log(log_in(d.body, self.half, self.len)) == Some(self.durable@)
            &&& self.pend@ == enc_log(self.pending@)
            &&& all_encodable(self.pending@)
        }
    }

    /// Between calls, every crash recovers exactly the durable history.
    pub proof fn crash_recovers_durable(&self, c: Crashed)
        requires
            self.inv(),
            !self.failed(),
            self.device().may_crash_to(c),
        ensures
            recovered(c) == Some(self.durable()),
    {
        let d = self.disk.model();
        d.held_bytes_survive_crash(c, start_of(self.half, d.body.len()), log_in(d.body, self.half, self.len));
    }

    pub proof fn view_is_replay(&self)
        requires
            self.inv(),
            !self.failed(),
        ensures
            replay(self.durable() + self.pending()) == Some(self@),
    {
    }

    /// Starts an empty filesystem. Whatever the device held is given up, so
    /// the caller must allow every crash state.
    pub fn format_within(mut disk: D, Ghost(allowed): Ghost<spec_fn(Crashed) -> bool>) -> (store: Result<
        Store<D>,
        StoreError,
    >)
        requires
            forall|c: Crashed| #[trigger] allowed(c),
        ensures
            store matches Ok(store) ==> {
                &&& store.inv()
                &&& !store.failed()
                &&& store.durable() == Seq::<SpecOp>::empty()
                &&& store.pending() == Seq::<SpecOp>::empty()
                &&& store@ == init()
            },
    {
        let head = put_head(0, 0);
        proof {
            dec_head_inverts_enc(0, 0);
        }
        if disk.write_head(head.as_slice(), Ghost(allowed)).is_err() {
            return Err(StoreError::Io);
        }
        if disk.sync().is_err() {
            return Err(StoreError::Io);
        }
        let store = Store {
            room: disk.capacity() / 2,
            disk,
            fs: Fs::new(),
            half: 0,
            len: 0,
            pend: Vec::new(),
            failed: false,
            durable: Ghost(Seq::empty()),
            pending: Ghost(Seq::empty()),
        };
        proof {
            assert(store.durable@ + store.pending@ =~= Seq::<SpecOp>::empty());
            assert(log_in(store.disk.model().body, 0, 0) =~= Seq::<u8>::empty());
        }
        Ok(store)
    }

    /// Rebuilds the tree by replaying the committed log. Writes nothing.
    pub fn recover(disk: D) -> (store: Result<Store<D>, StoreError>)
        requires
            disk.model().quiet(),
        ensures
            store matches Ok(store) ==> {
                &&& store.inv()
                &&& !store.failed()
                &&& store.device() == disk.model()
                &&& recovered(Crashed { head: disk.model().head, body: disk.model().body }) == Some(
                    store.durable(),
                )
                &&& store.pending() == Seq::<SpecOp>::empty()
            },
    {
        let Ok(head) = disk.read_head() else {
            return Err(StoreError::Io);
        };
        let Some((half, len)) = get_head(head.as_slice()) else {
            return Err(StoreError::Corrupt);
        };
        let room = disk.capacity() / 2;
        if half > 1 || len > room {
            return Err(StoreError::Corrupt);
        }
        let at = if half == 0 {
            0
        } else {
            room
        };
        let Ok(log) = disk.read(at, len as usize) else {
            return Err(StoreError::Io);
        };
        let mut fs = Fs::new();
        let mut pos: usize = 0;
        let ghost mut ops = Seq::<SpecOp>::empty();
        proof {
            assert(log@.skip(0) =~= log@);
            if let Some(rest) = dec_log(log@) {
                assert(ops + rest =~= rest);
            }
        }
        while pos < log.len()
            invariant
                pos <= log.len(),
                fs.inv(),
                replay(ops) == Some(fs@),
                dec_log(log@) == match dec_log(log@.skip(pos as int)) {
                    Some(rest) => Some(ops + rest),
                    None => None,
                },
            decreases log.len() - pos,
        {
            let Some((op, next)) = get_op(log.as_slice(), pos) else {
                return Err(StoreError::Corrupt);
            };
            if fs.apply(&op).is_err() {
                return Err(StoreError::Corrupt);
            }
            proof {
                let rest = log@.skip(pos as int);
                assert(rest.skip(next - pos) =~= log@.skip(next as int));
                if let Some(tail) = dec_log(log@.skip(next as int)) {
                    assert(ops + (seq![op@] + tail) =~= ops.push(op@) + tail);
                }
                assert(ops.push(op@).drop_last() =~= ops);
                ops = ops.push(op@);
            }
            pos = next;
        }
        proof {
            assert(ops + Seq::<SpecOp>::empty() =~= ops);
        }
        let store = Store {
            disk,
            fs,
            room,
            half,
            len,
            pend: Vec::new(),
            failed: false,
            durable: Ghost(ops),
            pending: Ghost(Seq::empty()),
        };
        proof {
            assert(store.durable@ + store.pending@ =~= ops);
        }
        Ok(store)
    }

    /// Applies `op` in memory and queues it for the next commit. The device
    /// is not touched.
    pub fn mutate(&mut self, op: &Op<Vec<u8>>) -> (done: Result<(), StoreError>)
        requires
            old(self).inv(),
        ensures
            final(self).inv(),
            final(self).failed() == old(self).failed(),
            final(self).device() == old(self).device(),
            final(self).durable() == old(self).durable(),
            match done {
                Ok(()) => {
                    &&& !final(self).failed()
                    &&& apply(old(self)@, op@) == Ok::<Tree, Error>(final(self)@)
                    &&& final(self).pending() == old(self).pending().push(op@)
                },
                Err(e) => {
                    &&& final(self)@ == old(self)@
                    &&& final(self).pending() == old(self).pending()
                    &&& e matches StoreError::Fs(e) ==> apply(old(self)@, op@) == Err::<Tree, Error>(e)
                },
            },
    {
        if self.failed {
            return Err(StoreError::Io);
        }
        let free = self.room - self.len - self.pend.len() as u64;
        match op_len(op) {
            Some(len) if len as u64 <= free => {},
            _ => return Err(StoreError::NoSpace),
        }
        if let Err(e) = self.fs.apply(op) {
            return Err(StoreError::Fs(e));
        }
        put_op(&mut self.pend, op);
        proof {
            let (durable, pending) = (self.durable@, self.pending@);
            assert(pending.push(op@).drop_last() =~= pending);
            assert((durable + pending.push(op@)).drop_last() =~= durable + pending);
            self.pending@ = pending.push(op@);
        }
        Ok(())
    }

    /// Makes every pending operation durable, all or none. `allowed` is the
    /// caller's crash contract: recovery must see the old history or the new
    /// one.
    pub fn commit_within(&mut self, Ghost(allowed): Ghost<spec_fn(Crashed) -> bool>) -> (done: Result<
        (),
        StoreError,
    >)
        requires
            old(self).inv(),
            forall|c: Crashed|
                (recovered(c) == Some(old(self).durable()) || recovered(c) == Some(
                    old(self).durable() + old(self).pending(),
                )) ==> #[trigger] allowed(c),
        ensures
            final(self).inv(),
            final(self)@ == old(self)@,
            match done {
                Ok(()) => {
                    &&& !final(self).failed()
                    &&& final(self).durable() == old(self).durable() + old(self).pending()
                    &&& final(self).pending() == Seq::<SpecOp>::empty()
                },
                Err(_) => final(self).failed(),
            },
    {
        if self.failed {
            return Err(StoreError::Io);
        }
        let ghost before = self.durable@;
        let ghost after = self.durable@ + self.pending@;
        proof {
            dec_log_inverts_enc(self.pending@);
        }
        if self.pend.len() == 0 {
            proof {
                if self.pending@.len() > 0 {
                    dec_inverts_enc_op(self.pending@.last(), Seq::empty());
                }
                assert(self.pending@ =~= Seq::<SpecOp>::empty());
                assert(after =~= before);
            }
            return Ok(());
        }
        let at = self.start(self.half);
        let len = self.len + self.pend.len() as u64;
        let ghost idle = self.disk.model();
        let ghost old_log = log_in(idle.body, self.half, self.len);
        let ghost new_log = old_log + self.pend@;
        let ghost written = idle.write(at + self.len, self.pend@);
        proof {
            idle.held_bytes_survive_write(at as int, old_log, at + self.len, self.pend@);
            assert forall|c: Crashed| written.may_crash_to(c) implies #[trigger] allowed(c) by {
                written.held_bytes_survive_crash(c, at as int, old_log);
                assert(recovered(c) == Some(before));
            }
        }
        if self.disk.write(at + self.len, self.pend.as_slice(), Ghost(allowed)).is_err() {
            self.failed = true;
            return Err(StoreError::Io);
        }
        if self.disk.sync().is_err() {
            self.failed = true;
            return Err(StoreError::Io);
        }
        let head = put_head(self.half, len);
        let ghost synced = self.disk.model();
        proof {
            dec_head_inverts_enc(self.half, len);
            assert(synced.body.subrange(at as int, at + len) =~= new_log);
            written.synced_bytes_are_held(at as int, self.len as int);
            written.synced_bytes_are_held(at as int, len as int);
            dec_log_concat(old_log, self.pend@);
            let moved = synced.write_head(head@);
            assert(moved.holds(at as int, old_log) && moved.holds(at as int, new_log));
            assert forall|c: Crashed| moved.may_crash_to(c) implies #[trigger] allowed(c) by {
                moved.held_bytes_survive_crash(c, at as int, old_log);
                moved.held_bytes_survive_crash(c, at as int, new_log);
                assert(recovered(c) == Some(before) || recovered(c) == Some(after));
            }
            moved.synced_bytes_are_held(at as int, len as int);
        }
        if self.disk.write_head(head.as_slice(), Ghost(allowed)).is_err() {
            self.failed = true;
            return Err(StoreError::Io);
        }
        if self.disk.sync().is_err() {
            self.failed = true;
            return Err(StoreError::Io);
        }
        self.len = len;
        self.pend.clear();
        proof {
            self.durable@ = after;
            self.pending@ = Seq::empty();
            assert(after + Seq::<SpecOp>::empty() =~= after);
            assert(log_in(self.disk.model().body, self.half, len) == new_log);
        }
        Ok(())
    }

    /// Replaces the log with a shorter one that rebuilds the same tree, and
    /// commits pending work with it. `allowed` is the caller's crash
    /// contract: recovery must see the old durable history, or some history
    /// whose replay is the current tree.
    ///
    /// On `NoSpace` or `BadPlan` nothing has changed.
    pub fn checkpoint_within(&mut self, Ghost(allowed): Ghost<spec_fn(Crashed) -> bool>) -> (done: Result<
        (),
        StoreError,
    >)
        requires
            old(self).inv(),
            forall|c: Crashed|
                (recovered(c) == Some(old(self).durable()) || (recovered(c) matches Some(history)
                    && replay(history) == Some(old(self)@))) ==> #[trigger] allowed(c),
        ensures
            final(self).inv(),
            final(self)@ == old(self)@,
            match done {
                Ok(()) => {
                    &&& !final(self).failed()
                    &&& replay(final(self).durable()) == Some(final(self)@)
                    &&& final(self).pending() == Seq::<SpecOp>::empty()
                },
                Err(StoreError::NoSpace) | Err(StoreError::BadPlan) => {
                    &&& final(self).failed() == old(self).failed()
                    &&& final(self).durable() == old(self).durable()
                    &&& final(self).pending() == old(self).pending()
                    &&& final(self).device() == old(self).device()
                },
                Err(_) => final(self).failed(),
            },
    {
        if self.failed {
            return Err(StoreError::Io);
        }
        let steps = plan(&self.fs);
        let mut rebuilt = Fs::new();
        let mut made: Vec<Ino> = Vec::new();
        let mut log: Vec<u8> = Vec::new();
        let ghost mut ops = Seq::<SpecOp>::empty();
        let mut n = 0;
        while n < steps.len()
            invariant
                *self == *old(self),
                self.inv(),
                !self.failed,
                n <= steps.len(),
                rebuilt.inv(),
                replay(ops) == Some(rebuilt@),
                all_encodable(ops),
                log@ == enc_log(ops),
                log@.len() <= self.room,
                forall|i: Ino| #[trigger] rebuilt@.contains_key(i) ==> i == ROOT || made@.contains(i),
            decreases steps.len() - n,
        {
            let Some(op) = expand(&self.fs, &steps[n]) else {
                return Err(StoreError::BadPlan);
            };
            match op_len(&op) {
                Some(len) if len as u64 <= self.room - log.len() as u64 => {},
                _ => return Err(StoreError::NoSpace),
            }
            let ghost before = rebuilt@;
            let ghost known = made@;
            if rebuilt.apply(&op).is_err() {
                return Err(StoreError::BadPlan);
            }
            if let Op::Create { ino, .. } = &op {
                made.push(*ino);
            }
            put_op(&mut log, &op);
            proof {
                crate::model::replay_wf(ops);
                apply_adds_only_created(before, op@);
                assert forall|i: Ino| #[trigger] rebuilt@.contains_key(i) implies i == ROOT
                    || made@.contains(i) by {
                    assert(before.dom().union(created(op@)).contains(i));
                    if before.contains_key(i) && i != ROOT {
                        let k = choose|k: int| 0 <= k < known.len() && known[k] == i;
                        assert(made@[k] == i);
                    } else if i != ROOT {
                        assert(made@.last() == i);
                    }
                }
                assert(ops.push(op@).drop_last() =~= ops);
                ops = ops.push(op@);
            }
            n += 1;
        }
        if !self.fs.equals(&rebuilt, &made) {
            return Err(StoreError::BadPlan);
        }
        let other = 1 - self.half;
        let at = self.start(other);
        let ghost durable = self.durable@;
        let ghost idle = self.disk.model();
        let ghost live_log = log_in(idle.body, self.half, self.len);
        let ghost live_at = start_of(self.half, idle.body.len());
        let ghost written = idle.write(at as int, log@);
        proof {
            dec_log_inverts_enc(ops);
            idle.held_bytes_survive_write(live_at, live_log, at as int, log@);
            assert forall|c: Crashed| written.may_crash_to(c) implies #[trigger] allowed(c) by {
                written.held_bytes_survive_crash(c, live_at, live_log);
                assert(recovered(c) == Some(durable));
            }
        }
        if self.disk.write(at, log.as_slice(), Ghost(allowed)).is_err() {
            self.failed = true;
            return Err(StoreError::Io);
        }
        if self.disk.sync().is_err() {
            self.failed = true;
            return Err(StoreError::Io);
        }
        let len = log.len() as u64;
        let head = put_head(other, len);
        let ghost synced = self.disk.model();
        proof {
            dec_head_inverts_enc(other, len);
            assert(synced.body.subrange(at as int, at + len) =~= log@);
            written.synced_bytes_are_held(live_at, self.len as int);
            written.synced_bytes_are_held(at as int, len as int);
            let moved = synced.write_head(head@);
            assert(moved.holds(live_at, live_log) && moved.holds(at as int, log@));
            assert forall|c: Crashed| moved.may_crash_to(c) implies #[trigger] allowed(c) by {
                moved.held_bytes_survive_crash(c, live_at, live_log);
                moved.held_bytes_survive_crash(c, at as int, log@);
                assert(recovered(c) == Some(durable) || recovered(c) == Some(ops));
            }
            moved.synced_bytes_are_held(at as int, len as int);
        }
        if self.disk.write_head(head.as_slice(), Ghost(allowed)).is_err() {
            self.failed = true;
            return Err(StoreError::Io);
        }
        if self.disk.sync().is_err() {
            self.failed = true;
            return Err(StoreError::Io);
        }
        self.half = other;
        self.len = len;
        self.pend.clear();
        proof {
            self.durable@ = ops;
            self.pending@ = Seq::empty();
            assert(ops + Seq::<SpecOp>::empty() =~= ops);
            assert(log_in(self.disk.model().body, other, len) == log@);
        }
        Ok(())
    }

    pub fn format(disk: D) -> (store: Result<Store<D>, StoreError>)
        ensures
            store matches Ok(store) ==> {
                &&& store.inv()
                &&& !store.failed()
                &&& store.durable() == Seq::<SpecOp>::empty()
                &&& store.pending() == Seq::<SpecOp>::empty()
                &&& store@ == init()
            },
    {
        Self::format_within(disk, Ghost(|c: Crashed| true))
    }

    /// `commit_within` under the tightest contract.
    pub fn commit(&mut self) -> (done: Result<(), StoreError>)
        requires
            old(self).inv(),
        ensures
            final(self).inv(),
            final(self)@ == old(self)@,
            match done {
                Ok(()) => {
                    &&& !final(self).failed()
                    &&& final(self).durable() == old(self).durable() + old(self).pending()
                    &&& final(self).pending() == Seq::<SpecOp>::empty()
                },
                Err(_) => final(self).failed(),
            },
    {
        let ghost before = self.durable@;
        let ghost after = self.durable@ + self.pending@;
        self.commit_within(
            Ghost(|c: Crashed| recovered(c) == Some(before) || recovered(c) == Some(after)),
        )
    }

    /// `checkpoint_within` under the tightest contract.
    pub fn checkpoint(&mut self) -> (done: Result<(), StoreError>)
        requires
            old(self).inv(),
        ensures
            final(self).inv(),
            final(self)@ == old(self)@,
            done is Ok ==> !final(self).failed() && replay(final(self).durable()) == Some(final(self)@)
                && final(self).pending() == Seq::<SpecOp>::empty(),
    {
        let ghost before = self.durable@;
        let ghost tree = self.fs@;
        self.checkpoint_within(
            Ghost(
                |c: Crashed|
                    recovered(c) == Some(before) || (recovered(c) matches Some(history) && replay(history)
                        == Some(tree)),
            ),
        )
    }

    fn start(&self, half: u64) -> (at: u64)
        requires
            self.inv(),
            !self.failed,
            half <= 1,
        ensures
            at == start_of(half, self.disk.model().body.len()),
            at + self.room <= self.disk.model().body.len(),
    {
        if half == 0 {
            0
        } else {
            self.room
        }
    }

    pub fn has_failed(&self) -> (failed: bool)
        ensures
            failed == self.failed(),
    {
        self.failed
    }

    /// Size of the live log's half of the device.
    pub fn capacity(&self) -> u64 {
        self.room
    }

    /// Bytes of log on the device.
    pub fn committed(&self) -> u64 {
        self.len
    }

    /// Bytes of log waiting for the next commit.
    pub fn queued(&self) -> usize {
        self.pend.len()
    }

    pub fn fs(&self) -> &Fs {
        &self.fs
    }
}

} // verus!
