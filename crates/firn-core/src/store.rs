//! Durability: the tree, a log of the operations that built it, and the
//! protocol that moves pending operations to the device.

use crate::disk::{Crashed, Disk};
#[cfg(verus_keep_ghost)]
use crate::model::{apply, init, replay};
use crate::model::{Error, Op, SpecOp, Tree};
use crate::tree::Fs;
use crate::wire::{get_head, get_op, op_len, put_head, put_op};
#[cfg(verus_keep_ghost)]
use crate::wire::{all_encodable, dec_head, dec_log, enc_log};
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
}

/// The history recovery reads from a crashed device.
pub open spec fn recovered(c: Crashed) -> Option<Seq<SpecOp>> {
    match dec_head(c.head) {
        Some(len) if len <= c.body.len() => dec_log(c.body.subrange(0, len as int)),
        _ => None,
    }
}

pub struct Store<D: Disk> {
    disk: D,
    fs: Fs,
    /// Device body size.
    cap: u64,
    /// Committed log length.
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

    pub closed spec fn device(&self) -> crate::disk::DiskView {
        self.disk.model()
    }

    pub closed spec fn inv(&self) -> bool {
        self.failed || {
            &&& self.fs.inv()
            &&& replay(self.durable@ + self.pending@) == Some(self.fs@)
            &&& self.disk.model().quiet()
            &&& dec_head(self.disk.model().head) == Some(self.len)
            &&& self.cap == self.disk.model().body.len()
            &&& self.len + self.pend@.len() <= self.cap
            &&& dec_log(self.disk.model().body.subrange(0, self.len as int)) == Some(self.durable@)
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
        assert(c.body =~= d.body);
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
        let head = put_head(0);
        proof {
            crate::wire::dec_head_inverts_enc(0);
        }
        if disk.write_head(head.as_slice(), Ghost(allowed)).is_err() {
            return Err(StoreError::Io);
        }
        if disk.sync().is_err() {
            return Err(StoreError::Io);
        }
        let store = Store {
            cap: disk.capacity(),
            disk,
            fs: Fs::new(),
            len: 0,
            pend: Vec::new(),
            failed: false,
            durable: Ghost(Seq::empty()),
            pending: Ghost(Seq::empty()),
        };
        proof {
            assert(store.durable@ + store.pending@ =~= Seq::<SpecOp>::empty());
            assert(store.disk.model().body.subrange(0, 0) =~= Seq::<u8>::empty());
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
        let Some(len) = get_head(head.as_slice()) else {
            return Err(StoreError::Corrupt);
        };
        let cap = disk.capacity();
        if len > cap {
            return Err(StoreError::Corrupt);
        }
        let Ok(log) = disk.read(0, len as usize) else {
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
            cap,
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
        let room = self.cap - self.len - self.pend.len() as u64;
        match op_len(op) {
            Some(len) if len as u64 <= room => {},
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
                    let last = self.pending@.last();
                    dec_inverts_enc_op(last, Seq::empty());
                }
                assert(self.pending@ =~= Seq::<SpecOp>::empty());
                assert(after =~= before);
            }
            return Ok(());
        }
        let len = self.len + self.pend.len() as u64;
        let head = put_head(len);
        let ghost idle = self.disk.model();
        proof {
            let written = idle.write(self.len as int, self.pend@);
            assert forall|c: Crashed| written.may_crash_to(c) implies #[trigger] allowed(c) by {
                assert(c.body.subrange(0, self.len as int) =~= idle.body.subrange(0, self.len as int));
                assert(recovered(c) == Some(before));
            }
        }
        if self.disk.write(self.len, self.pend.as_slice(), Ghost(allowed)).is_err() {
            self.failed = true;
            return Err(StoreError::Io);
        }
        if self.disk.sync().is_err() {
            self.failed = true;
            return Err(StoreError::Io);
        }
        let ghost synced = self.disk.model();
        proof {
            crate::wire::dec_head_inverts_enc(len);
            let (old_log, new_log) = (
                synced.body.subrange(0, self.len as int),
                synced.body.subrange(0, len as int),
            );
            assert(old_log =~= idle.body.subrange(0, self.len as int));
            assert(new_log =~= old_log + self.pend@);
            dec_log_concat(old_log, self.pend@);
            assert forall|c: Crashed| synced.write_head(head@).may_crash_to(c) implies #[trigger] allowed(
                c,
            ) by {
                assert(c.body =~= synced.body);
                assert(recovered(c) == Some(before) || recovered(c) == Some(after));
            }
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
            assert(self.disk.model().body == synced.body);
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

    pub fn has_failed(&self) -> (failed: bool)
        ensures
            failed == self.failed(),
    {
        self.failed
    }

    pub fn capacity(&self) -> u64 {
        self.cap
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
