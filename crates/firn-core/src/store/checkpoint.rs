//! Replacing the log with a shorter one that rebuilds the same tree.

#[cfg(verus_keep_ghost)]
use super::crash::*;
use super::error::StoreError;
use super::image::Image;
#[cfg(verus_keep_ghost)]
use super::recovered::*;
use super::store::*;
#[cfg(verus_keep_ghost)]
use crate::disk::DiskView;
use crate::disk::{Crashed, Disk};
use crate::hash::Hasher;
#[cfg(verus_keep_ghost)]
use crate::model::{apply_adds_only_created, created, replay, replay_wf};
use crate::model::{Ino, Op};
#[cfg(verus_keep_ghost)]
use crate::model::{SpecOp, ROOT};
use crate::stored::SpecStoredOp;
#[cfg(verus_keep_ghost)]
use crate::stored::{extent, resolve, resolve_all};
use crate::tree::plan;
#[cfg(verus_keep_ghost)]
use crate::wire::dec_log_inverts_enc;
#[cfg(verus_keep_ghost)]
use crate::wire::{all_encodable, dec_head_inverts_enc, enc_log};
use crate::wire::{op_len, put_head, put_op, Head};
use vstd::prelude::*;

verus! {

impl<D: Disk> Store<D> {
    /// Replays a planned history into a fresh image and checks that it
    /// rebuilds the current tree. Returns the image, its encoded log, and
    /// the history. Touches nothing.
    pub(super) fn rebuild(&self) -> (out: Result<(Image, Vec<u8>, Ghost<Seq<SpecStoredOp>>), StoreError>)
        requires
            self.inv(),
            !self.failed,
            !self.flying,
        ensures
            match out {
                Ok((image, log, ops)) => {
                    let body = self.disk.model().body;
                    &&& image.inv(ops@, body)
                    &&& image.layout() == self.layout
                    &&& image.tree(body) == self@
                    &&& log@ == enc_log(ops@)
                    &&& all_encodable(ops@)
                    &&& log@.len() <= self.layout.room
                },
                Err(e) => e == StoreError::NoSpace || e == StoreError::BadPlan,
            },
    {
        let ghost body = self.disk.model().body;
        let ghost mine = self.kept() + self.queue();
        proof {
            assert(self.all() =~= mine);
            self.image.tree_is_replay(mine, body);
        }
        let steps = plan(self.image.fs());
        let mut image = Image::new(self.layout, Ghost(body));
        let mut made: Vec<Ino> = Vec::new();
        let mut log: Vec<u8> = Vec::new();
        let ghost mut ops = Seq::<SpecStoredOp>::empty();
        let mut n = 0;
        while n < steps.len()
            invariant
                n <= steps.len(),
                image.inv(ops, body),
                image.layout() == self.layout,
                all_encodable(ops),
                log@ == enc_log(ops),
                log@.len() <= self.layout.room,
                forall|i: Ino| #[trigger] image.tree(body).contains_key(i) ==> i == ROOT || made@.contains(i),
            decreases steps.len() - n,
        {
            let op = &steps[n];
            match op_len(op) {
                Some(len) if len as u64 <= self.layout.room - log.len() as u64 => {},
                _ => return Err(StoreError::NoSpace),
            }
            let ghost before = image.tree(body);
            let ghost known = made@;
            proof {
                image.tree_is_replay(ops, body);
                replay_wf(resolve_all(ops, body));
            }
            if image.absorb(op, Ghost(ops), Ghost(body)).is_err() {
                return Err(StoreError::BadPlan);
            }
            if let Op::Create { ino, .. } = op {
                made.push(*ino);
            }
            put_op(&mut log, op);
            proof {
                apply_adds_only_created(before, resolve(op@, body));
                assert forall|i: Ino| #[trigger] image.tree(body).contains_key(i) implies i == ROOT
                    || made@.contains(i) by {
                    assert(before.dom().union(created(resolve(op@, body))).contains(i));
                    if before.contains_key(i) && i != ROOT {
                        let k = choose|k: int| 0 <= k < known.len() && known[k] == i;
                        assert(made@[k] == i);
                    } else if i != ROOT {
                        assert(made@.last() == i);
                    }
                }
                if op@ is Write {
                    crate::wire::write_has_fixed_len(op@);
                }
                assert(ops.push(op@).drop_last() =~= ops);
                ops = ops.push(op@);
            }
            n += 1;
        }
        if !self.image.same_tree(&image, &made, Ghost(mine), Ghost(ops), Ghost(body)) {
            return Err(StoreError::BadPlan);
        }
        Ok((image, log, Ghost(ops)))
    }

    /// Replaces the log with a shorter one that rebuilds the same tree, and
    /// commits pending work with it. Blocks no longer referred to become
    /// free. `allowed` is the caller's crash contract: recovery must see
    /// the old durable history, or some history whose replay is the
    /// current tree.
    ///
    /// On `NoSpace` or `BadPlan` nothing has changed.
    pub fn checkpoint_within(&mut self, Ghost(allowed): Ghost<spec_fn(Crashed) -> bool>) -> (done: Result<
        (),
        StoreError,
    >)
        requires
            old(self).inv(),
            forall|c: Crashed|
                (recovered(c) == Some(old(self).durable()) || recovered(c) == Some(
                    old(self).durable() + old(self).flushing(),
                ) || (recovered(c) matches Some(history) && replay(history) == Some(old(self)@)))
                    ==> #[trigger] allowed(c),
        ensures
            final(self).inv(),
            match done {
                Ok(()) => {
                    &&& !final(self).failed()
                    &&& final(self).idle()
                    &&& final(self)@ == old(self)@
                    &&& replay(final(self).durable()) == Some(final(self)@)
                    &&& final(self).flushing() == Seq::<SpecOp>::empty()
                    &&& final(self).pending() == Seq::<SpecOp>::empty()
                },
                Err(StoreError::NoSpace) | Err(StoreError::BadPlan) => {
                    &&& !final(self).failed()
                    &&& final(self)@ == old(self)@
                    &&& final(self).durable() == old(self).durable() + old(self).flushing()
                    &&& final(self).pending() == old(self).pending()
                },
                Err(_) => final(self).failed(),
            },
    {
        if self.drain().is_err() {
            return Err(StoreError::Io);
        }
        self.switch(Ghost(allowed))
    }

    /// The checkpoint proper, with nothing in flight. The new log goes to
    /// the other half and is flushed before a head names it, so the head
    /// commits no batch.
    pub(super) fn switch(&mut self, Ghost(allowed): Ghost<spec_fn(Crashed) -> bool>) -> (done: Result<(), StoreError>)
        requires
            old(self).inv(),
            !old(self).failed,
            !old(self).flying,
            !old(self).waiting,
            forall|c: Crashed|
                (recovered(c) == Some(old(self).durable()) || (recovered(c) matches Some(history)
                    && replay(history) == Some(old(self)@))) ==> #[trigger] allowed(c),
        ensures
            final(self).inv(),
            match done {
                Ok(()) => {
                    &&& !final(self).failed()
                    &&& final(self).idle()
                    &&& final(self)@ == old(self)@
                    &&& replay(final(self).durable()) == Some(final(self)@)
                    &&& final(self).flushing() == Seq::<SpecOp>::empty()
                    &&& final(self).pending() == Seq::<SpecOp>::empty()
                },
                Err(StoreError::NoSpace) | Err(StoreError::BadPlan) => {
                    &&& !final(self).failed()
                    &&& final(self)@ == old(self)@
                    &&& final(self).durable() == old(self).durable()
                    &&& final(self).flushing() == old(self).flushing()
                    &&& final(self).pending() == old(self).pending()
                },
                Err(_) => final(self).failed(),
            },
    {
        let (image, log, Ghost(ops)) = self.rebuild()?;
        if self.head.seq >= u64::MAX - 1 {
            self.failed = true;
            return Err(StoreError::Io);
        }
        if self.park(&log, Ghost(image), Ghost(ops), Ghost(allowed)).is_err() {
            return Err(StoreError::Io);
        }
        let mut hasher = Hasher::new();
        hasher.feed(log.as_slice());
        if self.turn(image, log.len() as u64, hasher, Ghost(ops), Ghost(allowed)).is_err() {
            return Err(StoreError::Io);
        }
        Ok(())
    }

    /// Writes a rebuilt log to the half not in use and flushes it.
    pub(super) fn park(
        &mut self,
        log: &Vec<u8>,
        Ghost(image): Ghost<Image>,
        Ghost(ops): Ghost<Seq<SpecStoredOp>>,
        Ghost(allowed): Ghost<spec_fn(Crashed) -> bool>,
    ) -> (done: Result<(), StoreError>)
        requires
            old(self).inv(),
            !old(self).failed,
            !old(self).flying,
            !old(self).waiting,
            image.inv(ops, old(self).disk.model().body),
            image.layout() == old(self).layout,
            log@.len() <= old(self).layout.room,
            forall|c: Crashed| recovered(c) == Some(old(self).durable()) ==> #[trigger] allowed(c),
        ensures
            final(self).inv(),
            match done {
                Ok(()) => {
                    let (was, now) = (old(self).disk.model().body, final(self).disk.model().body);
                    &&& !final(self).failed
                    &&& !final(self).flying
                    &&& final(self).disk.model().quiet()
                    &&& final(self).head == old(self).head
                    &&& final(self).layout == old(self).layout
                    &&& final(self)@ == old(self)@
                    &&& final(self).durable() == old(self).durable()
                    &&& image.inv(ops, now)
                    &&& image.tree(now) == image.tree(was)
                    &&& log_in(now, (1 - old(self).head.half) as u64, log@.len() as u64) == log@
                },
                Err(_) => final(self).failed,
            },
    {
        let other = 1 - self.head.half;
        let at = self.log_at(other);
        let ghost idle = self.disk.model();
        if !log.is_empty() {
            let ghost written = idle.write(at as int, log@);
            proof {
                self.log_write_keeps_inv(at as int, log@);
                assert(self.flushing() =~= Seq::<SpecOp>::empty());
                assert(self.durable() + self.flushing() =~= self.durable());
                self.crash_allowed(written, allowed);
            }
            if self.disk.write(at, log.as_slice(), Ghost(allowed)).is_err() {
                self.failed = true;
                return Err(StoreError::Io);
            }
        }
        let ghost written = self.disk.model();
        if self.disk.sync().is_err() {
            self.failed = true;
            return Err(StoreError::Io);
        }
        proof {
            let body = written.body;
            let synced = written.sync();
            image.tree_is_replay(ops, idle.body);
            assert forall|i: int| image.marked(i) implies idle.body[i] == body[i] by {
                assert(image.layout().in_data(i));
            }
            image.ignores_unmarked(ops, idle.body, body);
            assert(log_in(body, other, log@.len() as u64) =~= log@);
            written.synced_bytes_are_held(self.layout.log_at(self.head.half), self.head.len as int);
            Self::sync_holds_all(written, self.image, self.all());
            self.sync_keeps(written);
        }
        Ok(())
    }

    /// Points a new head at a log that `park` wrote, and takes `image`,
    /// the replay of that log, as the tree.
    pub(super) fn turn(
        &mut self,
        image: Image,
        len: u64,
        log: Hasher,
        Ghost(ops): Ghost<Seq<SpecStoredOp>>,
        Ghost(allowed): Ghost<spec_fn(Crashed) -> bool>,
    ) -> (done: Result<(), StoreError>)
        requires
            old(self).inv(),
            !old(self).failed,
            !old(self).flying,
            old(self).disk.model().quiet(),
            old(self).head.seq < u64::MAX - 1,
            image.inv(ops, old(self).disk.model().body),
            image.layout() == old(self).layout,
            image.tree(old(self).disk.model().body) == old(self)@,
            len <= old(self).layout.room,
            log.fed() == log_in(old(self).disk.model().body, (1 - old(self).head.half) as u64, len),
            log.fed() == enc_log(ops),
            all_encodable(ops),
            forall|c: Crashed|
                (recovered(c) == Some(old(self).durable()) || (recovered(c) matches Some(history)
                    && replay(history) == Some(old(self)@))) ==> #[trigger] allowed(c),
        ensures
            final(self).inv(),
            match done {
                Ok(()) => {
                    &&& !final(self).failed()
                    &&& final(self).idle()
                    &&& final(self)@ == old(self)@
                    &&& replay(final(self).durable()) == Some(final(self)@)
                    &&& final(self).flushing() == Seq::<SpecOp>::empty()
                    &&& final(self).pending() == Seq::<SpecOp>::empty()
                },
                Err(_) => final(self).failed(),
            },
    {
        let other = 1 - self.head.half;
        let next = Head {
            seq: self.head.seq + 1,
            half: other,
            len,
            safe: len,
            log: log.digest(),
            data: Hasher::new().digest(),
            ..self.head
        };
        let bytes = put_head(&next);
        let ghost quiet = self.disk.model();
        let ghost body = quiet.body;
        let ghost none = Seq::<SpecStoredOp>::empty();
        let ghost moved = quiet.write_head(1 - self.slot, bytes@);
        let ghost at = self.layout.log_at(other);
        proof {
            dec_head_inverts_enc(next);
            dec_log_inverts_enc(ops);
            dec_log_inverts_enc(none);
            self.image.tree_is_replay(self.all(), body);
            image.tree_is_replay(ops, body);
            assert(tail_in(body, other, len, len) =~= enc_log(none));
            assert(batch_data(none, body) =~= Seq::<u8>::empty());
            assert(ops + none =~= ops);
            quiet.quiet_bytes_are_held(at, len as int);
            assert forall|i: int| 0 <= i < ops.len() && extent(#[trigger] ops[i]).len > 0 implies quiet.holds(
                extent(ops[i]).addr as int,
                extent(ops[i]).of(body),
            ) by {
                quiet.quiet_bytes_are_held(extent(ops[i]).addr as int, extent(ops[i]).len as int);
            }
            assert(settled(moved, self.slot, self.head, self.base@, self.last@));
            assert(proposed(moved, self.slot, self.head, next, ops, none));
            assert forall|c: Crashed| moved.may_crash_to(c) implies #[trigger] allowed(c) by {
                crash_keeps_or_takes(moved, c, self.slot, self.head, self.base@, self.last@, Some((next, ops, none)));
            }
        }
        if self.disk.write_head(1 - self.slot, bytes.as_slice(), Ghost(allowed)).is_err() {
            self.failed = true;
            return Err(StoreError::Io);
        }
        if self.disk.sync().is_err() {
            self.failed = true;
            return Err(StoreError::Io);
        }
        self.image = image;
        self.head = next;
        self.slot = 1 - self.slot;
        self.log = log;
        self.held.clear();
        self.pend.clear();
        self.hashing = true;
        self.spare = self.budget;
        self.data = Hasher::new();
        proof {
            self.base@ = ops;
            self.last@ = none;
            self.held_ops@ = none;
            self.wait_ops@ = none;
            self.pend_ops@ = none;
            assert(self.queue() =~= none);
            assert(enc_log(none) =~= Seq::<u8>::empty());
            assert(self.kept() =~= ops);
            assert(self.all() =~= ops);
            assert(self.flushing() =~= Seq::<SpecOp>::empty());
            assert(self.pending() =~= Seq::<SpecOp>::empty());
            assert(tail_in(body, other, len, len) =~= Seq::<u8>::empty());
            assert(settled(self.disk.model(), self.slot, self.head, ops, none));
        }
        Ok(())
    }

    /// With nothing in flight, a sync leaves the invariant standing.
    pub(super) proof fn sync_keeps(&self, d: DiskView)
        requires
            self.inv_on(d),
            !self.flying,
            !self.waiting,
        ensures
            self.inv_on(d.sync()),
    {
        let synced = d.sync();
        self.sync_holds(d);
        assert(synced.stable_head =~= d.stable_head);
        assert(held(synced, self.mid@));
        self.same_bytes_keep(d, synced);
    }
}

} // verus!
