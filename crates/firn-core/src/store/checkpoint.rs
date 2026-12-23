//! log replaced by a shorter one, same volumes

#[cfg(verus_keep_ghost)]
use super::crash::*;
use super::error::StoreError;
use super::image::Image;
use super::layout::Layout;
#[cfg(verus_keep_ghost)]
use super::recovered::*;
use super::store::*;
#[cfg(verus_keep_ghost)]
use crate::disk::DiskView;
use crate::disk::{Crashed, Disk};
use crate::hash::Hasher;
#[cfg(verus_keep_ghost)]
use crate::model::replay;
#[cfg(verus_keep_ghost)]
use crate::model::{SpecOp, BLOCK};
use crate::stored::SpecStoredOp;
#[cfg(verus_keep_ghost)]
use crate::stored::{resolve, resolve_all, runs};
use crate::tree::{section, sections, Volumes};
#[cfg(verus_keep_ghost)]
use crate::wire::dec_log_inverts_enc;
#[cfg(verus_keep_ghost)]
use crate::wire::{all_encodable, dec_head_inverts_enc, enc_log};
use crate::wire::{op_len, put_head, put_op, Head};
use vstd::prelude::*;

verus! {

/// a history as short as it gets that ends in `from`: planned by
/// unproved code, replayed into a fresh image, compared
pub(super) fn restate(from: &Volumes, layout: Layout, Ghost(body): Ghost<Seq<u8>>) -> (out: Result<
    (Image, Vec<u8>, Ghost<Seq<SpecStoredOp>>),
    StoreError,
>)
    requires
        from.inv(body),
        layout.data_at + layout.blocks * BLOCK <= body.len() <= u64::MAX,
    ensures
        match out {
            Ok((image, log, ops)) => {
                &&& image.inv(ops@, body)
                &&& image.layout() == layout
                &&& image.space(body) == from.space(body)
                &&& log@ == enc_log(ops@)
                &&& all_encodable(ops@)
                &&& log@.len() <= layout.room
            },
            Err(e) => e == StoreError::LogFull || e == StoreError::BadPlan,
        },
{
    let count = sections(from);
    let mut image = Image::new(layout, Ghost(body));
    let mut log: Vec<u8> = Vec::new();
    let ghost mut ops = Seq::<SpecStoredOp>::empty();
    let mut k = 0;
    while k < count
        invariant
            image.inv(ops, body),
            image.layout() == layout,
            all_encodable(ops),
            log@ == enc_log(ops),
            log@.len() <= layout.room,
        decreases count - k,
    {
        let steps = section(from, k);
        let mut n = 0;
        while n < steps.len()
            invariant
                n <= steps.len(),
                image.inv(ops, body),
                image.layout() == layout,
                all_encodable(ops),
                log@ == enc_log(ops),
                log@.len() <= layout.room,
            decreases steps.len() - n,
        {
            let op = &steps[n];
            match op_len(op) {
                Some(len) if len as u64 <= layout.room - log.len() as u64 => {},
                _ => return Err(StoreError::LogFull),
            }
            if image.absorb(op, Ghost(ops), Ghost(body)).is_err() {
                return Err(StoreError::BadPlan);
            }
            put_op(&mut log, op);
            proof {
                assert(ops.push(op@).drop_last() =~= ops);
                ops = ops.push(op@);
            }
            n += 1;
        }
        k += 1;
    }
    if !image.has_volumes(from, Ghost(ops), Ghost(body)) {
        return Err(StoreError::BadPlan);
    }
    Ok((image, log, Ghost(ops)))
}

impl<D: Disk> Store<D> {
    /// pending work commits with it. unreferenced blocks become free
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
                    &&& final(self).leaves(old(self))
                    &&& final(self).idle()
                    &&& final(self)@ == old(self)@
                    &&& replay(final(self).durable()) == Some(final(self)@)
                    &&& final(self).flushing() == Seq::<SpecOp>::empty()
                    &&& final(self).pending() == Seq::<SpecOp>::empty()
                },
                Err(StoreError::LogFull) | Err(StoreError::BadPlan) => {
                    &&& !final(self).failed()
                    &&& final(self).leaves(old(self))
                    &&& final(self)@ == old(self)@
                    &&& final(self).durable() == old(self).durable() + old(self).flushing()
                    &&& final(self).pending() == old(self).pending()
                },
                Err(_) => final(self).failed() && final(self).leaves(old(self)) && final(self)@ == old(self)@,
            },
    {
        if self.drain().is_err() {
            return Err(StoreError::Io);
        }
        self.switch(Ghost(allowed))
    }

    /// other half holds the flushed new log. no head yet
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
                    &&& final(self).leaves(old(self))
                    &&& final(self).idle()
                    &&& final(self)@ == old(self)@
                    &&& replay(final(self).durable()) == Some(final(self)@)
                    &&& final(self).flushing() == Seq::<SpecOp>::empty()
                    &&& final(self).pending() == Seq::<SpecOp>::empty()
                },
                Err(StoreError::LogFull) | Err(StoreError::BadPlan) => {
                    &&& !final(self).failed()
                    &&& final(self).leaves(old(self))
                    &&& final(self)@ == old(self)@
                    &&& final(self).durable() == old(self).durable()
                    &&& final(self).flushing() == old(self).flushing()
                    &&& final(self).pending() == old(self).pending()
                },
                Err(_) => final(self).failed() && final(self).leaves(old(self)) && final(self)@ == old(self)@,
            },
    {
        // whatever is being built beside: this comes first
        self.draft = None;
        let ghost alone = *self;
        let ghost body = self.disk.model().body;
        proof {
            self.no_draft_rests(self.disk.model());
            self.image.space_is_replay(self.all(), body);
        }
        let (image, log, Ghost(ops)) = restate(self.image.volumes(Ghost(self.all()), Ghost(body)), self.layout, Ghost(body))?;
        assert(self.image.inv(self.all(), body));
        if self.head.seq >= u64::MAX - 1 {
            self.failed = true;
            return Err(StoreError::Io);
        }
        let mut hash = Hasher::new();
        hash.feed(log.as_slice());
        let ghost none = Seq::<u8>::empty();
        proof {
            assert(hash.fed() =~= log@);
            assert(none + log@ =~= log@);
            assert(log_in(body, (1 - self.head.half) as u64, 0) =~= none);
            assert(forall|a: int| #[trigger] old(self).named(a) ==> alone.named(a));
        }
        match self.finish_beside(image, log.as_slice(), 0, hash, Ghost(none), Ghost(ops), Ghost(allowed)) {
            Ok(_) => Ok(()),
            Err(_) => Err(StoreError::Io),
        }
    }

    /// `bytes` into the half not in use, `from` its start. then all of
    /// that half is flushed
    pub(super) fn fill(
        &mut self,
        bytes: &[u8],
        from: u64,
        Ghost(image): Ghost<Image>,
        Ghost(ops): Ghost<Seq<SpecStoredOp>>,
        Ghost(allowed): Ghost<spec_fn(Crashed) -> bool>,
    ) -> (done: Result<(), StoreError>)
        requires
            old(self).inv(),
            !old(self).failed,
            !old(self).flying,
            !old(self).waiting,
            old(self).draft is None,
            image.inv(ops, old(self).disk.model().body),
            image.layout() == old(self).layout,
            from + bytes@.len() <= old(self).layout.room,
            forall|c: Crashed| recovered(c) == Some(old(self).durable()) ==> #[trigger] allowed(c),
        ensures
            final(self).inv(),
            match done {
                Ok(()) => {
                    let (was, now) = (old(self).disk.model().body, final(self).disk.model().body);
                    let at = old(self).spare_at();
                    &&& !final(self).failed
                    &&& final(self).leaves(old(self))
                    &&& !final(self).flying
                    &&& final(self).disk.model().quiet()
                    &&& final(self).image == old(self).image
                    &&& final(self).head == old(self).head
                    &&& final(self).layout == old(self).layout
                    &&& final(self).draft is None
                    &&& final(self)@ == old(self)@
                    &&& final(self).durable() == old(self).durable()
                    &&& image.inv(ops, now)
                    &&& image.space(now) == image.space(was)
                    &&& now.len() == was.len()
                    &&& forall|k: int| 0 <= k < from ==> #[trigger] now[at + k] == was[at + k]
                    &&& forall|k: int| 0 <= k < bytes@.len() ==> #[trigger] now[at + from + k] == bytes@[k]
                },
                Err(_) => final(self).failed && final(self).leaves(old(self)) && final(self)@ == old(self)@,
            },
    {
        let ghost idle = self.disk.model();
        self.lay_beside(bytes, from, Ghost(allowed))?;
        let ghost written = self.disk.model();
        assert(self.image.inv(self.all(), written.body));
        if self.disk.sync().is_err() {
            self.failed = true;
            return Err(StoreError::Io);
        }
        proof {
            let body = written.body;
            image.space_is_replay(ops, idle.body);
            assert forall|i: int| #[trigger] image.marked(i) implies idle.body[i] == body[i] by {
                assert(image.layout().in_data(i));
            }
            image.ignores_unmarked(ops, idle.body, body);
            written.synced_bytes_are_held(self.layout.log_at(self.head.half), self.head.len as int);
            Self::sync_holds_all(written, self.image, self.all());
            self.sync_keeps(written);
            self.no_draft_rests(self.disk.model());
        }
        Ok(())
    }

    /// head to the log in the other half. `image`, its replay, becomes
    /// the volumes, and those before are given back
    pub(super) fn turn(
        &mut self,
        mut image: Image,
        len: u64,
        log: Hasher,
        Ghost(ops): Ghost<Seq<SpecStoredOp>>,
        Ghost(allowed): Ghost<spec_fn(Crashed) -> bool>,
    ) -> (done: Result<Image, StoreError>)
        requires
            old(self).inv(),
            !old(self).failed,
            !old(self).flying,
            old(self).draft is None,
            old(self).disk.model().quiet(),
            old(self).head.seq < u64::MAX - 1,
            image.inv(ops, old(self).disk.model().body),
            image.layout() == old(self).layout,
            image.space(old(self).disk.model().body) == old(self)@,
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
                Ok(_) => {
                    &&& !final(self).failed()
                    &&& final(self).leaves(old(self))
                    &&& final(self).idle()
                    &&& final(self)@ == old(self)@
                    &&& replay(final(self).durable()) == Some(final(self)@)
                    &&& final(self).flushing() == Seq::<SpecOp>::empty()
                    &&& final(self).pending() == Seq::<SpecOp>::empty()
                },
                Err(_) => final(self).failed() && final(self).leaves(old(self)) && final(self)@ == old(self)@,
            },
    {
        let other = 1 - self.head.half;
        let next = Head {
            seq: self.head.seq + 1,
            half: other,
            len,
            safe: len,
            base: len,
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
            self.image.space_is_replay(self.all(), body);
            image.space_is_replay(ops, body);
            assert(tail_in(body, other, len, len) =~= enc_log(none));
            assert(batch_data(none, body) =~= Seq::<u8>::empty());
            assert(ops + none =~= ops);
            quiet.quiet_bytes_are_held(at, len as int);
            assert forall|i: int, r: int| 0 <= i < ops.len() && 0 <= r < runs(ops[i]).len() && (#[trigger] runs(ops[i])[r]).len > 0 implies quiet.holds(
                runs(ops[i])[r].addr as int,
                runs(ops[i])[r].of(body),
            ) by {
                quiet.quiet_bytes_are_held(runs(ops[i])[r].addr as int, runs(ops[i])[r].len as int);
            }
            assert(settled(moved, self.slot, self.head, self.base@, self.last@));
            assert(proposed(moved, self.slot, self.head, next, ops, none));
            assert forall|c: Crashed| moved.may_crash_to(c) implies #[trigger] allowed(c) by {
                crash_keeps_or_takes(moved, c, self.slot, self.head, self.base@, self.last@, Some((next, ops, none)));
            }
        }
        assert(self.image.inv(self.all(), body));
        if self.disk.write_head(1 - self.slot, bytes.as_slice(), Ghost(allowed)).is_err() {
            self.failed = true;
            return Err(StoreError::Io);
        }
        if self.disk.sync().is_err() {
            self.failed = true;
            return Err(StoreError::Io);
        }
        core::mem::swap(&mut self.image, &mut image);
        self.head = next;
        self.slot = 1 - self.slot;
        self.log = log;
        self.held.clear();
        self.pend.clear();
        self.hashing = true;
        self.spare = self.budget;
        self.data = Hasher::new();
        self.twinned = 0;
        self.twin = Hasher::new();
        self.loose = false;
        self.rotten = false;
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
            self.no_draft_rests(self.disk.model());
        }
        Ok(image)
    }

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
