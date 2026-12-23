//! seal, flush, settle

#[cfg(verus_keep_ghost)]
use super::crash::*;
use super::error::StoreError;
#[cfg(verus_keep_ghost)]
use super::image::Image;
#[cfg(verus_keep_ghost)]
use super::layout::Layout;
#[cfg(verus_keep_ghost)]
use super::recovered::*;
use super::store::*;
use crate::disk::{Crashed, Disk, DiskView};
#[cfg(verus_keep_ghost)]
use crate::hash::blake3;
use crate::hash::Hasher;
#[cfg(verus_keep_ghost)]
use crate::model::SpecOp;
#[cfg(verus_keep_ghost)]
use crate::stored::SpecStoredOp;
#[cfg(verus_keep_ghost)]
use crate::stored::{covered, runs};
#[cfg(verus_keep_ghost)]
use crate::wire::{dec_head_inverts_enc, enc_head, enc_log};
#[cfg(verus_keep_ghost)]
use crate::wire::{dec_log_concat, dec_log_inverts_enc, enc_log_concat};
use crate::wire::{put_head, Head};
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::set_lib::{range_set_properties, set_int_range};

verus! {

/// `tail` written at the log's end extends it
proof fn log_grows(d: DiskView, half: u64, len: u64, tail: Seq<u8>)
    requires
        half <= 1,
        ({
            let layout = Layout::of(d.body.len());
            &&& layout.log_at(half) + len + tail.len() <= d.body.len()
            &&& 0 <= layout.log_at(half)
        }),
        len + tail.len() <= u64::MAX,
    ensures
        ({
            let at = Layout::of(d.body.len()).log_at(half) + len;
            log_in(d.write(at, tail).body, half, (len + tail.len()) as u64) == log_in(d.body, half, len) + tail
        }),
{
    let at = Layout::of(d.body.len()).log_at(half) + len;
    let w = d.write(at, tail);
    assert(w.body.len() == d.body.len());
    assert(log_in(w.body, half, (len + tail.len()) as u64) =~= log_in(d.body, half, len) + tail);
}

impl<D: Disk> Store<D> {
    /// head never names unflushed data unless its digest vouches
    pub fn seal_within(&mut self, Ghost(allowed): Ghost<spec_fn(Crashed) -> bool>) -> (ticket: Result<
        Option<Ticket>,
        StoreError,
    >)
        requires
            old(self).inv(),
            forall|c: Crashed|
                (recovered(c) == Some(old(self).durable()) || recovered(c) == Some(
                    old(self).durable() + old(self).flushing(),
                ) || recovered(c) == Some(old(self).durable() + old(self).flushing() + old(self).carried())
                    || recovered(c) == Some(old(self).durable() + old(self).flushing() + old(self).pending()))
                    ==> #[trigger] allowed(c),
        ensures
            !final(self).failed() ==> final(self).keeps(old(self)),
            final(self).inv(),
            match ticket {
                Ok(Some(_)) => {
                    &&& !final(self).failed()
                    &&& old(self).idle()
                    &&& !final(self).idle()
                    &&& final(self)@ == old(self)@
                    &&& final(self).durable() == old(self).durable()
                    &&& final(self).flushing() + final(self).pending() == old(self).pending()
                    &&& final(self).flushing() == old(self).carried() || final(self).pending() == Seq::<SpecOp>::empty()
                    &&& old(self).ripe() ==> final(self).pending() == Seq::<SpecOp>::empty()
                },
                Ok(None) => {
                    &&& !final(self).failed()
                    &&& final(self)@ == old(self)@
                    &&& final(self).durable() == old(self).durable()
                    &&& final(self).flushing() == old(self).flushing()
                    &&& final(self).pending() == old(self).pending()
                    &&& final(self).carried() == old(self).carried()
                    &&& final(self).idle() == old(self).idle()
                    &&& old(self).idle() ==> old(self).pending() == Seq::<SpecOp>::empty()
                },
                Err(_) => final(self).failed(),
            },
    {
        if self.failed {
            return Err(StoreError::Io);
        }
        if self.flying || self.waiting {
            return Ok(None);
        }
        let ghost (sure, fresh) = (self.held_ops@, self.pend_ops@);
        let ghost body = self.disk.model().body;
        proof {
            Self::no_bytes_no_ops(sure);
            Self::no_bytes_no_ops(fresh);
            assert(self.queue() =~= sure + fresh);
            reads_append(sure, fresh, body);
        }
        if self.held.is_empty() && self.pend.is_empty() {
            return Ok(None);
        }
        let whole = self.hashing;
        if whole || !self.held.is_empty() {
            self.stage(whole, Ghost(allowed))?;
        } else {
            assert(self.batch() =~= sure);
        }
        let ticket = self.ride(!whole);
        proof {
            let body = self.disk.model().body;
            if whole {
                assert(self.batch() =~= sure + fresh);
                assert(self.queue() =~= Seq::<SpecStoredOp>::empty());
            } else {
                assert(self.batch() =~= sure);
                assert(self.queue() =~= fresh);
            }
        }
        Ok(Some(ticket))
    }

    /// pending ops ride: data stable when flush ends
    pub(super) fn ride(&mut self, partial: bool) -> (ticket: Ticket)
        requires
            !old(self).failed,
            !old(self).waiting,
            old(self).inv(),
            old(self).held_ops@.len() == 0,
        ensures
            final(self).keeps(old(self)),
            final(self).inv(),
            !final(self).failed,
            final(self).waiting,
            final(self).flying == old(self).flying,
            final(self)@ == old(self)@,
            final(self).device().body == old(self).device().body,
            final(self).kept() == old(self).kept(),
            final(self).mid@ == old(self).mid@,
            final(self).tip@ == old(self).tip@,
            final(self).queue() == old(self).queue(),
    {
        let ghost (rides, none) = (self.pend_ops@, Seq::<SpecStoredOp>::empty());
        proof {
            assert(enc_log(none) =~= Seq::<u8>::empty());
            assert(batch_data(none, self.disk.model().body) =~= Seq::<u8>::empty());
            assert(self.held_ops@ =~= none);
            assert(self.queue() =~= rides);
        }
        self.wait.append(&mut self.pend);
        let flush = self.disk.flush_begin();
        self.waiting = true;
        self.serial = self.serial.wrapping_add(1);
        self.data = Hasher::new();
        self.hashing = true;
        self.spare = self.budget;
        proof {
            self.wait_ops@ = rides;
            self.pend_ops@ = none;
            assert(self.queue() =~= rides);
            Self::nothing_late_is_clear(self.layout, self.tip@);
            Self::nothing_late_is_clear(self.layout, rides);
        }
        Ticket { store: self.id, serial: self.serial, pending: flush, partial }
    }

    /// batch: `held`, plus `pend` if `whole`
    pub(super) fn stage(&mut self, whole: bool, Ghost(allowed): Ghost<spec_fn(Crashed) -> bool>) -> (done: Result<
        (),
        StoreError,
    >)
        requires
            old(self).inv(),
            !old(self).failed,
            !old(self).flying,
            !old(self).waiting,
            whole ==> old(self).hashing,
            old(self).held@.len() > 0 || (whole && old(self).pend@.len() > 0),
            forall|c: Crashed|
                (recovered(c) == Some(old(self).durable()) || recovered(c) == Some(
                    old(self).durable() + old(self).carried(),
                ) || recovered(c) == Some(old(self).durable() + old(self).pending())) ==> #[trigger] allowed(c),
        ensures
            !final(self).failed() ==> final(self).keeps(old(self)),
            match done {
                Ok(()) => {
                    &&& !final(self).failed
                    &&& final(self).flying
                    &&& !final(self).waiting
                    &&& final(self).inv()
                    &&& final(self)@ == old(self)@
                    &&& final(self).kept() == old(self).kept()
                    &&& final(self).mid@ == old(self).held_ops@
                    &&& final(self).tip@ == if whole {
                        old(self).pend_ops@
                    } else {
                        Seq::<SpecStoredOp>::empty()
                    }
                    &&& final(self).held_ops@ == Seq::<SpecStoredOp>::empty()
                    &&& final(self).wait_ops@ == Seq::<SpecStoredOp>::empty()
                    &&& final(self).pend_ops@ == if whole {
                        Seq::<SpecStoredOp>::empty()
                    } else {
                        old(self).pend_ops@
                    }
                    &&& final(self).durable() == old(self).durable()
                    &&& final(self).flushing() + final(self).pending() == old(self).pending()
                    &&& !whole ==> final(self).flushing() == old(self).carried()
                },
                Err(_) => final(self).failed && final(self).inv(),
            },
    {
        if self.head.seq >= u64::MAX - 1 {
            self.failed = true;
            return Err(StoreError::Io);
        }
        let ghost idle = self.disk.model();
        let ghost none = Seq::<SpecStoredOp>::empty();
        let ghost (kept, mid, fresh) = (self.kept(), self.held_ops@, self.pend_ops@);
        let mut tail: Vec<u8> = Vec::with_capacity(self.held.len() + self.pend.len());
        tail.extend_from_slice(self.held.as_slice());
        if whole {
            tail.extend_from_slice(self.pend.as_slice());
        }
        assert(tail@ =~= self.held@ + if whole {
            self.pend@
        } else {
            Seq::<u8>::empty()
        });
        let at = self.log_at(self.head.half) + self.head.len;
        let ghost written = idle.write(at as int, tail@);
        proof {
            assert(self.batch() =~= none);
            self.log_write_keeps_inv(at as int, tail@);
            assert(self.flushing() =~= Seq::<SpecOp>::empty());
            assert(self.durable() + self.flushing() =~= self.durable());
            self.crash_allowed(written, allowed);
            assert(self.queue() =~= mid + fresh);
            reads_append(mid, fresh, idle.body);
            reads_append(mid, fresh, written.body);
            log_grows(idle, self.head.half, self.head.len, tail@);
            assert(enc_log(none) =~= Seq::<u8>::empty());
        }
        if self.disk.write(at, tail.as_slice(), Ghost(allowed)).is_err() {
            self.failed = true;
            return Err(StoreError::Io);
        }
        let ghost logged = *self;
        proof {
            logged.log_write_keeps(old(self), at as int, tail@);
        }
        let done = self.propose(tail.as_slice(), whole, Ghost(allowed));
        proof {
            if done is Ok {
                let (body, rest) = (written.body, self.pend_ops@);
                let tip = self.tip@;
                assert(self.batch() =~= mid + tip);
                assert(self.queue() =~= rest);
                assert(mid + tip + rest =~= mid + fresh);
                assert(mid + none =~= mid);
                reads_append(mid + tip, rest, body);
            }
        }
        done
    }

    /// `tail`: batch log, already on device
    pub(super) fn propose(&mut self, tail: &[u8], whole: bool, Ghost(allowed): Ghost<spec_fn(Crashed) -> bool>) -> (done:
        Result<(), StoreError>)
        requires
            old(self).inv(),
            !old(self).failed,
            !old(self).flying,
            !old(self).waiting,
            whole ==> old(self).hashing,
            old(self).head.seq < u64::MAX - 1,
            tail@ == old(self).held@ + if whole {
                old(self).pend@
            } else {
                Seq::<u8>::empty()
            },
            ({
                let (head, body) = (old(self).head, old(self).disk.model().body);
                log_in(body, head.half, (head.len + tail@.len()) as u64) == log_in(body, head.half, head.len) + tail@
            }),
            forall|c: Crashed|
                (recovered(c) == Some(old(self).durable()) || recovered(c) == Some(
                    old(self).durable() + old(self).carried(),
                ) || recovered(c) == Some(old(self).durable() + old(self).pending())) ==> #[trigger] allowed(c),
        ensures
            !final(self).failed() ==> final(self).keeps(old(self)),
            match done {
                Ok(()) => {
                    &&& !final(self).failed
                    &&& final(self).flying
                    &&& !final(self).waiting
                    &&& final(self).inv()
                    &&& final(self)@ == old(self)@
                    &&& final(self).device().body == old(self).device().body
                    &&& final(self).kept() == old(self).kept()
                    &&& final(self).mid@ == old(self).held_ops@
                    &&& final(self).tip@ == if whole {
                        old(self).pend_ops@
                    } else {
                        Seq::<SpecStoredOp>::empty()
                    }
                    &&& final(self).held_ops@ == Seq::<SpecStoredOp>::empty()
                    &&& final(self).wait_ops@ == Seq::<SpecStoredOp>::empty()
                    &&& final(self).pend_ops@ == if whole {
                        Seq::<SpecStoredOp>::empty()
                    } else {
                        old(self).pend_ops@
                    }
                },
                Err(_) => final(self).failed && final(self).inv(),
            },
    {
        let ghost written = self.disk.model();
        let ghost body = written.body;
        let ghost none = Seq::<SpecStoredOp>::empty();
        let ghost (kept, mid, fresh) = (self.kept(), self.held_ops@, self.pend_ops@);
        let ghost tip = if whole {
            fresh
        } else {
            none
        };
        let mut next_log = self.log.fork();
        next_log.feed(tail);
        let data = if whole {
            self.data.digest()
        } else {
            Hasher::new().digest()
        };
        let next = Head {
            seq: self.head.seq + 1,
            len: self.head.len + tail.len() as u64,
            safe: self.head.len + self.held.len() as u64,
            log: next_log.digest(),
            data,
            ..self.head
        };
        let bytes = put_head(&next);
        let ghost moved = written.write_head(1 - self.slot, bytes@);
        proof {
            assert(next.half == self.head.half && next.size == self.head.size && next.flags == self.head.flags);
            assert(enc_log(none) =~= Seq::<u8>::empty());
            assert(batch_data(none, body) =~= Seq::<u8>::empty());
            assert(tail@ =~= enc_log(mid) + enc_log(tip));
            self.staged(written, next, tip);
            self.crash_takes(moved, next, tip, allowed);
        }
        if self.disk.write_head(1 - self.slot, bytes.as_slice(), Ghost(allowed)).is_err() {
            self.failed = true;
            return Err(StoreError::Io);
        }
        self.flying = true;
        self.next = next;
        self.next_log = next_log;
        self.held.clear();
        if whole {
            self.pend.clear();
            self.data = Hasher::new();
        }
        proof {
            self.mid@ = mid;
            self.tip@ = tip;
            self.held_ops@ = none;
            if whole {
                self.pend_ops@ = none;
            }
            assert(self.all() =~= old(self).all());
            assert(held(moved, none));
        }
        Ok(())
    }

    pub(super) proof fn crash_takes(&self, moved: DiskView, next: Head, tip: Seq<SpecStoredOp>, allowed: spec_fn(Crashed) -> bool)
        requires
            !self.flying,
            self.inv(),
            !self.failed,
            moved.body == self.disk.model().body,
            tip == self.pend_ops@ || tip == Seq::<SpecStoredOp>::empty(),
            self.wait_ops@.len() == 0,
            settled(moved, self.slot, self.head, self.base@, self.last@),
            proposed(moved, self.slot, self.head, next, self.kept() + self.held_ops@, tip),
            forall|c: Crashed|
                (recovered(c) == Some(self.durable()) || recovered(c) == Some(self.durable() + self.carried())
                    || recovered(c) == Some(self.durable() + self.pending())) ==> #[trigger] allowed(c),
        ensures
            forall|c: Crashed| moved.may_crash_to(c) ==> #[trigger] allowed(c),
    {
        let body = moved.body;
        let (kept, mid) = (self.kept(), self.held_ops@);
        reads_append(kept, mid, body);
        reads_append(kept, mid + tip, body);
        assert(kept + mid + tip =~= kept + (mid + tip));
        assert(mid + Seq::<SpecStoredOp>::empty() =~= mid);
        assert(self.queue() =~= mid + self.pend_ops@);
        assert forall|c: Crashed| moved.may_crash_to(c) implies #[trigger] allowed(c) by {
            crash_keeps_or_takes(moved, c, self.slot, self.head, self.base@, self.last@, Some((next, kept + mid, tip)));
        }
    }

    pub(super) proof fn staged(&self, w: DiskView, next: Head, tip: Seq<SpecStoredOp>)
        requires
            !self.flying,
            !self.waiting,
            self.inv_on(w),
            self.head.seq < u64::MAX - 1,
            tip == self.pend_ops@ || tip == Seq::<SpecStoredOp>::empty(),
            next.seq == self.head.seq + 1,
            next.half == self.head.half,
            next.size == self.head.size,
            next.flags == self.head.flags,
            next.safe == self.head.len + self.held@.len(),
            next.len == next.safe + enc_log(tip).len(),
            next.len <= self.layout.room,
            log_in(w.body, next.half, next.len) == log_in(w.body, next.half, self.head.len) + (self.held@ + enc_log(
                tip,
            )),
            next.log == blake3(log_in(w.body, next.half, next.len)),
            next.data == blake3(batch_data(tip, w.body)),
        ensures
            ({
                let moved = w.write_head(1 - self.slot, enc_head(next));
                &&& enc_head(next).len() == crate::wire::HEAD_LEN
                &&& settled(moved, self.slot, self.head, self.base@, self.last@)
                &&& proposed(moved, self.slot, self.head, next, self.kept() + self.held_ops@, tip)
            }),
    {
        let (kept, mid) = (self.kept(), self.held_ops@);
        let half = self.head.half;
        let body = w.body;
        let moved = w.write_head(1 - self.slot, enc_head(next));
        let old_log = log_in(body, half, self.head.len);
        dec_head_inverts_enc(next);
        self.image.space_is_replay(self.all(), body);
        self.tip_fits(tip, body);
        dec_log_inverts_enc(mid);
        dec_log_inverts_enc(tip);
        log_splits(body, half, next.safe, next.len, old_log, enc_log(mid), enc_log(tip));
        dec_log_concat(old_log, enc_log(mid));
        assert(held(moved, kept));
        assert(held(moved, mid));
        held_append(moved, kept, mid);
    }

    pub(super) proof fn tip_fits(&self, tip: Seq<SpecStoredOp>, body: Seq<u8>)
        requires
            self.image.inv(self.all(), body),
            tip == self.pend_ops@ || tip == Seq::<SpecStoredOp>::empty(),
        ensures
            fit(tip, body.len()),
    {
        self.within_all();
        self.image.space_is_replay(self.all(), body);
        assert forall|i: int, r: int| 0 <= i < tip.len() && 0 <= r < runs(tip[i]).len() implies (#[trigger] runs(tip[i])[r]).within(body.len()) by {
            let j = choose|j: int| 0 <= j < self.all().len() && self.all()[j] == tip[i];
            assert(runs(self.all()[j])[r].within(body.len()));
        }
    }

    /// device was `before` until the covering flush finished
    pub(super) fn land(&mut self, Ghost(before): Ghost<DiskView>)
        requires
            !old(self).failed,
            old(self).flying,
            old(self).inv_on(before),
            ({
                let d = old(self).disk.model();
                let next = old(self).next;
                &&& d.wf()
                &&& d.body == before.body
                &&& d.head == before.head
                &&& d.stable_head == before.head
                &&& d.holds(old(self).layout.log_at(next.half), log_in(d.body, next.half, next.len))
                &&& held(d, old(self).kept() + old(self).batch())
                &&& held(d, old(self).held_ops@)
            }),
        ensures
            final(self).keeps(old(self)),
            final(self).inv_on(DiskView { late: before.late, ..final(self).disk.model() }),
            !final(self).failed,
            !final(self).flying,
            final(self).disk.model() == old(self).disk.model(),
            final(self).image == old(self).image,
            final(self).kept() == old(self).kept() + old(self).batch(),
            final(self).mid@ == Seq::<SpecStoredOp>::empty(),
            final(self).tip@ == Seq::<SpecStoredOp>::empty(),
            final(self).held_ops@ == old(self).held_ops@,
            final(self).wait_ops@ == old(self).wait_ops@,
            final(self).pend_ops@ == old(self).pend_ops@,
            final(self).held@ == old(self).held@,
            final(self).wait@ == old(self).wait@,
            final(self).pend@ == old(self).pend@,
            final(self).hashing == old(self).hashing,
            final(self).data.fed() == old(self).data.fed(),
            final(self).budget == old(self).budget,
            final(self).waiting == old(self).waiting,
    {
        let ghost d = self.disk.model();
        let ghost none = Seq::<SpecStoredOp>::empty();
        let ghost (kept, mid, tip) = (self.kept(), self.mid@, self.tip@);
        proof {
            dec_head_inverts_enc(self.next);
            let half = self.next.half;
            assert(log_in(d.body, half, self.next.len) =~= log_in(d.body, half, self.next.safe) + tail_in(
                d.body,
                half,
                self.next.safe,
                self.next.len,
            ));
            dec_log_concat(log_in(d.body, half, self.next.safe), tail_in(d.body, half, self.next.safe, self.next.len));
            assert(kept + mid + tip =~= kept + self.batch());
        }
        self.head = self.next;
        self.slot = 1 - self.slot;
        self.log = self.next_log.fork();
        self.flying = false;
        proof {
            self.base@ = kept + mid;
            self.last@ = tip;
            self.mid@ = none;
            self.tip@ = none;
            assert(self.batch() =~= none);
            assert(self.all() =~= old(self).all());
            if let Some(late) = before.late {
                Self::nothing_late_is_clear(self.layout, none);
                assert(Self::clear(late, self.layout, none));
            }
        }
    }

    /// `all`: every pending op's data is stable too
    pub(super) fn finish(&mut self, all: bool, Ghost(before): Ghost<DiskView>)
        requires
            !old(self).failed,
            old(self).inv_on(before),
            ({
                let d = old(self).disk.model();
                let next = old(self).next;
                &&& d.wf()
                &&& d.body == before.body
                &&& d.head == before.head
                &&& d.stable_head == before.head
                &&& d.late is None
                &&& old(self).flying ==> d.holds(
                    old(self).layout.log_at(next.half),
                    log_in(d.body, next.half, next.len),
                )
                &&& d.holds(
                    old(self).layout.log_at(old(self).head.half),
                    log_in(d.body, old(self).head.half, old(self).head.len),
                )
                &&& held(d, old(self).kept() + old(self).batch())
                &&& held(d, old(self).held_ops@ + old(self).wait_ops@)
                &&& all ==> held(d, old(self).queue())
            }),
        ensures
            final(self).keeps(old(self)),
            final(self).inv(),
            !final(self).failed,
            final(self).idle(),
            final(self)@ == old(self)@,
            final(self).device() == old(self).device(),
            final(self).kept() == old(self).kept() + old(self).batch(),
            final(self).batch() == Seq::<SpecStoredOp>::empty(),
            final(self).queue() == old(self).queue(),
            all ==> final(self).hashing && final(self).held_ops@ == final(self).queue(),
    {
        let ghost d = self.disk.model();
        let ghost none = Seq::<SpecStoredOp>::empty();
        let ghost (sure, rides, fresh) = (self.held_ops@, self.wait_ops@, self.pend_ops@);
        proof {
            assert(held(d, sure)) by {
                assert forall|i: int| 0 <= i < sure.len() implies #[trigger] sure[i] == (sure + rides)[i] by {}
            }
        }
        if self.flying {
            self.land(Ghost(before));
        } else {
            proof {
                assert(self.batch() =~= none);
                assert(self.kept() + self.batch() =~= self.kept());
                dec_head_inverts_enc(self.head);
            }
        }
        proof {
            enc_log_concat(sure, rides);
            enc_log_concat(sure + rides, fresh);
            assert(batch_data(none, d.body) =~= Seq::<u8>::empty());
            assert(enc_log(none) =~= Seq::<u8>::empty());
        }
        self.held.append(&mut self.wait);
        if all {
            self.held.append(&mut self.pend);
            self.hashing = true;
            self.spare = self.budget;
            self.data = Hasher::new();
        }
        self.waiting = false;
        proof {
            self.held_ops@ = if all {
                sure + rides + fresh
            } else {
                sure + rides
            };
            self.wait_ops@ = none;
            if all {
                self.pend_ops@ = none;
            }
            assert(self.queue() =~= sure + rides + fresh);
            assert(self.batch() =~= none);
        }
    }

    /// stale ticket ignored
    pub fn settle(&mut self, flushed: Flushed) -> (done: Result<(), StoreError>)
        requires
            old(self).inv(),
        ensures
            !final(self).failed() ==> final(self).keeps(old(self)),
            final(self).inv(),
            match done {
                Ok(()) => {
                    &&& !final(self).failed()
                    &&& final(self)@ == old(self)@
                    &&& final(self).pending() == old(self).pending()
                    &&& final(self).durable() + final(self).flushing() == old(self).durable() + old(self).flushing()
                },
                Err(_) => final(self).failed(),
            },
    {
        if self.failed {
            return Err(StoreError::Io);
        }
        if !self.waiting || flushed.store != self.id || flushed.serial != self.serial {
            return Ok(());
        }
        if flushed.done.is_err() {
            self.failed = true;
            return Err(StoreError::Io);
        }
        let ghost d = self.disk.model();
        let ghost (kept, batch) = (self.kept(), self.batch());
        proof {
            self.flush_holds(d);
            reads_append(kept, batch, d.body);
        }
        self.disk.flush_end();
        let ghost flushed = *self;
        assert(flushed.keeps(old(self)));
        self.finish(false, Ghost(d));
        proof {
            assert(self.flushing() =~= Seq::<SpecOp>::empty());
            assert(self.durable() + self.flushing() =~= self.durable());
        }
        Ok(())
    }

    /// own flush. ticket still out goes stale
    pub fn drain(&mut self) -> (done: Result<(), StoreError>)
        requires
            old(self).inv(),
        ensures
            !final(self).failed() ==> final(self).keeps(old(self)),
            final(self).inv(),
            match done {
                Ok(()) => {
                    &&& !final(self).failed()
                    &&& final(self).idle()
                    &&& final(self)@ == old(self)@
                    &&& final(self).durable() == old(self).durable() + old(self).flushing()
                    &&& final(self).flushing() == Seq::<SpecOp>::empty()
                    &&& final(self).pending() == old(self).pending()
                    &&& old(self).idle() ==> final(self).carried() == old(self).carried()
                    &&& !old(self).idle() ==> final(self).ripe() && final(self).carried() == final(self).pending()
                },
                Err(_) => final(self).failed(),
            },
    {
        if self.failed {
            return Err(StoreError::Io);
        }
        if !self.flying && !self.waiting {
            proof {
                assert(self.batch() =~= Seq::<SpecStoredOp>::empty());
                assert(self.flushing() =~= Seq::<SpecOp>::empty());
                assert(self.durable() + self.flushing() =~= self.durable());
            }
            return Ok(());
        }
        let ghost d = self.disk.model();
        let ghost (kept, batch) = (self.kept(), self.batch());
        if self.disk.sync().is_err() {
            self.failed = true;
            return Err(StoreError::Io);
        }
        proof {
            self.sync_holds(d);
            reads_append(kept, batch, d.body);
        }
        let ghost synced = *self;
        assert(synced.keeps(old(self)));
        self.finish(true, Ghost(d));
        proof {
            assert(self.flushing() =~= Seq::<SpecOp>::empty());
        }
        Ok(())
    }

    pub fn commit_within(&mut self, Ghost(allowed): Ghost<spec_fn(Crashed) -> bool>) -> (done: Result<
        (),
        StoreError,
    >)
        requires
            old(self).inv(),
            forall|c: Crashed|
                (recovered(c) == Some(old(self).durable()) || recovered(c) == Some(
                    old(self).durable() + old(self).flushing(),
                ) || recovered(c) == Some(old(self).durable() + old(self).flushing() + old(self).carried())
                    || recovered(c) == Some(old(self).durable() + old(self).flushing() + old(self).pending()))
                    ==> #[trigger] allowed(c),
        ensures
            !final(self).failed() ==> final(self).keeps(old(self)),
            final(self).inv(),
            match done {
                Ok(()) => {
                    &&& !final(self).failed()
                    &&& final(self).idle()
                    &&& final(self)@ == old(self)@
                    &&& final(self).durable() == old(self).durable() + old(self).flushing() + old(self).pending()
                    &&& final(self).flushing() == Seq::<SpecOp>::empty()
                    &&& final(self).pending() == Seq::<SpecOp>::empty()
                },
                Err(_) => final(self).failed(),
            },
    {
        let ghost none = Seq::<SpecOp>::empty();
        let ghost (durable, pending) = (self.durable() + self.flushing(), self.pending());
        self.drain()?;
        assert(self.durable() + self.flushing() =~= durable);
        // tickets dropped: drains below flush
        let Some(_) = self.seal_within(Ghost(allowed))? else {
            assert(durable + none =~= durable);
            return Ok(());
        };
        let ghost first = self.flushing();
        assert(durable + first + none =~= durable + first);
        self.drain()?;
        assert(self.durable() + self.flushing() =~= durable + first);
        assert(durable + first + self.pending() =~= durable + pending);
        let _ = self.seal_within(Ghost(allowed))?;
        assert(self.flushing() + none =~= self.flushing());
        self.drain()
    }

    /// commits, then says all of the log arrived: a later change to it
    /// or to data is damage, never a torn batch to leave out
    pub fn rest(&mut self) -> (done: Result<(), StoreError>)
        requires
            old(self).inv(),
        ensures
            !final(self).failed() ==> final(self).keeps(old(self)),
            final(self).inv(),
            done is Ok ==> !final(self).failed() && final(self)@ == old(self)@ && final(self).durable() == old(
                self,
            ).durable() + old(self).flushing() + old(self).pending() && final(self).pending() == Seq::<
                SpecOp,
            >::empty(),
    {
        self.commit()?;
        if self.head.safe == self.head.len || self.head.seq >= u64::MAX - 1 {
            return Ok(());
        }
        let ghost sure = self.durable();
        let ghost before = *self;
        let nothing: Vec<u8> = Vec::new();
        proof {
            let (body, half, len) = (self.disk.model().body, self.head.half, self.head.len);
            assert(self.queue().len() == self.pending().len());
            assert(self.held_ops@ =~= Seq::<SpecStoredOp>::empty());
            assert(self.pend_ops@ =~= Seq::<SpecStoredOp>::empty());
            assert(self.held@ =~= Seq::<u8>::empty());
            assert(nothing@ =~= self.held@ + Seq::<u8>::empty());
            assert(log_in(body, half, len) + nothing@ =~= log_in(body, half, len));
            assert(sure + self.carried() =~= sure);
            assert(sure + self.pending() =~= sure);
        }
        self.propose(nothing.as_slice(), false, Ghost(|c: Crashed| recovered(c) == Some(sure)))?;
        proof {
            assert(self.batch() =~= Seq::<SpecStoredOp>::empty());
            assert(self.flushing() =~= Seq::<SpecOp>::empty());
            assert(self.queue() =~= Seq::<SpecStoredOp>::empty());
            assert(self.durable() + self.flushing() =~= sure);
        }
        self.drain()
    }

    pub(super) proof fn nothing_late_is_clear(layout: Layout, ops: Seq<SpecStoredOp>)
        ensures
            Self::clear(Set::<int>::empty(), layout, ops),
    {
        let late = Set::<int>::empty();
        assert forall|i: int, r: int| 0 <= i < ops.len() && 0 <= r < runs(ops[i]).len() implies late.disjoint(
            set_int_range((#[trigger] runs(ops[i])[r]).addr as int, runs(ops[i])[r].addr + runs(ops[i])[r].len),
        ) by {}
    }

    pub(super) proof fn flush_holds(&self, d: DiskView)
        requires
            self.inv_on(d),
            d.late is Some,
        ensures
            ({
                let e = d.flush_end();
                &&& e.wf()
                &&& e.body == d.body
                &&& e.head == d.head
                &&& e.stable_head == d.head
                &&& e.late is None
                &&& self.flying ==> e.holds(
                    self.layout.log_at(self.next.half),
                    log_in(d.body, self.next.half, self.next.len),
                )
                &&& e.holds(self.layout.log_at(self.head.half), log_in(d.body, self.head.half, self.head.len))
                &&& held(e, self.kept() + self.batch())
                &&& held(e, self.held_ops@ + self.wait_ops@)
            }),
    {
        let e = d.flush_end();
        let late = d.late.unwrap();
        self.image.space_is_replay(self.all(), d.body);
        self.within_all();
        d.held_bytes_survive_flush(self.layout.log_at(self.head.half), log_in(d.body, self.head.half, self.head.len));
        if self.flying {
            let at = self.layout.log_at(self.next.half);
            assert(late.disjoint(set_int_range(at, at + self.next.len))) by {
                range_set_properties::<int>(at, at + self.next.len);
            }
            d.flushed_bytes_are_held(at, self.next.len as int);
            assert(held(d, self.mid@)) by {
                assert forall|i: int| 0 <= i < self.mid@.len() implies #[trigger] self.mid@[i] == (self.kept()
                    + self.mid@)[self.kept().len() + i] by {}
            }
        }
        held_through_flush(d, self.kept());
        held_through_flush(d, self.mid@);
        held_through_flush(d, self.held_ops@);
        Self::flushed_is_held(d, self.image, self.all(), self.tip@, self.layout);
        Self::flushed_is_held(d, self.image, self.all(), self.wait_ops@, self.layout);
        held_append(e, self.kept(), self.mid@);
        held_append(e, self.kept() + self.mid@, self.tip@);
        assert(self.kept() + self.mid@ + self.tip@ =~= self.kept() + self.batch());
        held_append(e, self.held_ops@, self.wait_ops@);
    }

    pub(super) proof fn flushed_is_held(
        d: DiskView,
        image: Image,
        all: Seq<SpecStoredOp>,
        part: Seq<SpecStoredOp>,
        layout: Layout,
    )
        requires
            image.inv(all, d.body),
            d.wf(),
            d.late matches Some(late) && Self::clear(late, layout, part),
            forall|i: int| 0 <= i < part.len() ==> all.contains(#[trigger] part[i]),
        ensures
            held(d.flush_end(), part),
    {
        image.space_is_replay(all, d.body);
        assert forall|i: int, r: int| 0 <= i < part.len() && 0 <= r < runs(part[i]).len() implies (#[trigger] runs(part[i])[r]).within(d.body.len()) && (runs(part[i])[r].len > 0 ==> d.flush_end().holds(runs(part[i])[r].addr as int, runs(part[i])[r].of(d.body))) by {
            let j = choose|j: int| 0 <= j < all.len() && all[j] == part[i];
            assert(runs(all[j])[r].within(d.body.len()));
            d.flushed_bytes_are_held(runs(part[i])[r].addr as int, runs(part[i])[r].len as int);
        }
    }

    pub(super) proof fn sync_holds(&self, d: DiskView)
        requires
            self.inv_on(d),
        ensures
            ({
                let e = d.sync();
                &&& e.wf()
                &&& e.holds(self.layout.log_at(self.head.half), log_in(d.body, self.head.half, self.reach()))
                &&& e.holds(self.layout.log_at(self.head.half), log_in(d.body, self.head.half, self.head.len))
                &&& held(e, self.kept() + self.batch())
                &&& held(e, self.mid@)
                &&& held(e, self.held_ops@)
                &&& held(e, self.held_ops@ + self.wait_ops@)
                &&& held(e, self.queue())
            }),
    {
        let all = self.all();
        let (kept, batch, queue) = (self.kept(), self.batch(), self.queue());
        let front = self.held_ops@ + self.wait_ops@;
        self.image.space_is_replay(all, d.body);
        Self::sync_holds_all(d, self.image, all);
        d.synced_bytes_are_held(self.layout.log_at(self.head.half), self.reach() as int);
        d.synced_bytes_are_held(self.layout.log_at(self.head.half), self.head.len as int);
        assert forall|i: int| 0 <= i < (kept + batch).len() implies #[trigger] (kept + batch)[i] == all[i] by {}
        assert forall|i: int| 0 <= i < self.mid@.len() implies #[trigger] self.mid@[i] == all[kept.len() + i] by {}
        assert forall|i: int| 0 <= i < queue.len() implies #[trigger] queue[i] == all[kept.len() + batch.len() + i] by {}
        assert forall|i: int| 0 <= i < front.len() implies #[trigger] front[i] == queue[i] by {}
        assert forall|i: int| 0 <= i < self.held_ops@.len() implies #[trigger] self.held_ops@[i] == queue[i] by {}
    }
}

} // verus!
