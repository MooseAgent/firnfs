//! What device writes leave as it was: the invariant holds across any
//! write that misses what it reads.

#[cfg(verus_keep_ghost)]
use super::crash::*;
#[cfg(verus_keep_ghost)]
use super::image::Image;
#[cfg(verus_keep_ghost)]
use super::layout::Layout;
#[cfg(verus_keep_ghost)]
use super::recovered::*;
use super::store::*;
use crate::disk::Disk;
#[cfg(verus_keep_ghost)]
use crate::disk::{Crashed, DiskView};
#[cfg(verus_keep_ghost)]
use crate::model::read;
#[cfg(verus_keep_ghost)]
use crate::stored::SpecStoredOp;
#[cfg(verus_keep_ghost)]
use crate::stored::{covered, extent, resolve_all};
#[cfg(verus_keep_ghost)]
use crate::wire::dec_inverts_enc_op;
#[cfg(verus_keep_ghost)]
use crate::wire::{all_encodable, enc_log, encodable};
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::set_lib::{range_set_properties, set_int_range};

verus! {

impl<D: Disk> Store<D> {
    /// The invariant moves from device state `d` to `w` when everything it
    /// reads off the device is the same in both.
    pub(super) proof fn same_bytes_keep(&self, d: DiskView, w: DiskView)
        requires
            self.inv_on(d),
            w.wf(),
            w.body.len() == d.body.len(),
            w.head == d.head,
            w.stable_head == d.stable_head,
            self.image.inv(self.all(), w.body),
            forall|i: int|
                0 <= i < self.all().len() ==> extent(#[trigger] self.all()[i]).of(w.body) == extent(self.all()[i]).of(
                    d.body,
                ),
            log_in(w.body, self.head.half, self.reach()) == log_in(d.body, self.head.half, self.reach()),
            w.holds(self.layout.log_at(self.head.half), log_in(d.body, self.head.half, self.head.len)),
            held(w, self.kept()),
            held(w, self.mid@),
            held(w, self.held_ops@),
            self.waiting == w.late is Some,
            match w.late {
                Some(late) => Self::clear(late, self.layout, self.tip@) && Self::clear(
                    late,
                    self.layout,
                    self.wait_ops@,
                ),
                None => self.wait_ops@.len() == 0,
            },
        ensures
            self.inv_on(w),
            resolve_all(self.kept(), w.body) == resolve_all(self.kept(), d.body),
            resolve_all(self.batch(), w.body) == resolve_all(self.batch(), d.body),
            resolve_all(self.queue(), w.body) == resolve_all(self.queue(), d.body),
            resolve_all(self.held_ops@, w.body) == resolve_all(self.held_ops@, d.body),
    {
        let all = self.all();
        self.within_all();
        same_members(all, self.kept(), w.body, d.body);
        same_members(all, self.batch(), w.body, d.body);
        same_members(all, self.queue(), w.body, d.body);
        same_members(all, self.held_ops@, w.body, d.body);
        same_members(all, self.pend_ops@, w.body, d.body);
        self.head_keeps(d, w);
        if self.flying {
            self.flight_keeps(d, w);
        }
    }

    /// The durable head stays settled from device state `d` to `w` when
    /// its log and the data of its history are the same in both.
    pub(super) proof fn head_keeps(&self, d: DiskView, w: DiskView)
        requires
            self.inv_on(d),
            w.wf(),
            w.body.len() == d.body.len(),
            w.head == d.head,
            w.stable_head == d.stable_head,
            forall|i: int|
                0 <= i < self.all().len() ==> extent(#[trigger] self.all()[i]).of(w.body) == extent(self.all()[i]).of(
                    d.body,
                ),
            log_in(w.body, self.head.half, self.reach()) == log_in(d.body, self.head.half, self.reach()),
            w.holds(self.layout.log_at(self.head.half), log_in(d.body, self.head.half, self.head.len)),
            held(w, self.kept()),
        ensures
            settled(w, self.slot, self.head, self.base@, self.last@),
            log_in(w.body, self.head.half, self.head.len) == log_in(d.body, self.head.half, self.head.len),
    {
        let all = self.all();
        let last = self.last@;
        let half = self.head.half;
        let (safe, len, reach) = (self.head.safe, self.head.len, self.reach());
        let (was, now) = (log_in(d.body, half, reach), log_in(w.body, half, reach));
        assert(last =~= all.subrange(self.base@.len() as int, self.kept().len() as int));
        same_part(all, last, self.base@.len() as int, w.body, d.body);
        assert(log_in(w.body, half, len) =~= now.subrange(0, len as int));
        assert(log_in(d.body, half, len) =~= was.subrange(0, len as int));
        assert(log_in(w.body, half, safe) =~= now.subrange(0, safe as int));
        assert(log_in(d.body, half, safe) =~= was.subrange(0, safe as int));
        assert(tail_in(w.body, half, safe, len) =~= now.subrange(safe as int, len as int));
        assert(tail_in(d.body, half, safe, len) =~= was.subrange(safe as int, len as int));
    }

    /// The head in flight stays proposed from device state `d` to `w` when
    /// its log and the data of its batch are the same in both.
    pub(super) proof fn flight_keeps(&self, d: DiskView, w: DiskView)
        requires
            self.flying,
            self.inv_on(d),
            w.body.len() == d.body.len(),
            w.head == d.head,
            w.stable_head == d.stable_head,
            forall|i: int|
                0 <= i < self.all().len() ==> extent(#[trigger] self.all()[i]).of(w.body) == extent(self.all()[i]).of(
                    d.body,
                ),
            log_in(w.body, self.head.half, self.reach()) == log_in(d.body, self.head.half, self.reach()),
            held(w, self.kept()),
            held(w, self.mid@),
        ensures
            proposed(w, self.slot, self.head, self.next, self.kept() + self.mid@, self.tip@),
    {
        let all = self.all();
        let (kept, mid, tip) = (self.kept(), self.mid@, self.tip@);
        let half = self.head.half;
        let (far, reach) = (self.next.safe, self.reach());
        let (was, now) = (log_in(d.body, half, reach), log_in(w.body, half, reach));
        let at = (kept.len() + mid.len()) as int;
        assert(log_in(w.body, half, far) =~= now.subrange(0, far as int));
        assert(log_in(d.body, half, far) =~= was.subrange(0, far as int));
        assert(tail_in(w.body, half, far, reach) =~= now.subrange(far as int, reach as int));
        assert(tail_in(d.body, half, far, reach) =~= was.subrange(far as int, reach as int));
        assert(tip =~= all.subrange(at, at + tip.len()));
        same_part(all, tip, at, w.body, d.body);
        held_append(w, kept, mid);
    }

    /// An encodable run with no bytes has no operations.
    pub(super) proof fn no_bytes_no_ops(ops: Seq<SpecStoredOp>)
        requires
            all_encodable(ops),
        ensures
            enc_log(ops).len() == 0 ==> ops.len() == 0,
    {
        if ops.len() > 0 {
            dec_inverts_enc_op(ops.last(), Seq::empty());
        }
    }

    /// A write that misses every byte `image` has marked leaves on stable
    /// storage the data that was there: of the durable history, of the
    /// batch in flight where its head does not vouch for it, and of the
    /// pending operations a commit may take as they are.
    pub(super) proof fn held_parts_survive(&self, image: Image, at: int, data: Seq<u8>)
        requires
            self.inv_on(self.disk.model()),
            image.inv(self.all(), self.disk.model().body),
            0 <= at,
            data.len() > 0,
            at + data.len() <= self.disk.model().body.len(),
            forall|a: int| at <= a < at + data.len() ==> !image.marked(a),
        ensures
            ({
                let w = self.disk.model().write(at, data);
                &&& held(w, self.kept())
                &&& held(w, self.mid@)
                &&& held(w, self.held_ops@)
            }),
    {
        let d = self.disk.model();
        let all = self.all();
        let (kept, mid, sure) = (self.kept(), self.mid@, self.held_ops@);
        image.space_is_replay(all, d.body);
        Self::write_misses(d, image, all, at, data);
        self.within_all();
        if self.flying {
            assert forall|i: int| 0 <= i < mid.len() implies #[trigger] mid[i] == (kept + mid)[kept.len() + i] by {}
        }
        assert(held(d, mid));
        held_survives(d, image, all, kept, at, data);
        held_survives(d, image, all, mid, at, data);
        held_survives(d, image, all, sure, at, data);
    }

    /// Every extent of `ops` reads the same after a write that misses the
    /// marked bytes.
    pub(super) proof fn write_misses(d: DiskView, image: Image, ops: Seq<SpecStoredOp>, at: int, data: Seq<u8>)
        requires
            image.inv(ops, d.body),
            0 <= at,
            at + data.len() <= d.body.len(),
            forall|a: int| at <= a < at + data.len() ==> !image.marked(a),
        ensures
            forall|i: int|
                0 <= i < ops.len() ==> extent(#[trigger] ops[i]).of(d.write(at, data).body) == extent(ops[i]).of(
                    d.body,
                ),
    {
        let w = d.write(at, data);
        image.space_is_replay(ops, d.body);
        assert forall|i: int| 0 <= i < ops.len() implies extent(#[trigger] ops[i]).of(w.body) == extent(ops[i]).of(
            d.body,
        ) by {
            let e = extent(ops[i]);
            assert forall|a: int| e.addr <= a < e.addr + e.len implies w.body[a] == d.body[a] by {
                assert(image.allowed()(a));
            }
            assert(e.of(w.body) =~= e.of(d.body));
        }
    }

    /// A write below the data region that misses the committed log leaves
    /// the invariant standing and every history reading as before.
    pub(super) proof fn log_write_keeps_inv(&self, at: int, data: Seq<u8>)
        requires
            !self.failed,
            self.inv(),
            !self.flying,
            !self.waiting,
            data.len() > 0,
            0 <= at,
            at + data.len() <= self.layout.data_at,
            ({
                let log = self.layout.log_at(self.head.half);
                at + data.len() <= log || log + self.head.len <= at
            }),
        ensures
            ({
                let d = self.disk.model();
                let w = d.write(at, data);
                &&& self.inv_on(w)
                &&& w.body.len() == d.body.len()
                &&& self.image.space(w.body) == self.image.space(d.body)
                &&& resolve_all(self.kept(), w.body) == resolve_all(self.kept(), d.body)
                &&& resolve_all(self.batch(), w.body) == resolve_all(self.batch(), d.body)
                &&& resolve_all(self.queue(), w.body) == resolve_all(self.queue(), d.body)
                &&& resolve_all(self.held_ops@, w.body) == resolve_all(self.held_ops@, d.body)
            }),
    {
        let d = self.disk.model();
        let w = d.write(at, data);
        let all = self.all();
        let log_at = self.layout.log_at(self.head.half);
        let log = log_in(d.body, self.head.half, self.head.len);
        self.image.space_is_replay(all, d.body);
        assert forall|a: int| self.image.marked(a) implies d.body[a] == w.body[a] by {
            assert(self.layout.in_data(a));
        }
        self.image.ignores_unmarked(all, d.body, w.body);
        assert forall|a: int| at <= a < at + data.len() implies !self.image.marked(a) by {
            if self.image.marked(a) {
                assert(self.layout.in_data(a));
            }
        }
        Self::write_misses(d, self.image, all, at, data);
        d.held_bytes_survive_write(log_at, log, at, data);
        w.held_bytes_read_back(log_at, log);
        self.held_parts_survive(self.image, at, data);
        self.same_bytes_keep(d, w);
    }

    /// A data write to blocks that were free leaves the invariant standing
    /// and every history reading as before. `before` is the image before
    /// the blocks were taken.
    pub(super) proof fn data_write_keeps_inv(&self, before: Image, at: int, data: Seq<u8>)
        requires
            !self.failed,
            self.inv(),
            before.inv(self.all(), self.disk.model().body),
            self.image.same_vols(&before),
            before.layout() == self.layout,
            self.layout.in_data(at),
            0 <= at,
            at + data.len() <= self.disk.model().body.len(),
            data.len() > 0,
            forall|a: int| at <= a < at + data.len() ==> !before.marked(a),
        ensures
            ({
                let d = self.disk.model();
                let w = d.write(at, data);
                &&& self.inv_on(w)
                &&& self.image.space(w.body) == self.image.space(d.body)
                &&& resolve_all(self.kept(), w.body) == resolve_all(self.kept(), d.body)
                &&& resolve_all(self.batch(), w.body) == resolve_all(self.batch(), d.body)
                &&& resolve_all(self.queue(), w.body) == resolve_all(self.queue(), d.body)
            }),
    {
        let d = self.disk.model();
        let w = d.write(at, data);
        let all = self.all();
        let half = self.head.half;
        let log_at = self.layout.log_at(half);
        let log = log_in(d.body, half, self.head.len);
        before.space_is_replay(all, d.body);
        assert forall|a: int| before.marked(a) implies d.body[a] == w.body[a] by {
            assert(before.layout().in_data(a));
        }
        self.image.ignores_fresh(&before, all, d.body, w.body);
        Self::write_misses(d, before, all, at, data);
        d.held_bytes_survive_write(log_at, log, at, data);
        w.held_bytes_read_back(log_at, log);
        assert(log_in(w.body, half, self.reach()) =~= log_in(d.body, half, self.reach()));
        if let Some(late) = d.late {
            self.within_all();
            Self::clear_survives(before, all, self.tip@, d.body, late, self.layout, at, data);
            Self::clear_survives(before, all, self.wait_ops@, d.body, late, self.layout, at, data);
        }
        self.held_parts_survive(before, at, data);
        self.same_bytes_keep(d, w);
    }

    /// A caller that allows a crash to recover the durable history, alone
    /// or with the batch in flight, allows every crash from device state
    /// `w`, if the invariant holds there and the histories read the same.
    pub(super) proof fn crash_allowed(&self, w: DiskView, allowed: spec_fn(Crashed) -> bool)
        requires
            self.inv_on(w),
            resolve_all(self.kept(), w.body) == self.durable(),
            resolve_all(self.batch(), w.body) == self.flushing(),
            forall|c: Crashed|
                (recovered(c) == Some(self.durable()) || recovered(c) == Some(self.durable() + self.flushing()))
                    ==> #[trigger] allowed(c),
        ensures
            forall|c: Crashed| w.may_crash_to(c) ==> #[trigger] allowed(c),
    {
        reads_append(self.kept(), self.batch(), w.body);
        assert forall|c: Crashed| w.may_crash_to(c) implies #[trigger] allowed(c) by {
            self.crash_on(w, c);
        }
    }

    /// Every run of operations the store keeps is part of `all`.
    pub(super) proof fn within_all(&self)
        ensures
            forall|i: int| 0 <= i < self.kept().len() ==> self.all().contains(#[trigger] self.kept()[i]),
            forall|i: int| 0 <= i < self.mid@.len() ==> self.all().contains(#[trigger] self.mid@[i]),
            forall|i: int| 0 <= i < self.tip@.len() ==> self.all().contains(#[trigger] self.tip@[i]),
            forall|i: int| 0 <= i < self.held_ops@.len() ==> self.all().contains(#[trigger] self.held_ops@[i]),
            forall|i: int| 0 <= i < self.wait_ops@.len() ==> self.all().contains(#[trigger] self.wait_ops@[i]),
            forall|i: int| 0 <= i < self.pend_ops@.len() ==> self.all().contains(#[trigger] self.pend_ops@[i]),
            forall|i: int| 0 <= i < self.batch().len() ==> self.all().contains(#[trigger] self.batch()[i]),
            forall|i: int| 0 <= i < self.queue().len() ==> self.all().contains(#[trigger] self.queue()[i]),
    {
        let all = self.all();
        let (k, m, t) = (self.kept().len() as int, self.mid@.len() as int, self.tip@.len() as int);
        let h = self.held_ops@.len() as int;
        assert forall|i: int| 0 <= i < k implies all.contains(#[trigger] self.kept()[i]) by {
            assert(all[i] == self.kept()[i]);
        }
        assert forall|i: int| 0 <= i < m implies all.contains(#[trigger] self.mid@[i]) by {
            assert(all[k + i] == self.mid@[i]);
        }
        assert forall|i: int| 0 <= i < t implies all.contains(#[trigger] self.tip@[i]) by {
            assert(all[k + m + i] == self.tip@[i]);
        }
        assert forall|i: int| 0 <= i < h implies all.contains(#[trigger] self.held_ops@[i]) by {
            assert(all[k + m + t + i] == self.held_ops@[i]);
        }
        assert forall|i: int| 0 <= i < self.wait_ops@.len() implies all.contains(#[trigger] self.wait_ops@[i]) by {
            assert(all[k + m + t + h + i] == self.wait_ops@[i]);
        }
        let w = self.wait_ops@.len() as int;
        assert forall|i: int| 0 <= i < self.pend_ops@.len() implies all.contains(#[trigger] self.pend_ops@[i]) by {
            assert(all[k + m + t + h + w + i] == self.pend_ops@[i]);
        }
        assert forall|i: int| 0 <= i < self.batch().len() implies all.contains(#[trigger] self.batch()[i]) by {
            assert(all[k + i] == self.batch()[i]);
        }
        assert forall|i: int| 0 <= i < self.queue().len() implies all.contains(#[trigger] self.queue()[i]) by {
            assert(all[k + m + t + i] == self.queue()[i]);
        }
    }

    /// A flush that covers the data of `part` still does after a write to
    /// data blocks `image` has not marked.
    pub(super) proof fn clear_survives(
        image: Image,
        all: Seq<SpecStoredOp>,
        part: Seq<SpecStoredOp>,
        body: Seq<u8>,
        late: Set<int>,
        layout: Layout,
        at: int,
        data: Seq<u8>,
    )
        requires
            image.inv(all, body),
            Self::clear(late, layout, part),
            forall|i: int| 0 <= i < part.len() ==> all.contains(#[trigger] part[i]),
            layout.data_at <= at,
            forall|a: int| at <= a < at + data.len() ==> !image.marked(a),
        ensures
            Self::clear(late.union(set_int_range(at, at + data.len())), layout, part),
    {
        let run = set_int_range(at, at + data.len());
        range_set_properties::<int>(at, at + data.len());
        image.space_is_replay(all, body);
        assert forall|i: int| 0 <= i < part.len() implies late.union(run).disjoint(
            set_int_range(extent(#[trigger] part[i]).addr as int, extent(part[i]).addr + extent(part[i]).len),
        ) by {
            let e = extent(part[i]);
            let j = choose|j: int| 0 <= j < all.len() && all[j] == part[i];
            range_set_properties::<int>(e.addr as int, e.addr + e.len);
            assert(covered(all[j], image.allowed()));
            assert forall|a: int| e.addr <= a < e.addr + e.len implies !run.contains(a) by {
                assert(image.allowed()(a));
            }
        }
    }


    /// After a sync, every extent the image's history refers to is held.
    pub(super) proof fn sync_holds_all(d: DiskView, image: Image, ops: Seq<SpecStoredOp>)
        requires
            image.inv(ops, d.body),
        ensures
            held(d.sync(), ops),
    {
        image.space_is_replay(ops, d.body);
        assert forall|i: int| 0 <= i < ops.len() && extent(#[trigger] ops[i]).len > 0 implies d.sync().holds(
            extent(ops[i]).addr as int,
            extent(ops[i]).of(d.body),
        ) by {
            d.synced_bytes_are_held(extent(ops[i]).addr as int, extent(ops[i]).len as int);
        }
    }
}

} // verus!
