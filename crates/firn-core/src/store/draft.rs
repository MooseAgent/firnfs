//! a shorter log, built beside the store while requests go on: volumes
//! as they are now, restated away from the store; what changed since,
//! after it; then one head names both

use super::checkpoint::restate;
#[cfg(verus_keep_ghost)]
use super::crash::*;
use super::error::StoreError;
use super::image::Image;
use super::layout::Layout;
use super::marks::Marks;
use super::recover::decode;
#[cfg(verus_keep_ghost)]
use super::recovered::*;
use super::store::*;
use crate::arc::shared;
#[cfg(verus_keep_ghost)]
use crate::disk::DiskView;
use crate::disk::{Crashed, Disk};
use crate::hash::Hasher;
#[cfg(verus_keep_ghost)]
use crate::model::{replay, replay_goes_on, SpecOp};
#[cfg(verus_keep_ghost)]
use crate::stored::resolve_all;
use crate::stored::SpecStoredOp;
use crate::tree::Volumes;
#[cfg(verus_keep_ghost)]
use crate::wire::{all_encodable, dec_log_inverts_enc, enc_log, enc_log_concat, enc_op, encodable};
use std::sync::Arc;
use vstd::prelude::*;
use vstd::slice::slice_subrange;

verus! {

/// bytes of a new log written in one step. requests wait for a step
pub const PARK_STEP: usize = 0x4_0000;

/// a store when a draft began
#[allow(dead_code)]
pub ghost struct Past {
    pub body: Seq<u8>,
    pub image: Image,
    pub ops: Seq<SpecStoredOp>,
}

/// store and draft hold one each: same allocation, same past
pub struct Start {
    #[allow(dead_code)]
    past: Ghost<Past>,
}

impl Start {
    pub closed spec fn past(&self) -> Past {
        self.past@
    }
}

/// what the store keeps of a draft being built
pub struct Awaited {
    pub(super) start: Arc<Start>,
    /// changes since, encoded
    pub(super) delta: Vec<u8>,
    #[allow(dead_code)]
    pub(super) delta_ops: Ghost<Seq<SpecStoredOp>>,
    /// draft's log, and how much of it the half not in use has
    pub(super) log: Option<Arc<Vec<u8>>>,
    pub(super) parked: u64,
}

/// volumes to restate, and the blocks they may name
pub struct Plan {
    start: Arc<Start>,
    layout: Layout,
    vols: Volumes,
    marks: Marks,
}

pub struct Draft {
    start: Arc<Start>,
    image: Image,
    log: Arc<Vec<u8>>,
    /// the log before it last grew: some of it may be parked
    front: Option<Arc<Vec<u8>>>,
    hash: Hasher,
    #[allow(dead_code)]
    ops: Ghost<Seq<SpecStoredOp>>,
}

/// a draft, and what it missed until a later start
pub struct Behind {
    draft: Draft,
    delta: Vec<u8>,
    #[allow(dead_code)]
    since: Ghost<Seq<SpecStoredOp>>,
    start: Arc<Start>,
    marks: Marks,
}

impl Plan {
    pub closed spec fn inv(&self) -> bool {
        let p = self.start.past();
        &&& p.image.inv(p.ops, p.body)
        &&& p.image.layout() == self.layout
        &&& self.vols.inv(p.body)
        &&& self.vols.space(p.body) == p.image.space(p.body)
        &&& self.marks.inv()
        &&& forall|a: int| #[trigger] self.marks.marked(a) ==> p.image.marked(a)
    }

    /// long: about 2 us for each file. needs no store
    pub fn build(self) -> (draft: Result<Draft, StoreError>)
        requires
            self.inv(),
        ensures
            draft matches Ok(draft) ==> draft.inv(),
    {
        let ghost p = self.start.past();
        proof {
            p.image.space_is_replay(p.ops, p.body);
        }
        let (image, log, Ghost(ops)) = restate(&self.vols, self.layout, Ghost(p.body))?;
        if !image.marks_within(&self.marks, Ghost(ops), Ghost(p.body)) {
            return Err(StoreError::BadPlan);
        }
        let mut hash = Hasher::new();
        hash.feed(log.as_slice());
        assert(hash.fed() =~= log@);
        Ok(Draft { start: self.start, image, log: Arc::new(log), front: None, hash, ops: Ghost(ops) })
    }
}

impl Draft {
    pub closed spec fn inv(&self) -> bool {
        let p = self.start.past();
        &&& p.image.inv(p.ops, p.body)
        &&& self.image.inv(self.ops@, p.body)
        &&& self.image.space(p.body) == p.image.space(p.body)
        &&& self.image.layout() == p.image.layout()
        &&& forall|a: int| #[trigger] self.image.marked(a) ==> p.image.marked(a)
        &&& self.log@ == enc_log(self.ops@)
        &&& all_encodable(self.ops@)
        &&& self.log@.len() <= p.image.layout().room
        &&& self.hash.fed() == self.log@
        &&& self.front matches Some(front) ==> front@.len() <= self.log@.len() && forall|k: int|
            0 <= k < front@.len() ==> #[trigger] front@[k] == self.log@[k]
    }

    /// with the changes `delta`, that a store in `body` had after `past`
    fn caught_up(
        self,
        delta: &[u8],
        Ghost(since): Ghost<Seq<SpecStoredOp>>,
        Ghost(all): Ghost<Seq<SpecStoredOp>>,
        Ghost(body): Ghost<Seq<u8>>,
    ) -> (out: Result<(Image, Hasher, Ghost<Seq<SpecStoredOp>>), StoreError>)
        requires
            self.inv(),
            all == self.start.past().ops + since,
            delta@ == enc_log(since),
            all_encodable(since),
            body.len() == self.start.past().body.len(),
            forall|a: int| #[trigger] self.start.past().image.marked(a) ==> body[a] == self.start.past().body[a],
        ensures
            match out {
                Ok((image, hash, ops)) => {
                    &&& image.inv(ops@, body)
                    &&& image.layout() == self.start.past().image.layout()
                    &&& Some(image.space(body)) == replay(resolve_all(all, body))
                    &&& self.log@ + delta@ == enc_log(ops@)
                    &&& hash.fed() == enc_log(ops@)
                    &&& all_encodable(ops@)
                },
                Err(e) => e == StoreError::BadPlan,
            },
    {
        let ghost p = self.start.past();
        let ghost short = self.ops@;
        let ghost log = self.log@;
        let ghost layout = self.image.layout();
        proof {
            p.image.space_is_replay(p.ops, p.body);
            p.image.ignores_unmarked(p.ops, p.body, body);
            p.image.space_is_replay(p.ops, body);
            self.image.ignores_unmarked(short, p.body, body);
            self.image.space_is_replay(short, body);
            dec_log_inverts_enc(since);
        }
        let Some((steps, Ghost(shown))) = decode(delta) else {
            return Err(StoreError::BadPlan);
        };
        let mut image = self.image;
        let mut k: usize = 0;
        assert(short + since.take(0) =~= short);
        while k < steps.len()
            invariant
                k <= steps@.len() == since.len(),
                forall|i: int| 0 <= i < steps@.len() ==> (#[trigger] steps@[i])@ == since[i],
                image.inv(short + since.take(k as int), body),
                image.layout() == layout,
            decreases steps.len() - k,
        {
            if image.absorb(&steps[k], Ghost(short + since.take(k as int)), Ghost(body)).is_err() {
                return Err(StoreError::BadPlan);
            }
            assert((short + since.take(k as int)).push(since[k as int]) =~= short + since.take(k + 1));
            k += 1;
        }
        let mut hash = self.hash;
        hash.feed(delta);
        let ghost ops = short + since;
        proof {
            assert(since.take(k as int) =~= since);
            image.space_is_replay(ops, body);
            reads_append(short, since, body);
            reads_append(p.ops, since, body);
            replay_goes_on(resolve_all(short, body), resolve_all(p.ops, body), resolve_all(since, body));
            enc_log_concat(short, since);
            assert(hash.fed() =~= log + delta@);
        }
        Ok((image, hash, Ghost(ops)))
    }
}

impl Behind {
    pub closed spec fn inv(&self) -> bool {
        let (p, now) = (self.draft.start.past(), self.start.past());
        &&& self.draft.inv()
        &&& now.image.inv(now.ops, now.body)
        &&& now.image.layout() == p.image.layout()
        &&& now.ops == p.ops + self.since@
        &&& self.delta@ == enc_log(self.since@)
        &&& all_encodable(self.since@)
        &&& now.body.len() == p.body.len()
        &&& forall|a: int| #[trigger] p.image.marked(a) ==> now.body[a] == p.body[a]
        &&& self.marks.inv()
        &&& forall|a: int| #[trigger] self.marks.marked(a) ==> now.image.marked(a)
    }

    /// about 2 us for each change. needs no store
    pub fn catch_up(self) -> (draft: Result<Draft, StoreError>)
        requires
            self.inv(),
        ensures
            draft matches Ok(draft) ==> draft.inv(),
    {
        let ghost now = self.start.past();
        let front = self.draft.log.clone();
        let (image, hash, Ghost(ops)) = self.draft.caught_up(
            self.delta.as_slice(),
            Ghost(self.since@),
            Ghost(now.ops),
            Ghost(now.body),
        )?;
        proof {
            now.image.space_is_replay(now.ops, now.body);
        }
        if !image.marks_within(&self.marks, Ghost(ops), Ghost(now.body)) {
            return Err(StoreError::BadPlan);
        }
        if front.len() as u64 > image.room() || self.delta.len() as u64 > image.room() - front.len() as u64 {
            return Err(StoreError::LogFull);
        }
        let mut log: Vec<u8> = Vec::with_capacity(front.len() + self.delta.len());
        log.extend_from_slice(front.as_slice());
        log.extend_from_slice(self.delta.as_slice());
        assert(log@ =~= front@ + self.delta@);
        Ok(Draft { start: self.start, image, log: Arc::new(log), front: Some(front), hash, ops: Ghost(ops) })
    }
}

/// what a draft rests on is as it was, and `delta` is what came since
#[verifier::opaque]
pub(super) open spec fn rests(
    draft: Option<Awaited>,
    layout: Layout,
    half: u64,
    image: Image,
    all: Seq<SpecStoredOp>,
    d: DiskView,
) -> bool {
    draft matches Some(t) ==> {
        let p = t.start.past();
        let spare = layout.log_at((1 - half) as u64);
        &&& p.image.inv(p.ops, p.body)
        &&& p.image.layout() == layout
        &&& p.body.len() == d.body.len()
        &&& forall|a: int| #[trigger] p.image.marked(a) ==> image.marked(a) && d.body[a] == p.body[a]
        &&& all == p.ops + t.delta_ops@
        &&& t.delta@ == enc_log(t.delta_ops@)
        &&& all_encodable(t.delta_ops@)
        &&& match t.log {
            Some(log) => {
                &&& t.parked <= log@.len() <= layout.room
                &&& forall|k: int| 0 <= k < t.parked ==> #[trigger] d.body[spare + k] == log@[k]
            },
            None => t.parked == 0,
        }
    }
}

impl<D: Disk> Store<D> {
    pub(super) open spec fn spare_at(&self) -> int {
        self.layout.log_at((1 - self.head.half) as u64)
    }

    pub(super) open spec fn drafting(&self, d: DiskView) -> bool {
        rests(self.draft, self.layout, self.head.half, self.image, self.all(), d)
    }

    /// nothing of that moved
    pub(super) proof fn still_drafting(&self, old: &Self, was: DiskView, now: DiskView)
        requires
            old.drafting(was),
            self.draft == old.draft,
            self.layout == old.layout,
            self.head.half == old.head.half,
            self.all() == old.all(),
            now.body.len() == was.body.len(),
            forall|a: int| #[trigger]
                old.image.marked(a) ==> self.image.marked(a) && now.body[a] == was.body[a],
            forall|a: int| old.spare_at() <= a < old.spare_at() + old.layout.room ==> now.body[a] == was.body[a],
        ensures
            self.drafting(now),
    {
        reveal(rests);
        if let Some(t) = self.draft {
            let p = t.start.past();
            assert forall|a: int| #[trigger] p.image.marked(a) implies self.image.marked(a) && now.body[a] == p.body[a] by {
                assert(old.image.marked(a));
            }
        }
    }

    /// `data` went to blocks nothing named
    pub(super) proof fn fresh_write_keeps_draft(&self, old: &Self, at: int, data: Seq<u8>)
        requires
            old.inv(),
            !old.failed,
            self.draft == old.draft,
            self.layout == old.layout,
            self.head == old.head,
            self.all() == old.all(),
            self.image.extends(&old.image),
            self.layout.in_data(at),
            at + data.len() <= old.device().body.len(),
            forall|a: int| at <= a < at + data.len() ==> !old.image.marked(a),
        ensures
            self.drafting(old.device().write(at, data)),
    {
        let was = old.device();
        let now = was.write(at, data);
        old.image.space_is_replay(old.all(), was.body);
        assert forall|a: int| #[trigger] old.image.marked(a) implies self.image.marked(a) && now.body[a] == was.body[a] by {
            assert(old.image.layout().in_data(a));
        }
        self.still_drafting(old, was, now);
    }

    /// `data` went to the log in use, past its end
    pub(super) proof fn log_write_keeps_draft(&self, old: &Self, at: int, data: Seq<u8>)
        requires
            old.inv(),
            !old.failed,
            self.draft == old.draft,
            self.layout == old.layout,
            self.head == old.head,
            self.all() == old.all(),
            self.image == old.image,
            self.device() == old.device().write(at, data),
            ({
                let log = self.layout.log_at(self.head.half);
                &&& log <= at
                &&& at + data.len() <= log + self.layout.room
            }),
        ensures
            self.drafting(self.device()),
    {
        let (was, now) = (old.device(), self.device());
        old.image.space_is_replay(old.all(), was.body);
        assert forall|a: int| #[trigger] old.image.marked(a) implies self.image.marked(a) && now.body[a] == was.body[a] by {
            assert(old.image.layout().in_data(a));
        }
        self.still_drafting(old, was, now);
    }

    /// one more change came
    pub(super) proof fn draft_misses(&self, old: &Self, op: SpecStoredOp, d: DiskView)
        requires
            old.drafting(d),
            self.layout == old.layout,
            self.head.half == old.head.half,
            self.all() == old.all().push(op),
            encodable(op),
            forall|a: int| #[trigger] old.image.marked(a) ==> self.image.marked(a),
            match (old.draft, self.draft) {
                (Some(was), Some(now)) => {
                    &&& now.start == was.start
                    &&& now.log == was.log
                    &&& now.parked == was.parked
                    &&& now.delta@ == was.delta@ + enc_op(op)
                    &&& now.delta_ops@ == was.delta_ops@.push(op)
                },
                (None, None) => true,
                _ => false,
            },
        ensures
            self.drafting(d),
    {
        reveal(rests);
        if self.draft is Some {
            let (had, has) = (old.draft->0.delta_ops@, self.draft->0.delta_ops@);
            assert(has.drop_last() =~= had);
            assert(self.all() =~= self.draft->0.start.past().ops + has);
        }
    }

    /// from here on the store notes what a draft misses
    pub fn plan(&mut self) -> (plan: Option<Plan>)
        requires
            old(self).inv(),
        ensures
            final(self).inv(),
            final(self).failed() == old(self).failed(),
            final(self)@ == old(self)@,
            final(self).durable() == old(self).durable(),
            final(self).flushing() == old(self).flushing(),
            final(self).pending() == old(self).pending(),
            plan matches Some(plan) ==> plan.inv(),
    {
        if self.failed {
            return None;
        }
        let ghost (body, ops) = (self.disk.model().body, self.all());
        let ghost past = Past { body, image: self.image, ops };
        let start = Arc::new(Start { past: Ghost(past) });
        let (vols, marks) = self.image.copies(Ghost(ops), Ghost(body));
        self.draft = Some(
            Awaited {
                start: start.clone(),
                delta: Vec::new(),
                delta_ops: Ghost(Seq::empty()),
                log: None,
                parked: 0,
            },
        );
        proof {
            reveal(rests);
            assert(self.all() == ops);
            assert(ops + Seq::<SpecStoredOp>::empty() =~= ops);
            assert(enc_log(Seq::<SpecStoredOp>::empty()) =~= Seq::<u8>::empty());
            assert(self.inv_on(self.disk.model()));
        }
        Some(Plan { start, layout: self.layout, vols, marks })
    }

    /// bytes of changes a draft does not have
    pub fn missed(&self) -> usize {
        match &self.draft {
            Some(draft) => draft.delta.len(),
            None => 0,
        }
    }

    proof fn parts_at_rest(&self)
        requires
            self.inv(),
            !self.failed,
        ensures
            self.drafting(self.device()),
            self.layout == Layout::of(self.device().body.len()),
            0 <= self.spare_at(),
            self.spare_at() + self.layout.room <= self.layout.data_at <= self.device().body.len(),
            replay(resolve_all(self.all(), self.device().body)) == Some(self@),
    {
        self.image.space_is_replay(self.all(), self.device().body);
    }

    fn take_draft(&mut self) -> (t: Option<Awaited>)
        requires
            old(self).inv(),
            !old(self).failed,
        ensures
            final(self).inv(),
            *final(self) == (Store { draft: None, ..*old(self) }),
            t == old(self).draft,
    {
        let mut awaited = None;
        core::mem::swap(&mut self.draft, &mut awaited);
        proof {
            self.no_draft_rests(self.disk.model());
        }
        awaited
    }

    fn keep_draft(&mut self, t: Awaited)
        requires
            old(self).inv(),
            !old(self).failed,
            rests(Some(t), old(self).layout, old(self).head.half, old(self).image, old(self).all(), old(self).device()),
        ensures
            final(self).inv(),
            *final(self) == (Store { draft: Some(t), ..*old(self) }),
    {
        self.draft = Some(t);
    }

    /// next piece of the draft's log into the half not in use. false:
    /// all there. a flush is out: does nothing
    pub fn park(&mut self, draft: &Draft) -> (more: Result<bool, StoreError>)
        requires
            old(self).inv(),
            draft.inv(),
        ensures
            final(self).inv(),
            more is Ok ==> {
                &&& !final(self).failed()
                &&& final(self).keeps(old(self))
                &&& final(self)@ == old(self)@
                &&& final(self).idle() == old(self).idle()
                &&& final(self).durable() == old(self).durable()
                &&& final(self).flushing() == old(self).flushing()
                &&& final(self).pending() == old(self).pending()
            },
    {
        if self.failed {
            return Err(StoreError::Io);
        }
        if self.flying || self.waiting {
            return Ok(true);
        }
        let ghost before = *self;
        let Some(mut t) = self.take_draft() else {
            return Err(StoreError::Overtaken);
        };
        if !shared(&t.start, &draft.start) {
            return Err(StoreError::Overtaken);
        }
        let ours = match (&t.log, &draft.front) {
            (Some(log), Some(front)) => shared(log, &draft.log) || shared(log, front),
            (Some(log), None) => shared(log, &draft.log),
            _ => false,
        };
        let at = if ours && t.parked <= draft.log.len() as u64 {
            t.parked as usize
        } else {
            0
        };
        let left = draft.log.len() - at;
        let step = if left < PARK_STEP {
            left
        } else {
            PARK_STEP
        };
        let piece = slice_subrange(draft.log.as_slice(), at, at + step);
        proof {
            Self::same_past(before.draft, before.layout, before.head.half, before.image, before.all(), before.device(), *draft);
        }
        let ghost taken = *self;
        self.lay_beside(piece, at as u64, Ghost(|c: Crashed| recovered(c) == Some(before.durable())))?;
        let ghost was = t;
        t.log = Some(draft.log.clone());
        t.parked = (at + step) as u64;
        proof {
            assert(taken.spare_at() == before.spare_at() && taken.device() == before.device());
            assert forall|a: int| #[trigger] before.named(a) implies self.named(a) && self.device().body[a]
                == before.device().body[a] by {
                assert(taken.named(a));
            }
            self.parked_more(&before, was, draft.log, at as int, piece@);
        }
        self.keep_draft(t);
        Ok(at + step < draft.log.len())
    }

    /// `bytes` into the half not in use, `from` its start. no head
    /// names them
    pub(super) fn lay_beside(&mut self, bytes: &[u8], from: u64, Ghost(allowed): Ghost<spec_fn(Crashed) -> bool>) -> (done:
        Result<(), StoreError>)
        requires
            old(self).inv(),
            !old(self).failed,
            old(self).idle(),
            old(self).draft is None,
            from + bytes@.len() <= old(self).layout.room,
            forall|c: Crashed| recovered(c) == Some(old(self).durable()) ==> #[trigger] allowed(c),
        ensures
            final(self).inv(),
            match done {
                Ok(()) => {
                    let (was, now) = (old(self).device(), final(self).device());
                    let at = old(self).spare_at();
                    &&& !final(self).failed
                    &&& final(self).idle()
                    &&& final(self).draft is None
                    &&& final(self).image == old(self).image
                    &&& final(self).head == old(self).head
                    &&& final(self).layout == old(self).layout
                    &&& final(self).all() == old(self).all()
                    &&& final(self).keeps(old(self))
                    &&& final(self)@ == old(self)@
                    &&& final(self).durable() == old(self).durable()
                    &&& final(self).flushing() == old(self).flushing()
                    &&& final(self).pending() == old(self).pending()
                    &&& now.body.len() == was.body.len()
                    &&& forall|a: int| old(self).layout.data_at <= a < was.body.len() ==> #[trigger] now.body[a] == was.body[a]
                    &&& forall|k: int| 0 <= k < from ==> #[trigger] now.body[at + k] == was.body[at + k]
                    &&& forall|k: int| 0 <= k < bytes@.len() ==> #[trigger] now.body[at + from + k] == bytes@[k]
                },
                Err(_) => final(self).failed && final(self).keeps(old(self)) && final(self)@ == old(self)@,
            },
    {
        // the copy of the log in use goes
        self.twinned = 0;
        self.twin = Hasher::new();
        proof {
            self.no_draft_rests(self.disk.model());
        }
        if bytes.is_empty() {
            return Ok(());
        }
        let to = self.log_at(1 - self.head.half) + from;
        let ghost before = *self;
        let ghost written = self.disk.model().write(to as int, bytes@);
        proof {
            self.log_write_keeps_inv(to as int, bytes@);
            assert(self.batch() =~= Seq::<SpecStoredOp>::empty());
            assert(self.flushing() =~= Seq::<SpecOp>::empty());
            assert(self.durable() + self.flushing() =~= self.durable());
            self.crash_allowed(written, allowed);
        }
        if self.disk.write(to, bytes, Ghost(allowed)).is_err() {
            self.failed = true;
            proof {
                self.log_write_failed(&before, to as int, bytes@.len());
                assert(forall|a: int| #[trigger] old(self).named(a) ==> before.named(a));
            }
            return Err(StoreError::Io);
        }
        self.loose = true;
        proof {
            self.log_write_keeps(old(self), to as int, bytes@);
            self.no_draft_rests(self.disk.model());
            let (was, now) = (before.device().body, self.device().body);
            let at = self.spare_at();
            assert forall|k: int| 0 <= k < from implies #[trigger] now[at + k] == was[at + k] by {}
            assert forall|k: int| 0 <= k < bytes@.len() implies #[trigger] now[at + from + k] == bytes@[k] by {}
        }
        Ok(())
    }

    /// what a store and a draft with one start know of each other
    proof fn same_past(
        awaited: Option<Awaited>,
        layout: Layout,
        half: u64,
        image: Image,
        all: Seq<SpecStoredOp>,
        d: DiskView,
        draft: Draft,
    )
        requires
            rests(awaited, layout, half, image, all, d),
            draft.inv(),
            awaited matches Some(t) && *t.start == *draft.start,
        ensures
            ({
                let (t, p) = (awaited->0, draft.start.past());
                &&& p.image.layout() == layout
                &&& p.body.len() == d.body.len()
                &&& draft.log@.len() <= layout.room
                &&& all == p.ops + t.delta_ops@
                &&& t.delta@ == enc_log(t.delta_ops@)
                &&& all_encodable(t.delta_ops@)
                &&& forall|a: int| #[trigger] p.image.marked(a) ==> image.marked(a) && d.body[a] == p.body[a]
                &&& t.log matches Some(log) ==> t.parked <= log@.len()
                &&& (t.log is Some && *t.log->0 == *draft.log) ==> forall|k: int|
                    0 <= k < t.parked ==> #[trigger] d.body[layout.log_at((1 - half) as u64) + k] == draft.log@[k]
            }),
    {
        reveal(rests);
    }

    pub(super) proof fn no_draft_rests(&self, d: DiskView)
        ensures
            self.draft is None ==> self.drafting(d),
    {
        reveal(rests);
    }

    proof fn parked_more(&self, old: &Self, was: Awaited, log: Arc<Vec<u8>>, at: int, piece: Seq<u8>)
        requires
            old.inv(),
            !old.failed,
            old.draft == Some(was),
            self.image == old.image,
            self.layout == old.layout,
            self.head == old.head,
            self.all() == old.all(),
            self.device().body.len() == old.device().body.len(),
            self.keeps(old),
            0 <= at,
            at + piece.len() <= log@.len() <= self.layout.room,
            piece == log@.subrange(at, at + piece.len()),
            at == 0 || (was.log matches Some(l) && at == was.parked && forall|k: int|
                0 <= k < at ==> #[trigger] l@[k] == log@[k]),
            forall|k: int| 0 <= k < at ==> #[trigger] self.device().body[old.spare_at() + k] == old.device().body[old.spare_at() + k],
            forall|k: int| 0 <= k < piece.len() ==> #[trigger] self.device().body[old.spare_at() + at + k] == piece[k],
        ensures
            ({
                let t = Awaited { log: Some(log), parked: (at + piece.len()) as u64, ..was };
                rests(Some(t), self.layout, self.head.half, self.image, self.all(), self.device())
            }),
    {
        reveal(rests);
        let (then, now) = (old.device(), self.device());
        let p = was.start.past();
        assert forall|a: int| #[trigger] p.image.marked(a) implies self.image.marked(a) && now.body[a] == p.body[a] by {
            assert(old.image.marked(a) && then.body[a] == p.body[a]);
            assert(old.named(a));
        }
        let spare = self.layout.log_at((1 - self.head.half) as u64);
        assert(spare == old.spare_at());
        assert forall|k: int| 0 <= k < at + piece.len() implies #[trigger] now.body[spare + k] == log@[k] by {
            if k >= at {
                assert(now.body[old.spare_at() + at + (k - at)] == piece[k - at]);
            } else {
                assert(now.body[old.spare_at() + k] == then.body[old.spare_at() + k]);
                assert(then.body[old.spare_at() + k] == was.log->0@[k]);
            }
        }
        let t = Awaited { log: Some(log), parked: (at + piece.len()) as u64, ..was };
        assert(t.parked == at + piece.len());
        assert(self.all() == p.ops + t.delta_ops@);
    }

    /// what the draft missed so far, to be added to it away from the
    /// store. from here on the store notes what comes after that
    pub fn advance(&mut self, draft: Draft) -> (behind: Result<Behind, StoreError>)
        requires
            old(self).inv(),
            draft.inv(),
        ensures
            final(self).inv(),
            final(self).failed() == old(self).failed(),
            final(self)@ == old(self)@,
            final(self).durable() == old(self).durable(),
            final(self).flushing() == old(self).flushing(),
            final(self).pending() == old(self).pending(),
            final(self).keeps(old(self)),
            behind matches Ok(behind) ==> behind.inv(),
    {
        if self.failed {
            return Err(StoreError::Io);
        }
        let ghost before = *self;
        proof {
            self.parts_at_rest();
        }
        let Some(t) = self.take_draft() else {
            return Err(StoreError::Overtaken);
        };
        if !shared(&t.start, &draft.start) {
            return Err(StoreError::Overtaken);
        }
        let ghost (body, ops) = (self.disk.model().body, self.all());
        let start = Arc::new(Start { past: Ghost(Past { body, image: self.image, ops }) });
        let (_, marks) = self.image.copies(Ghost(ops), Ghost(body));
        proof {
            Self::same_past(before.draft, before.layout, before.head.half, before.image, before.all(), before.device(), draft);
        }
        let next = Awaited {
            start: start.clone(),
            delta: Vec::new(),
            delta_ops: Ghost(Seq::empty()),
            log: t.log,
            parked: t.parked,
        };
        proof {
            reveal(rests);
            assert(ops + Seq::<SpecStoredOp>::empty() =~= ops);
            assert(enc_log(Seq::<SpecStoredOp>::empty()) =~= Seq::<u8>::empty());
        }
        self.keep_draft(next);
        Ok(Behind { draft, delta: t.delta, since: t.delta_ops, start, marks })
    }

    /// the draft's log and what came since become the log. the volumes
    /// it replaces are the caller's to drop. Overtaken: another
    /// checkpoint came first, or the log is not all there
    pub fn adopt(&mut self, draft: Draft) -> (done: Result<Image, StoreError>)
        requires
            old(self).inv(),
            draft.inv(),
        ensures
            final(self).inv(),
            done is Ok ==> !final(self).failed() && replay(final(self).durable()) == Some(final(self)@)
                && final(self).pending() == Seq::<SpecOp>::empty(),
            final(self)@ == old(self)@,
            final(self).leaves(old(self)),
    {
        let ghost (durable, flushing, now) = (self.durable(), self.flushing(), self@);
        self.adopt_within(
            draft,
            Ghost(
                |c: Crashed|
                    recovered(c) == Some(durable) || recovered(c) == Some(durable + flushing) || (recovered(
                        c,
                    ) matches Some(history) && replay(history) == Some(now)),
            ),
        )
    }

    fn adopt_within(&mut self, draft: Draft, Ghost(allowed): Ghost<spec_fn(Crashed) -> bool>) -> (done: Result<
        Image,
        StoreError,
    >)
        requires
            old(self).inv(),
            draft.inv(),
            forall|c: Crashed|
                (recovered(c) == Some(old(self).durable()) || recovered(c) == Some(
                    old(self).durable() + old(self).flushing(),
                ) || (recovered(c) matches Some(history) && replay(history) == Some(old(self)@)))
                    ==> #[trigger] allowed(c),
        ensures
            final(self).inv(),
            done is Ok ==> {
                &&& !final(self).failed()
                &&& final(self)@ == old(self)@
                &&& replay(final(self).durable()) == Some(final(self)@)
                &&& final(self).pending() == Seq::<SpecOp>::empty()
            },
            final(self)@ == old(self)@,
            final(self).leaves(old(self)),
    {
        if self.drain().is_err() {
            return Err(StoreError::Io);
        }
        self.adopt_at_rest(draft, Ghost(allowed))
    }

    fn adopt_at_rest(&mut self, draft: Draft, Ghost(allowed): Ghost<spec_fn(Crashed) -> bool>) -> (done: Result<
        Image,
        StoreError,
    >)
        requires
            old(self).inv(),
            !old(self).failed,
            old(self).idle(),
            draft.inv(),
            forall|c: Crashed|
                (recovered(c) == Some(old(self).durable()) || (recovered(c) matches Some(history)
                    && replay(history) == Some(old(self)@))) ==> #[trigger] allowed(c),
        ensures
            final(self).inv(),
            done is Ok ==> {
                &&& !final(self).failed()
                &&& final(self)@ == old(self)@
                &&& replay(final(self).durable()) == Some(final(self)@)
                &&& final(self).pending() == Seq::<SpecOp>::empty()
            },
            final(self)@ == old(self)@,
            final(self).leaves(old(self)),
    {
        hide(Store::inv);
        let ghost rested = *self;
        proof {
            self.parts_at_rest();
        }
        let Some(t) = self.take_draft() else {
            return Err(StoreError::Overtaken);
        };
        let whole = match &t.log {
            Some(log) => shared(log, &draft.log) && t.parked == log.len() as u64,
            None => false,
        };
        if !shared(&t.start, &draft.start) || !whole {
            return Err(StoreError::Overtaken);
        }
        let ghost (body, all, first) = (self.disk.model().body, self.all(), draft.log@);
        proof {
            assert(all == rested.all());
            assert(forall|a: int| #[trigger] rested.named(a) ==> self.named(a));
            Self::same_past(rested.draft, self.layout, self.head.half, self.image, all, self.disk.model(), draft);
        }
        let parked = draft.log.len() as u64;
        if t.delta.len() as u64 > self.layout.room - parked {
            return Err(StoreError::LogFull);
        }
        if self.head.seq >= u64::MAX - 1 {
            return Err(StoreError::LogFull);
        }
        let (image, hash, Ghost(ops)) = draft.caught_up(
            t.delta.as_slice(),
            Ghost(t.delta_ops@),
            Ghost(all),
            Ghost(body),
        )?;
        proof {
            let at = self.layout.log_at((1 - self.head.half) as u64);
            let there = log_in(body, (1 - self.head.half) as u64, parked);
            assert(there.len() == parked);
            assert forall|k: int| 0 <= k < parked implies there[k] == first[k] by {
                assert(body[at + k] == first[k]);
            }
            assert(there =~= first);
        }
        self.finish_beside(image, t.delta.as_slice(), parked, hash, Ghost(first), Ghost(ops), Ghost(allowed))
    }

    /// `delta` after the log in the half not in use, and the head there
    pub(super) fn finish_beside(
        &mut self,
        image: Image,
        delta: &[u8],
        parked: u64,
        hash: Hasher,
        Ghost(first): Ghost<Seq<u8>>,
        Ghost(ops): Ghost<Seq<SpecStoredOp>>,
        Ghost(allowed): Ghost<spec_fn(Crashed) -> bool>,
    ) -> (done: Result<Image, StoreError>)
        requires
            old(self).inv(),
            !old(self).failed,
            old(self).idle(),
            old(self).draft is None,
            old(self).head.seq < u64::MAX - 1,
            image.inv(ops, old(self).device().body),
            image.layout() == old(self).layout,
            image.space(old(self).device().body) == old(self)@,
            first == log_in(old(self).device().body, (1 - old(self).head.half) as u64, parked),
            parked + delta@.len() <= old(self).layout.room,
            first + delta@ == enc_log(ops),
            hash.fed() == enc_log(ops),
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
        let ghost was = self.device().body;
        if self.fill(delta, parked, Ghost(image), Ghost(ops), Ghost(allowed)).is_err() {
            return Err(StoreError::Io);
        }
        let len = parked + delta.len() as u64;
        proof {
            let now = self.device().body;
            let other = (1 - self.head.half) as u64;
            let at = old(self).spare_at();
            assert(at == self.spare_at());
            assert(first.len() == parked);
            assert forall|k: int| 0 <= k < len implies #[trigger] log_in(now, other, len)[k] == (first + delta@)[k] by {
                if k >= parked {
                    assert(now[at + parked + (k - parked)] == delta@[k - parked]);
                } else {
                    assert(now[at + k] == was[at + k]);
                    assert(first[k] == was[at + k]);
                }
            }
            assert(log_in(now, other, len) =~= first + delta@);
            assert(forall|a: int| #[trigger] old(self).named(a) ==> self.named(a));
        }
        self.turn(image, len, hash, Ghost(ops), Ghost(allowed))
    }
}

} // verus!
