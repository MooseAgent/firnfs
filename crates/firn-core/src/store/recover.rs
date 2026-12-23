//! mkfs and recovery

#[cfg(verus_keep_ghost)]
use super::crash::*;
use super::error::StoreError;
use super::image::Image;
use super::layout::Layout;
#[cfg(verus_keep_ghost)]
use super::recovered::*;
use super::store::*;
use crate::disk::{read_vec, Crashed, Disk};
#[cfg(verus_keep_ghost)]
use crate::hash::blake3;
use crate::hash::Hasher;
#[cfg(verus_keep_ghost)]
use crate::model::SpecOp;
#[cfg(verus_keep_ghost)]
use crate::model::BLOCK;
#[cfg(verus_keep_ghost)]
use crate::model::{init, read};
use crate::model::{Edit, Op};
#[cfg(verus_keep_ghost)]
use crate::stored::{joined, resolve_all, runs};
use crate::stored::{SpecStoredOp, StoredOp};
#[cfg(verus_keep_ghost)]
use crate::wire::dec_log_concat;
#[cfg(verus_keep_ghost)]
use crate::wire::{dec_head, dec_head_inverts_enc, dec_log, enc_log};
use crate::wire::{get_head, get_op, put_head, Head};
use vstd::prelude::*;
use vstd::slice::slice_subrange;

verus! {

pub(super) fn decode(buf: &[u8]) -> (out: Option<(Vec<StoredOp>, Ghost<Seq<SpecStoredOp>>)>)
    ensures
        match out {
            Some((ops, shown)) => {
                &&& dec_log(buf@) == Some(shown@)
                &&& ops@.len() == shown@.len()
                &&& forall|i: int| 0 <= i < ops@.len() ==> (#[trigger] ops@[i])@ == shown@[i]
            },
            None => dec_log(buf@) is None,
        },
{
    let mut ops: Vec<StoredOp> = Vec::new();
    let ghost mut shown = Seq::<SpecStoredOp>::empty();
    let mut pos: usize = 0;
    proof {
        assert(buf@.skip(0) =~= buf@);
        if let Some(rest) = dec_log(buf@) {
            assert(shown + rest =~= rest);
        }
    }
    while pos < buf.len()
        invariant
            pos <= buf.len(),
            ops@.len() == shown.len(),
            forall|i: int| 0 <= i < ops@.len() ==> (#[trigger] ops@[i])@ == shown[i],
            dec_log(buf@) == match dec_log(buf@.skip(pos as int)) {
                Some(rest) => Some(shown + rest),
                None => None,
            },
        decreases buf.len() - pos,
    {
        let Some((op, next)) = get_op(buf, pos) else {
            return None;
        };
        proof {
            let rest = buf@.skip(pos as int);
            assert(rest.skip(next - pos) =~= buf@.skip(next as int));
            if let Some(tail) = dec_log(buf@.skip(next as int)) {
                assert(shown + (seq![op@] + tail) =~= shown.push(op@) + tail);
            }
            shown = shown.push(op@);
        }
        ops.push(op);
        pos = next;
    }
    proof {
        assert(shown + Seq::<SpecStoredOp>::empty() =~= shown);
    }
    Some((ops, Ghost(shown)))
}

impl<D: Disk> Store<D> {
    /// old content given up: caller allows every crash state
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
                &&& store.flushing() == Seq::<SpecOp>::empty()
                &&& store.pending() == Seq::<SpecOp>::empty()
                &&& store@ == init()
            },
    {
        if disk.sync().is_err() {
            return Err(StoreError::Io);
        }
        let layout = Layout::new(disk.capacity());
        let log = Hasher::new();
        let empty = log.digest();
        // both slots name empty log: fallback if first commit tears
        let size = disk.capacity();
        let before = Head { seq: 1, half: 0, len: 0, safe: 0, size, flags: 0, base: 0, log: empty, data: empty };
        let head = Head { seq: 2, ..before };
        proof {
            dec_head_inverts_enc(before);
            dec_head_inverts_enc(head);
        }
        if disk.write_head(1, put_head(&before).as_slice(), Ghost(allowed)).is_err() {
            return Err(StoreError::Io);
        }
        if disk.write_head(0, put_head(&head).as_slice(), Ghost(allowed)).is_err() {
            return Err(StoreError::Io);
        }
        if disk.sync().is_err() {
            return Err(StoreError::Io);
        }
        let ghost body = disk.model().body;
        let store = Store {
            image: Image::new(layout, Ghost(body)),
            disk,
            layout,
            head,
            slot: 0,
            log,
            flying: false,
            next: head,
            next_log: Hasher::new(),
            waiting: false,
            serial: 0,
            id: fresh_id(),
            held: Vec::new(),
            wait: Vec::new(),
            pend: Vec::new(),
            hashing: true,
            spare: HASH_BUDGET,
            budget: HASH_BUDGET,
            data: Hasher::new(),
            failed: false,
            torn: false,
            twinned: 0,
            twin: Hasher::new(),
            loose: false,
            rotten: false,
            draft: None,
            base: Ghost(Seq::empty()),
            last: Ghost(Seq::empty()),
            mid: Ghost(Seq::empty()),
            tip: Ghost(Seq::empty()),
            held_ops: Ghost(Seq::empty()),
            wait_ops: Ghost(Seq::empty()),
            pend_ops: Ghost(Seq::empty()),
        };
        proof {
            let d = store.disk.model();
            let none = Seq::<SpecStoredOp>::empty();
            assert(store.kept() =~= none);
            assert(store.all() =~= none);
            store.no_draft_rests(d);
            assert(log_in(body, 0, 0) =~= Seq::<u8>::empty());
            assert(tail_in(body, 0, 0, 0) =~= Seq::<u8>::empty());
            d.quiet_bytes_are_held(layout.log_at(0), 0);
            assert(store.durable() =~= Seq::<SpecOp>::empty());
            assert(store.flushing() =~= Seq::<SpecOp>::empty());
            assert(store.pending() =~= Seq::<SpecOp>::empty());
        }
        Ok(store)
    }

    /// Ok(None): head to pass over, torn batch or damage
    pub(super) fn accept(disk: &D, layout: Layout, h: &Head) -> (out: Result<
        Option<(Vec<StoredOp>, Ghost<Seq<SpecStoredOp>>, Ghost<Seq<SpecStoredOp>>, Hasher)>,
        StoreError,
    >)
        requires
            layout == Layout::of(disk.model().body.len()),
            layout.data_at == 2 * layout.room,
            layout.data_at <= disk.model().body.len(),
        ensures
            match out {
                Ok(Some((ops, old, new, log))) => {
                    let body = disk.model().body;
                    &&& accepted(*h, body) == Some(resolve_all(old@ + new@, body))
                    &&& h.size == body.len()
                    &&& h.flags == 0
                    &&& h.half <= 1
                    &&& h.safe <= h.len <= layout.room
                    &&& h.log == blake3(log_in(body, h.half, h.len))
                    &&& dec_log(log_in(body, h.half, h.safe)) == Some(old@)
                    &&& dec_log(tail_in(body, h.half, h.safe, h.len)) == Some(new@)
                    &&& h.data == blake3(batch_data(new@, body))
                    &&& log.fed() == log_in(body, h.half, h.len)
                    &&& ops@.len() == (old@ + new@).len()
                    &&& forall|i: int| 0 <= i < ops@.len() ==> (#[trigger] ops@[i])@ == (old@ + new@)[i]
                },
                Ok(None) => accepted(*h, disk.model().body) is None,
                Err(_) => true,
            },
    {
        let ghost body = disk.model().body;
        if h.size != disk.capacity() || h.flags != 0 || h.half > 1 || h.safe > h.len || h.len > layout.room {
            return Ok(None);
        }
        let at = if h.half == 0 {
            0
        } else {
            layout.room
        };
        let Ok(bytes) = read_vec(disk, at, h.len as usize) else {
            return Err(StoreError::Io);
        };
        let mut log = Hasher::new();
        log.feed(bytes.as_slice());
        assert(log.fed() =~= log_in(body, h.half, h.len));
        if !log.digest().same(&h.log) {
            return Ok(None);
        }
        let safe = h.safe as usize;
        let ghost front = bytes@.subrange(0, safe as int);
        let ghost back = bytes@.subrange(safe as int, bytes@.len() as int);
        assert(front =~= log_in(body, h.half, h.safe));
        assert(back =~= tail_in(body, h.half, h.safe, h.len));
        let Some((mut ops, Ghost(old))) = decode(slice_subrange(bytes.as_slice(), 0, safe)) else {
            return Ok(None);
        };
        let Some((mut batch, Ghost(new))) = decode(slice_subrange(bytes.as_slice(), safe, bytes.len())) else {
            return Ok(None);
        };
        let cap = disk.capacity();
        let mut data = Hasher::new();
        let mut k: usize = 0;
        while k < batch.len()
            invariant
                k <= batch.len(),
                cap == body.len(),
                accepted(*h, body) is Some ==> fit(new, body.len()),
                batch@.len() == new.len(),
                forall|i: int| 0 <= i < batch@.len() ==> (#[trigger] batch@[i])@ == new[i],
                data.fed() == batch_data(new.take(k as int), body),
                fit(new.take(k as int), body.len()),
                body == disk.model().body,
            decreases batch.len() - k,
        {
            proof {
                assert(new.take(k + 1).drop_last() =~= new.take(k as int));
                assert(new.take(k + 1).last() == new[k as int]);
            }
            let ghost front = batch_data(new.take(k as int), body);
            if let Op::Edit { edit: Edit::Write { data: placed, .. }, .. } = &batch[k] {
                let named = &placed.runs;
                let mut r: usize = 0;
                assert(named@.take(0) =~= Seq::<crate::disk::Extent>::empty());
                assert(front + Seq::<u8>::empty() =~= front);
                while r < named.len()
                    invariant
                        r <= named@.len(),
                        named@ == runs(new[k as int]),
                        cap == body.len(),
                        body == disk.model().body,
                        accepted(*h, body) is Some ==> fit(new, body.len()),
                        k < new.len(),
                        data.fed() == front + joined(named@.take(r as int), body),
                        forall|j: int| 0 <= j < r ==> (#[trigger] named@[j]).within(body.len()),
                    decreases named@.len() - r,
                {
                    let at = named[r];
                    if at.addr > cap || at.len > cap - at.addr {
                        assert(!runs(new[k as int])[r as int].within(body.len()));
                        return Ok(None);
                    }
                    let Ok(chunk) = read_vec(disk, at.addr, at.len as usize) else {
                        return Err(StoreError::Io);
                    };
                    data.feed(chunk.as_slice());
                    proof {
                        let had = joined(named@.take(r as int), body);
                        assert(named@.take(r + 1).drop_last() =~= named@.take(r as int));
                        assert((front + had) + at.of(body) =~= front + (had + at.of(body)));
                    }
                    r += 1;
                }
                assert(named@.take(r as int) =~= named@);
            } else {
                assert(runs(new[k as int]) =~= Seq::<crate::disk::Extent>::empty());
                assert(front + Seq::<u8>::empty() =~= front);
            }
            proof {
                assert forall|i: int, r: int|
                    0 <= i < new.take(k + 1).len() && 0 <= r < runs(new.take(k + 1)[i]).len() implies (#[trigger] runs(
                    new.take(k + 1)[i],
                )[r]).within(body.len()) by {
                    if i < k {
                        assert(new.take(k as int)[i] == new[i]);
                    }
                }
            }
            k += 1;
        }
        assert(new.take(k as int) =~= new);
        if !data.digest().same(&h.data) {
            return Ok(None);
        }
        ops.append(&mut batch);
        Ok(Some((ops, Ghost(old), Ghost(new), log)))
    }

    /// also: whether other slot holds a head not older. `strict`: the
    /// newest or none
    pub(super) fn pick(disk: &D, layout: Layout, strict: bool) -> (out: Result<
        (Head, u64, Vec<StoredOp>, Ghost<Seq<SpecStoredOp>>, Ghost<Seq<SpecStoredOp>>, Hasher, bool),
        StoreError,
    >)
        requires
            disk.model().wf(),
            layout == Layout::of(disk.model().body.len()),
            layout.data_at == 2 * layout.room,
            layout.data_at <= disk.model().body.len(),
        ensures
            out matches Ok((head, slot, ops, old, new, log, stale)) ==> {
                let d = disk.model();
                let body = d.body;
                &&& recovered(Crashed { head: d.head, body }) == Some(resolve_all(old@ + new@, body))
                &&& slot <= 1
                &&& dec_head(d.head[slot as int]) == Some(head)
                &&& stale == !older(d.head[1 - slot], head)
                &&& head.size == body.len()
                &&& head.flags == 0
                &&& head.half <= 1
                &&& head.safe <= head.len <= layout.room
                &&& head.log == blake3(log_in(body, head.half, head.len))
                &&& dec_log(log_in(body, head.half, head.safe)) == Some(old@)
                &&& dec_log(tail_in(body, head.half, head.safe, head.len)) == Some(new@)
                &&& head.data == blake3(batch_data(new@, body))
                &&& log.fed() == log_in(body, head.half, head.len)
                &&& ops@.len() == (old@ + new@).len()
                &&& forall|i: int| 0 <= i < ops@.len() ==> (#[trigger] ops@[i])@ == (old@ + new@)[i]
            },
    {
        let (Ok(zero), Ok(one)) = (disk.read_head(0), disk.read_head(1)) else {
            return Err(StoreError::Io);
        };
        let (first, slot, second) = match (get_head(zero.as_slice()), get_head(one.as_slice())) {
            (Some(x), Some(y)) => if x.seq >= y.seq {
                (x, 0u64, Some(y))
            } else {
                (y, 1u64, Some(x))
            },
            (Some(x), None) => (x, 0u64, None),
            (None, Some(y)) => (y, 1u64, None),
            (None, None) => return Err(StoreError::Corrupt),
        };
        if first.flags != 0 {
            return Err(StoreError::Unsupported);
        }
        if first.size != disk.capacity() {
            return Err(StoreError::Resized);
        }
        if let Some((ops, old, new, log)) = Self::accept(disk, layout, &first)? {
            let stale = match second {
                Some(other) => other.seq >= first.seq,
                None => false,
            };
            return Ok((first, slot, ops, old, new, log, stale));
        }
        if strict {
            return Err(StoreError::Corrupt);
        }
        let Some(second) = second else {
            return Err(StoreError::Corrupt);
        };
        let Some((ops, old, new, log)) = Self::accept(disk, layout, &second)? else {
            return Err(StoreError::Corrupt);
        };
        Ok((second, 1 - slot, ops, old, new, log, true))
    }

    pub(super) fn replayed(ops: &Vec<StoredOp>, layout: Layout, Ghost(kept): Ghost<Seq<SpecStoredOp>>, Ghost(body): Ghost<Seq<u8>>) -> (image:
        Result<Image, StoreError>)
        requires
            layout.data_at + layout.blocks * BLOCK <= body.len() <= u64::MAX,
            ops@.len() == kept.len(),
            forall|i: int| 0 <= i < ops@.len() ==> (#[trigger] ops@[i])@ == kept[i],
        ensures
            image matches Ok(image) ==> image.inv(kept, body) && image.layout() == layout,
    {
        let mut image = Image::new(layout, Ghost(body));
        let mut k: usize = 0;
        assert(kept.take(0) =~= Seq::<SpecStoredOp>::empty());
        while k < ops.len()
            invariant
                k <= ops.len(),
                ops@.len() == kept.len(),
                forall|i: int| 0 <= i < ops@.len() ==> (#[trigger] ops@[i])@ == kept[i],
                image.inv(kept.take(k as int), body),
                image.layout() == layout,
            decreases ops.len() - k,
        {
            if image.absorb(&ops[k], Ghost(kept.take(k as int)), Ghost(body)).is_err() {
                return Err(StoreError::Corrupt);
            }
            assert(kept.take(k as int).push(kept[k as int]) =~= kept.take(k + 1));
            k += 1;
        }
        assert(kept.take(k as int) =~= kept);
        Ok(image)
    }

    pub(super) fn demote(
        disk: &mut D,
        head: &Head,
        slot: u64,
        Ghost(layout): Ghost<Layout>,
        Ghost(image): Ghost<Image>,
        Ghost(base): Ghost<Seq<SpecStoredOp>>,
        Ghost(last): Ghost<Seq<SpecStoredOp>>,
        Ghost(allowed): Ghost<spec_fn(Crashed) -> bool>,
    ) -> (done: Result<(), StoreError>)
        requires
            old(disk).model().quiet(),
            layout == Layout::of(old(disk).model().body.len()),
            settled(old(disk).model(), slot, *head, base, last),
            image.inv(base + last, old(disk).model().body),
            head.seq > 0,
            recovered(Crashed { head: old(disk).model().head, body: old(disk).model().body }) == Some(
                resolve_all(base + last, old(disk).model().body),
            ),
            forall|c: Crashed|
                recovered(c) == Some(resolve_all(base + last, old(disk).model().body)) ==> #[trigger] allowed(c),
        ensures
            done is Ok ==> {
                let d = final(disk).model();
                &&& d.quiet()
                &&& d.body == old(disk).model().body
                &&& settled(d, slot, *head, base, last)
                &&& older(d.head[1 - slot], *head)
            },
    {
        let ghost quiet = disk.model();
        let below = Head { seq: head.seq - 1, ..*head };
        let bytes = put_head(&below);
        let ghost moved = quiet.write_head(1 - slot, bytes@);
        proof {
            dec_head_inverts_enc(below);
            assert(settled(moved, slot, *head, base, last));
            assert forall|c: Crashed| moved.may_crash_to(c) implies #[trigger] allowed(c) by {
                held_head_accepted(moved, c, slot, *head, base, last);
                assert(moved.slot_may(0, c.head[0]) && moved.slot_may(1, c.head[1]));
                assert(c.body =~= quiet.body);
                if c.head[1 - slot] == quiet.head[1 - slot] {
                    assert(c.head =~= quiet.head);
                } else {
                    recovered_is(c, slot, *head, resolve_all(base + last, quiet.body));
                }
            }
        }
        if disk.write_head(1 - slot, bytes.as_slice(), Ghost(allowed)).is_err() {
            return Err(StoreError::Io);
        }
        if disk.sync().is_err() {
            return Err(StoreError::Io);
        }
        proof {
            moved.synced_bytes_are_held(layout.log_at(head.half), head.len as int);
            Self::sync_holds_all(moved, image, base + last);
        }
        Ok(())
    }

    /// torn newer head replaced: later writes must not revive it
    pub fn recover_within(mut disk: D, strict: bool, Ghost(allowed): Ghost<spec_fn(Crashed) -> bool>) -> (store: Result<
        Store<D>,
        StoreError,
    >)
        requires
            forall|c: Crashed|
                recovered(c) == recovered(Crashed { head: disk.model().head, body: disk.model().body })
                    ==> #[trigger] allowed(c),
        ensures
            store matches Ok(store) ==> {
                &&& store.inv()
                &&& !store.failed()
                &&& recovered(Crashed { head: disk.model().head, body: disk.model().body }) == Some(
                    store.durable(),
                )
                &&& store.flushing() == Seq::<SpecOp>::empty()
                &&& store.pending() == Seq::<SpecOp>::empty()
            },
    {
        if disk.sync().is_err() {
            return Err(StoreError::Io);
        }
        let layout = Layout::new(disk.capacity());
        let ghost quiet = disk.model();
        let ghost body = quiet.body;
        let (head, slot, ops, Ghost(old), Ghost(new), log, stale) = Self::pick(&disk, layout, strict)?;
        if head.seq == 0 || head.seq == u64::MAX {
            return Err(StoreError::Corrupt);
        }
        let ghost kept = old + new;
        let image = Self::replayed(&ops, layout, Ghost(kept), Ghost(body))?;
        proof {
            image.space_is_replay(kept, body);
            quiet.quiet_bytes_are_held(layout.log_at(head.half), head.len as int);
            assert forall|i: int, r: int| 0 <= i < kept.len() && 0 <= r < runs(kept[i]).len() && (#[trigger] runs(kept[i])[r]).len > 0 implies quiet.holds(
                runs(kept[i])[r].addr as int,
                runs(kept[i])[r].of(body),
            ) by {
                quiet.quiet_bytes_are_held(runs(kept[i])[r].addr as int, runs(kept[i])[r].len as int);
            }
            assert(log_in(body, head.half, head.len) =~= log_in(body, head.half, head.safe) + tail_in(
                body,
                head.half,
                head.safe,
                head.len,
            ));
            dec_log_concat(log_in(body, head.half, head.safe), tail_in(body, head.half, head.safe, head.len));
            assert(settled(quiet, slot, head, old, new));
        }
        if stale {
            Self::demote(&mut disk, &head, slot, Ghost(layout), Ghost(image), Ghost(old), Ghost(new), Ghost(allowed))?;
        }
        let store = Store {
            disk,
            image,
            layout,
            head,
            slot,
            log,
            flying: false,
            next: head,
            next_log: Hasher::new(),
            waiting: false,
            serial: 0,
            id: fresh_id(),
            held: Vec::new(),
            wait: Vec::new(),
            pend: Vec::new(),
            hashing: true,
            spare: HASH_BUDGET,
            budget: HASH_BUDGET,
            data: Hasher::new(),
            failed: false,
            torn: stale,
            twinned: 0,
            twin: Hasher::new(),
            loose: false,
            rotten: false,
            draft: None,
            base: Ghost(old),
            last: Ghost(new),
            mid: Ghost(Seq::empty()),
            tip: Ghost(Seq::empty()),
            held_ops: Ghost(Seq::empty()),
            wait_ops: Ghost(Seq::empty()),
            pend_ops: Ghost(Seq::empty()),
        };
        proof {
            let none = Seq::<SpecStoredOp>::empty();
            assert(store.all() =~= kept);
            store.no_draft_rests(store.disk.model());
            assert(store.flushing() =~= Seq::<SpecOp>::empty());
            assert(store.pending() =~= Seq::<SpecOp>::empty());
            assert(batch_data(none, body) =~= Seq::<u8>::empty());
            assert(enc_log(none) =~= Seq::<u8>::empty());
        }
        Ok(store)
    }
}

} // verus!
