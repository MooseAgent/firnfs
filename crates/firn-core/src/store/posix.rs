//! any-offset write over aligned ones. set-id privilege

use super::error::StoreError;
#[cfg(verus_keep_ghost)]
use super::recovered::recovered;
#[cfg(verus_keep_ghost)]
use super::store::whole_blocks;
use super::store::Store;
use crate::disk::{sums_of, Crashed, Disk, Extent};
#[cfg(verus_keep_ghost)]
use crate::model::{
    block_aligned, file_at, punch_by, pwrite_by, pwrite_in, reserve_by, spliced, truncate_by,
    widened, widened_is_aligned_and_same, with_data, with_tree, zeros, Space,
};
use crate::model::{Edit, Error, Ino, Op, Vol, BLOCK, FILE_MAX};
use crate::stored::Placed;
#[cfg(verus_keep_ghost)]
use crate::stored::{joined, shaped};
use vstd::prelude::*;
use vstd::slice::slice_subrange;

verus! {

#[verifier::opaque]
spec fn spliced_in(before: Space, vol: Vol, ino: Ino, start: nat, part: Seq<u8>, time: u64) -> Space {
    let tree = before[vol].tree;
    with_tree(
        before,
        vol,
        tree.insert(ino, with_data(tree[ino], spliced(tree[ino].data(), start, part), time, vol)),
    )
}

/// runs hold `data` end to end, block-aligned starts
spec fn staged(runs: Seq<Extent>, starts: Seq<int>, data: Seq<u8>, body: Seq<u8>) -> bool {
    &&& starts.len() == runs.len() + 1
    &&& starts[0] == 0
    &&& forall|k: int|
        0 <= k < runs.len() ==> {
            &&& starts[k + 1] == starts[k] + (#[trigger] runs[k]).len
            &&& starts[k] % BLOCK as int == 0
            &&& runs[k].len > 0
            &&& starts[k + 1] <= data.len()
            &&& starts[k + 1] == data.len() || runs[k].len % BLOCK == 0
            &&& runs[k].of(body) == data.subrange(starts[k], starts[k + 1])
        }
}

proof fn staged_joins(runs: Seq<Extent>, starts: Seq<int>, data: Seq<u8>, body: Seq<u8>, k: int)
    requires
        staged(runs, starts, data, body),
        0 <= k <= runs.len(),
    ensures
        joined(runs.take(k), body) == data.take(starts[k]),
        0 <= starts[k] <= data.len(),
        starts[runs.len() as int] == data.len() ==> shaped(runs),
    decreases k,
{
    if k > 0 {
        staged_joins(runs, starts, data, body, k - 1);
        assert(runs.take(k).drop_last() =~= runs.take(k - 1));
        assert(runs[k - 1].len > 0);
        assert(data.take(starts[k - 1]) + data.subrange(starts[k - 1], starts[k]) =~= data.take(starts[k]));
    } else {
        assert(runs.take(0) =~= Seq::<Extent>::empty());
        assert(data.take(0) =~= Seq::<u8>::empty());
    }
    if starts[runs.len() as int] == data.len() {
        assert forall|r: int| 0 <= r < runs.len() - 1 implies (#[trigger] runs[r]).len % BLOCK == 0 by {
            assert(runs[r + 1].len > 0);
        }
    }
}

impl<D: Disk> Store<D> {
    /// widened to block edges with bytes already there
    pub fn pwrite_within(
        &mut self,
        vol: Vol,
        ino: Ino,
        off: u64,
        data: &[u8],
        time: u64,
        Ghost(allowed): Ghost<spec_fn(Crashed) -> bool>,
    ) -> (done: Result<(), StoreError>)
        requires
            old(self).inv(),
            data.len() > 0,
            forall|c: Crashed|
                (recovered(c) == Some(old(self).durable()) || recovered(c) == Some(
                    old(self).durable() + old(self).flushing(),
                )) ==> #[trigger] allowed(c),
        ensures
            !final(self).failed() ==> final(self).keeps(old(self)),
            final(self).inv(),
            !final(self).failed() ==> final(self).durable() == old(self).durable() && final(self).flushing() == old(
                self,
            ).flushing(),
            match done {
                Ok(()) => !final(self).failed() && pwrite_in(old(self)@, vol, ino, off, data@, time) == Ok::<
                    Space,
                    Error,
                >(final(self)@),
                Err(_) => final(self).failed() || (final(self)@ == old(self)@ && final(self).pending() == old(
                    self,
                ).pending()),
            },
    {
        self.open(vol)?;
        let size = self.size(vol, ino)?;
        if data.len() as u64 > FILE_MAX || off > FILE_MAX - data.len() as u64 {
            return Err(StoreError::Fs(Error::TooBig));
        }
        let ghost before = self@;
        let ghost tree = before[vol].tree;
        let ghost was = tree[ino].data();
        let end = off + data.len() as u64;
        let start = off / BLOCK * BLOCK;
        let edge = (end + BLOCK - 1) / BLOCK * BLOCK;
        let stop = if end >= size {
            end
        } else if edge < size {
            edge
        } else {
            size
        };
        proof {
            widened_is_aligned_and_same(was, off as nat, data@);
        }
        let mut wide: Vec<u8> = Vec::new();
        if start != off || stop != end {
            let head = self.read(vol, ino, start, (off - start) as usize)?;
            let tail = self.read(vol, ino, end, (stop - end) as usize)?;
            wide.extend_from_slice(head.as_slice());
            while wide.len() < (off - start) as usize
                invariant
                    head@.len() <= wide@.len() <= off - start,
                    wide@ == head@ + zeros((wide@.len() - head@.len()) as nat),
                decreases off - start - wide.len(),
            {
                wide.push(0);
                assert(wide@ =~= head@ + zeros((wide@.len() - head@.len()) as nat));
            }
            wide.extend_from_slice(data);
            wide.extend_from_slice(tail.as_slice());
            assert(wide@ =~= widened(was, off as nat, data@));
        } else {
            assert(data@ =~= widened(was, off as nat, data@));
        }
        let whole: &[u8] = if start != off || stop != end {
            wide.as_slice()
        } else {
            data
        };
        self.splice_within(vol, ino, start, whole, time, Ghost(allowed))?;
        reveal(spliced_in);
        assert(self@ =~= with_tree(
            before,
            vol,
            tree.insert(ino, with_data(tree[ino], spliced(was, off as nat, data@), time, vol)),
        ));
        Ok(())
    }

    /// `data` into free blocks, in order. nothing names them yet
    fn place_all(&mut self, data: &[u8], Ghost(allowed): Ghost<spec_fn(Crashed) -> bool>) -> (out: Result<
        (Vec<Extent>, Ghost<Seq<int>>),
        StoreError,
    >)
        requires
            old(self).inv(),
            !old(self).failed(),
            0 < data.len() <= FILE_MAX,
            forall|c: Crashed|
                (recovered(c) == Some(old(self).durable()) || recovered(c) == Some(
                    old(self).durable() + old(self).flushing(),
                )) ==> #[trigger] allowed(c),
        ensures
            !final(self).failed() ==> final(self).keeps(old(self)),
            final(self).inv(),
            !final(self).failed() ==> final(self)@ == old(self)@ && final(self).durable() == old(self).durable()
                && final(self).flushing() == old(self).flushing() && final(self).pending() == old(self).pending()
                && final(self).room() == old(self).room(),
            out matches Ok((runs, starts)) ==> {
                &&& !final(self).failed()
                &&& staged(runs@, starts@, data@, final(self).disk.model().body)
                &&& starts@[runs@.len() as int] == data.len()
            },
    {
        let mut runs: Vec<Extent> = Vec::new();
        let ghost mut starts: Seq<int> = seq![0int];
        let mut done: usize = 0;
        while done < data.len()
            invariant
                self.inv(),
                !self.failed(),
                self@ == old(self)@,
                self.durable() == old(self).durable(),
                self.flushing() == old(self).flushing(),
                self.pending() == old(self).pending(),
                self.room() == old(self).room(),
                self.keeps(old(self)),
                forall|c: Crashed|
                    (recovered(c) == Some(old(self).durable()) || recovered(c) == Some(
                        old(self).durable() + old(self).flushing(),
                    )) ==> #[trigger] allowed(c),
                done <= data.len() <= FILE_MAX,
                done == data.len() || done as int % BLOCK as int == 0,
                staged(runs@, starts, data@, self.disk.model().body),
                starts[runs@.len() as int] == done,
                forall|k: int| 0 <= k < runs@.len() ==> self.image.placed(#[trigger] runs@[k]),
                forall|k: int, a: int| 0 <= k < runs@.len() && (#[trigger] runs@[k]).holds(a) ==> #[trigger] self.image.marked(a),
            decreases data.len() - done,
        {
            let rest = slice_subrange(data, done, data.len());
            let ghost was = self.disk.model().body;
            let ghost image = self.image;
            let ghost placed = runs@;
            let ghost prior = *self;
            let run = self.place(rest, Ghost(allowed))?;
            proof {
                self.fresh_write_keeps(&prior, whole_blocks(run));
                let now = self.disk.model().body;
                assert(rest@.take(run.len as int) =~= data@.subrange(done as int, done + run.len));
                assert forall|k: int| 0 <= k < placed.len() implies (#[trigger] placed[k]).of(now) == placed[k].of(
                    was,
                ) by {
                    assert forall|a: int| placed[k].holds(a) implies now[a] == was[a] by {
                        assert(image.marked(a));
                        assert(!whole_blocks(run).holds(a));
                    }
                    assert(placed[k].of(now) =~= placed[k].of(was));
                }
                assert forall|k: int, a: int| 0 <= k < placed.len() && (#[trigger] placed[k]).holds(a) implies #[trigger] self.image.marked(a) by {
                    assert(image.marked(a));
                }
            }
            runs.push(run);
            proof {
                assert(done + run.len == data.len() || (done + run.len) % BLOCK as int == 0) by (nonlinear_arith)
                    requires
                        done as int % BLOCK as int == 0,
                        run.len == data.len() - done || run.len as int % BLOCK as int == 0,
                ;
                starts = starts.push(done + run.len);
                assert forall|k: int| 0 <= k < runs@.len() implies self.image.placed(#[trigger] runs@[k]) by {
                    if k < placed.len() {
                        assert(runs@[k] == placed[k]);
                    }
                }
            }
            done += run.len as usize;
        }
        Ok((runs, Ghost(starts)))
    }

    /// caller made the change block-aligned and checked it applies
    fn splice_within(
        &mut self,
        vol: Vol,
        ino: Ino,
        start: u64,
        whole: &[u8],
        time: u64,
        Ghost(allowed): Ghost<spec_fn(Crashed) -> bool>,
    ) -> (done: Result<(), StoreError>)
        requires
            old(self).inv(),
            !old(self).failed(),
            whole.len() > 0,
            start + whole.len() <= FILE_MAX,
            start % BLOCK == 0,
            old(self)@.contains_key(vol),
            !old(self)@[vol].sealed,
            file_at(old(self)@[vol].tree, ino) is Ok,
            block_aligned(old(self)@[vol].tree[ino].data().len(), start as nat, whole@.len()),
            forall|c: Crashed|
                (recovered(c) == Some(old(self).durable()) || recovered(c) == Some(
                    old(self).durable() + old(self).flushing(),
                )) ==> #[trigger] allowed(c),
        ensures
            !final(self).failed() ==> final(self).keeps(old(self)),
            final(self).inv(),
            !final(self).failed() ==> final(self).durable() == old(self).durable() && final(self).flushing() == old(
                self,
            ).flushing(),
            match done {
                Ok(()) => !final(self).failed() && final(self)@ == spliced_in(
                    old(self)@,
                    vol,
                    ino,
                    start as nat,
                    whole@,
                    time,
                ),
                Err(_) => final(self).failed() || (final(self)@ == old(self)@ && final(self).pending() == old(
                    self,
                ).pending()),
            },
    {
        let ghost before = self@;
        let (runs, Ghost(starts)) = self.place_all(whole, Ghost(allowed))?;
        let ghost body = self.disk.model().body;
        let data = Placed { runs, sums: sums_of(whole) };
        let op = Op::Edit { vol, edit: Edit::Write { ino, off: start, data, time } };
        proof {
            staged_joins(runs@, starts, whole@, body, runs@.len() as int);
            assert(runs@.take(runs@.len() as int) =~= runs@);
            assert(whole@.take(whole@.len() as int) =~= whole@);
            reveal(spliced_in);
        }
        self.record(&op, whole)?;
        assert(self@ =~= spliced_in(before, vol, ino, start as nat, whole@, time));
        Ok(())
    }

    /// tightest contract. error changes nothing
    pub fn pwrite(&mut self, vol: Vol, ino: Ino, off: u64, data: &[u8], time: u64, fsetid: bool) -> (done: Result<
        (),
        StoreError,
    >)
        requires
            old(self).inv(),
            data.len() > 0,
        ensures
            !final(self).failed() ==> final(self).keeps(old(self)),
            final(self).inv(),
            match done {
                Ok(()) => pwrite_by(old(self)@, vol, ino, off, data@, time, fsetid) == Ok::<Space, Error>(final(self)@),
                Err(_) => final(self).failed() || (final(self)@ == old(self)@ && final(self).pending() == old(
                    self,
                ).pending()),
            },
    {
        if !fsetid && self.lends(vol, ino)? {
            return Err(StoreError::Fs(Error::Privileged));
        }
        let ghost (durable, flushing) = (self.durable(), self.flushing());
        self.pwrite_within(
            vol,
            ino,
            off,
            data,
            time,
            Ghost(|c: Crashed| recovered(c) == Some(durable) || recovered(c) == Some(durable + flushing)),
        )
    }

    /// any length: no data moves. error changes nothing
    pub fn truncate(&mut self, vol: Vol, ino: Ino, len: u64, time: u64, fsetid: bool) -> (done: Result<(), StoreError>)
        requires
            old(self).inv(),
        ensures
            !final(self).failed() ==> final(self).keeps(old(self)),
            final(self).inv(),
            match done {
                Ok(()) => truncate_by(old(self)@, vol, ino, len, time, fsetid) == Ok::<Space, Error>(final(self)@),
                Err(_) => final(self)@ == old(self)@ && final(self).pending() == old(self).pending(),
            },
    {
        if !fsetid && self.lends(vol, ino)? {
            return Err(StoreError::Fs(Error::Privileged));
        }
        self.mutate(&Op::Edit { vol, edit: Edit::Truncate { ino, len, time } })
    }

    /// zeros from `off`, no data moves. error changes nothing
    pub fn punch(&mut self, vol: Vol, ino: Ino, off: u64, len: u64, time: u64, fsetid: bool) -> (done: Result<
        (),
        StoreError,
    >)
        requires
            old(self).inv(),
        ensures
            !final(self).failed() ==> final(self).keeps(old(self)),
            final(self).inv(),
            match done {
                Ok(()) => punch_by(old(self)@, vol, ino, off, len, time, fsetid) == Ok::<Space, Error>(final(self)@),
                Err(_) => final(self)@ == old(self)@ && final(self).pending() == old(self).pending(),
            },
    {
        if !fsetid && self.lends(vol, ino)? {
            return Err(StoreError::Fs(Error::Privileged));
        }
        self.mutate(&Op::Edit { vol, edit: Edit::Punch { ino, off, len, time } })
    }

    /// room for later writes: the caller counts it. error changes nothing
    pub fn reserve(&mut self, vol: Vol, ino: Ino, off: u64, len: u64, time: u64, fsetid: bool) -> (done: Result<
        (),
        StoreError,
    >)
        requires
            old(self).inv(),
        ensures
            !final(self).failed() ==> final(self).keeps(old(self)),
            final(self).inv(),
            match done {
                Ok(()) => reserve_by(old(self)@, vol, ino, off, len, time, fsetid) == Ok::<Space, Error>(final(self)@),
                Err(_) => final(self)@ == old(self)@ && final(self).pending() == old(self).pending(),
            },
    {
        if !fsetid && self.lends(vol, ino)? {
            return Err(StoreError::Fs(Error::Privileged));
        }
        self.mutate(&Op::Edit { vol, edit: Edit::Reserve { ino, off, len, time } })
    }
}

} // verus!
