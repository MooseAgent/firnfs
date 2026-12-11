//! any-offset write on aligned ones, and who may change a set-id file.
//! a write checks, then stages its data in free blocks, then publishes:
//! an error before the last step leaves nothing visible

use super::error::StoreError;
#[cfg(verus_keep_ghost)]
use super::recovered::recovered;
use super::store::Store;
use crate::disk::{Crashed, Disk, Extent};
#[cfg(verus_keep_ghost)]
use crate::model::{
    apply, block_aligned, file_at, pwrite_by, pwrite_in, spliced, spliced_in_pieces, truncate_by,
    widened, widened_is_aligned_and_same, with_data, with_tree, zeros, Space,
};
use crate::model::{Edit, Error, Ino, Op, Vol, BLOCK, FILE_MAX};
use crate::wire::WRITE_LEN;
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

proof fn piece_extends(
    before: Space,
    now: Space,
    after: Space,
    vol: Vol,
    ino: Ino,
    start: u64,
    run: Seq<u8>,
    done: nat,
    piece: Seq<u8>,
    time: u64,
)
    requires
        before.contains_key(vol),
        file_at(before[vol].tree, ino) is Ok,
        done == 0 ==> now == before,
        done > 0 ==> !before[vol].sealed && now == spliced_in(before, vol, ino, start as nat, run.take(done as int), time),
        done + piece.len() <= run.len(),
        piece == run.subrange(done as int, (done + piece.len()) as int),
        apply(now, Op::Edit { vol, edit: Edit::Write { ino, off: (start + done) as u64, data: piece, time } })
            == Ok::<Space, Error>(after),
        start + done <= u64::MAX,
    ensures
        !before[vol].sealed,
        after == spliced_in(before, vol, ino, start as nat, run.take((done + piece.len()) as int), time),
{
    reveal(spliced_in);
    let was = before[vol].tree[ino].data();
    assert(run.take(done as int) + piece =~= run.take((done + piece.len()) as int));
    assert(run.take(0) =~= Seq::<u8>::empty());
    spliced_in_pieces(was, start as nat, run.take(done as int), piece);
    assert(after[vol].tree =~= spliced_in(before, vol, ino, start as nat, run.take((done + piece.len()) as int), time)[vol].tree);
    assert(after =~= spliced_in(before, vol, ino, start as nat, run.take((done + piece.len()) as int), time));
}

/// a staged piece cannot be refused
proof fn piece_applies(
    before: Space,
    now: Space,
    vol: Vol,
    ino: Ino,
    start: u64,
    run: Seq<u8>,
    done: nat,
    piece: Seq<u8>,
    time: u64,
)
    requires
        before.contains_key(vol),
        !before[vol].sealed,
        file_at(before[vol].tree, ino) is Ok,
        done == 0 ==> now == before,
        done > 0 ==> now == spliced_in(before, vol, ino, start as nat, run.take(done as int), time),
        start % BLOCK == 0,
        done % BLOCK as nat == 0,
        block_aligned(before[vol].tree[ino].data().len(), start as nat, run.len()),
        done + piece.len() <= run.len(),
        done + piece.len() == run.len() || piece.len() % BLOCK as nat == 0,
        start + run.len() <= FILE_MAX,
    ensures
        apply(now, Op::Edit { vol, edit: Edit::Write { ino, off: (start + done) as u64, data: piece, time } }) is Ok,
{
    reveal(spliced_in);
    let size = before[vol].tree[ino].data().len();
    let off = (start + done) as nat;
    let grown = now[vol].tree[ino].data().len();
    assert(grown == size || grown == start + done);
    assert(grown >= size);
    assert(off % BLOCK as nat == 0) by (nonlinear_arith)
        requires
            start % BLOCK == 0,
            done % BLOCK as nat == 0,
            off == start + done,
    ;
    if piece.len() % BLOCK as nat == 0 {
        assert((off + piece.len()) % BLOCK as nat == 0) by (nonlinear_arith)
            requires
                off % BLOCK as nat == 0,
                piece.len() % BLOCK as nat == 0,
        ;
    }
    assert(block_aligned(grown, off, piece.len()));
}

/// runs hold `data` end to end. each starts on a block edge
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
            final(self).inv(),
            !final(self).failed() ==> final(self)@ == old(self)@ && final(self).durable() == old(self).durable()
                && final(self).flushing() == old(self).flushing() && final(self).pending() == old(self).pending()
                && final(self).room() == old(self).room(),
            out matches Ok((runs, starts)) ==> {
                &&& !final(self).failed()
                &&& staged(runs@, starts@, data@, final(self).disk.model().body)
                &&& starts@[runs@.len() as int] == data.len()
                &&& forall|k: int| 0 <= k < runs@.len() ==> final(self).image.placed(#[trigger] runs@[k])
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
            let run = self.place(rest, Ghost(allowed))?;
            proof {
                let now = self.disk.model().body;
                assert(rest@.take(run.len as int) =~= data@.subrange(done as int, done + run.len));
                assert forall|k: int| 0 <= k < placed.len() implies (#[trigger] placed[k]).of(now) == placed[k].of(
                    was,
                ) by {
                    assert forall|a: int| placed[k].holds(a) implies now[a] == was[a] by {
                        assert(image.marked(a));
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
        let ghost run = whole@;
        let (runs, Ghost(starts)) = self.place_all(whole, Ghost(allowed))?;
        let free = self.free();
        if free / (WRITE_LEN as u64) < runs.len() as u64 {
            return Err(StoreError::NoSpace);
        }
        assert(free >= runs@.len() * WRITE_LEN) by (nonlinear_arith)
            requires
                free / (WRITE_LEN as u64) >= runs@.len(),
        ;
        let ghost body = self.disk.model().body;
        let (mut k, mut at): (usize, usize) = (0, 0);
        while k < runs.len()
            invariant
                self.inv(),
                !self.failed(),
                self.durable() == old(self).durable(),
                self.flushing() == old(self).flushing(),
                self.disk.model().body == body,
                before == old(self)@,
                before.contains_key(vol),
                !before[vol].sealed,
                file_at(before[vol].tree, ino) is Ok,
                block_aligned(before[vol].tree[ino].data().len(), start as nat, run.len()),
                start % BLOCK == 0,
                whole@ == run,
                start + run.len() <= FILE_MAX,
                staged(runs@, starts, run, body),
                starts[runs@.len() as int] == run.len(),
                forall|j: int| 0 <= j < runs@.len() ==> self.image.placed(#[trigger] runs@[j]),
                k <= runs@.len(),
                at == starts[k as int],
                at <= run.len(),
                self.room() >= (runs@.len() - k) * WRITE_LEN,
                at == 0 ==> self@ == before && self.pending() == old(self).pending(),
                at > 0 ==> self@ == spliced_in(before, vol, ino, start as nat, run.take(at as int), time),
            decreases runs@.len() - k,
        {
            let piece = runs[k];
            let ghost now = self@;
            let ghost bytes = run.subrange(at as int, at + piece.len);
            let op = Op::Edit { vol, edit: Edit::Write { ino, off: start + at as u64, data: piece, time } };
            let chunk = slice_subrange(whole, at, at + piece.len as usize);
            proof {
                assert(runs@[k as int] == piece);
                assert(starts[k + 1] == at + piece.len);
                assert(piece.of(body) == bytes);
                assert(chunk@ =~= bytes);
                piece_applies(before, now, vol, ino, start, run, at as nat, bytes, time);
                assert((runs@.len() - k) * WRITE_LEN >= WRITE_LEN) by (nonlinear_arith)
                    requires
                        runs@.len() - k >= 1,
                ;
            }
            if self.record(&op, chunk).is_err() {
                proof {
                    assert(false);
                }
                return Err(StoreError::Io);
            }
            proof {
                crate::wire::write_has_fixed_len(op@);
                piece_extends(before, now, self@, vol, ino, start, run, at as nat, bytes, time);
                assert((runs@.len() - k) * WRITE_LEN - WRITE_LEN == (runs@.len() - (k + 1)) * WRITE_LEN)
                    by (nonlinear_arith);
            }
            at += piece.len as usize;
            k += 1;
        }
        assert(run.take(run.len() as int) =~= run);
        Ok(())
    }

    /// tightest contract. all of the write or none: error changes nothing
    pub fn pwrite(&mut self, vol: Vol, ino: Ino, off: u64, data: &[u8], time: u64, fsetid: bool) -> (done: Result<
        (),
        StoreError,
    >)
        requires
            old(self).inv(),
            data.len() > 0,
        ensures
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
}

} // verus!
