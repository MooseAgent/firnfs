//! any-offset write on aligned ones, and who may change a set-id file

use super::error::StoreError;
#[cfg(verus_keep_ghost)]
use super::recovered::recovered;
use super::store::Store;
use crate::disk::{Crashed, Disk};
#[cfg(verus_keep_ghost)]
use crate::model::{
    apply, file_at, pwrite_by, pwrite_in, spliced, spliced_in_pieces, truncate_by, widened,
    widened_is_aligned_and_same, with_data, with_tree, zeros, Space,
};
use crate::model::{Edit, Error, Ino, Op, Vol, BLOCK, FILE_MAX};
use vstd::prelude::*;
use vstd::slice::slice_subrange;

verus! {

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
    let was = before[vol].tree[ino].data();
    assert(run.take(done as int) + piece =~= run.take((done + piece.len()) as int));
    assert(run.take(0) =~= Seq::<u8>::empty());
    spliced_in_pieces(was, start as nat, run.take(done as int), piece);
    assert(after[vol].tree =~= spliced_in(before, vol, ino, start as nat, run.take((done + piece.len()) as int), time)[vol].tree);
    assert(after =~= spliced_in(before, vol, ino, start as nat, run.take((done + piece.len()) as int), time));
}

impl<D: Disk> Store<D> {
    /// widened to block edges with bytes already there.
    /// on error, may be applied in part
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
            done is Ok ==> !final(self).failed() && pwrite_in(old(self)@, vol, ino, off, data@, time) == Ok::<Space, Error>(
                final(self)@,
            ),
    {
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
        assert(self@ =~= with_tree(
            before,
            vol,
            tree.insert(ino, with_data(tree[ino], spliced(was, off as nat, data@), time, vol)),
        ));
        Ok(())
    }

    /// caller made the change block-aligned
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
            old(self)@.contains_key(vol),
            file_at(old(self)@[vol].tree, ino) is Ok,
            forall|c: Crashed|
                (recovered(c) == Some(old(self).durable()) || recovered(c) == Some(
                    old(self).durable() + old(self).flushing(),
                )) ==> #[trigger] allowed(c),
        ensures
            final(self).inv(),
            !final(self).failed() ==> final(self).durable() == old(self).durable() && final(self).flushing() == old(
                self,
            ).flushing(),
            done is Ok ==> !final(self).failed() && !old(self)@[vol].sealed && final(self)@ == spliced_in(
                old(self)@,
                vol,
                ino,
                start as nat,
                whole@,
                time,
            ),
    {
        let ghost before = self@;
        let ghost tree = before[vol].tree;
        let ghost run = whole@;
        let mut done: usize = 0;
        while done < whole.len()
            invariant
                self.inv(),
                !self.failed(),
                self.durable() == old(self).durable(),
                self.flushing() == old(self).flushing(),
                forall|c: Crashed|
                    (recovered(c) == Some(old(self).durable()) || recovered(c) == Some(
                        old(self).durable() + old(self).flushing(),
                    )) ==> #[trigger] allowed(c),
                before.contains_key(vol),
                file_at(before[vol].tree, ino) is Ok,
                whole@ == run,
                done <= run.len(),
                start + run.len() <= FILE_MAX,
                done == 0 ==> self@ == before,
                done > 0 ==> !before[vol].sealed && self@ == spliced_in(
                    before,
                    vol,
                    ino,
                    start as nat,
                    run.take(done as int),
                    time,
                ),
            decreases run.len() - done,
        {
            let rest = slice_subrange(whole, done, whole.len());
            let ghost now = self@;
            let n = self.write_run_within(vol, ino, start + done as u64, rest, time, Ghost(allowed))?;
            proof {
                let piece = rest@.take(n as int);
                assert(piece =~= run.subrange(done as int, done + n));
                piece_extends(before, now, self@, vol, ino, start, run, done as nat, piece, time);
            }
            done += n;
        }
        assert(run.take(run.len() as int) =~= run);
        Ok(())
    }

    /// tightest contract
    pub fn pwrite(&mut self, vol: Vol, ino: Ino, off: u64, data: &[u8], time: u64, fsetid: bool) -> (done: Result<
        (),
        StoreError,
    >)
        requires
            old(self).inv(),
            data.len() > 0,
        ensures
            final(self).inv(),
            done is Ok ==> pwrite_by(old(self)@, vol, ino, off, data@, time, fsetid) == Ok::<Space, Error>(final(self)@),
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
