//! Writes and truncations at any offset, built on the block-aligned ones.

use super::error::StoreError;
#[cfg(verus_keep_ghost)]
use super::store::recovered;
use super::store::Store;
use crate::disk::{Crashed, Disk};
#[cfg(verus_keep_ghost)]
use crate::model::{
    block_floor, cut_is_aligned_cut_and_write, file_at, ptruncate, pwrite, spliced,
    spliced_in_pieces, wide_stop, widened, widened_is_aligned_and_same, with_data, zeros, SpecOp,
    Tree,
};
use crate::model::{Error, Ino, Op, BLOCK, FILE_MAX};
use vstd::prelude::*;
use vstd::slice::slice_subrange;

verus! {

impl<D: Disk> Store<D> {
    /// Writes `data` at `off`. The tree only replaces whole blocks, so a
    /// write that starts or ends inside one is widened to the block edges
    /// with the bytes already there.
    ///
    /// On an error the write may have been applied in part.
    pub fn pwrite_within(
        &mut self,
        ino: Ino,
        off: u64,
        data: &[u8],
        mtime: u64,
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
            done is Ok ==> !final(self).failed() && pwrite(old(self)@, ino, off, data@, mtime) == Ok::<Tree, Error>(
                final(self)@,
            ),
    {
        let size = self.size(ino)?;
        if data.len() as u64 > FILE_MAX || off > FILE_MAX - data.len() as u64 {
            return Err(StoreError::Fs(Error::TooBig));
        }
        let ghost before = self@;
        let ghost was = before[ino].data();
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
            let head = self.read(ino, start, (off - start) as usize)?;
            let tail = self.read(ino, end, (stop - end) as usize)?;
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
                file_at(before, ino) is Ok,
                was == before[ino].data(),
                whole@ == run,
                done <= run.len(),
                start + run.len() <= FILE_MAX,
                done == 0 ==> self@ == before,
                done > 0 ==> self@ == before.insert(
                    ino,
                    with_data(before[ino], spliced(was, start as nat, run.take(done as int)), mtime),
                ),
            decreases run.len() - done,
        {
            let rest = slice_subrange(whole, done, whole.len());
            let ghost now = self@;
            let n = self.write_run_within(ino, start + done as u64, rest, mtime, Ghost(allowed))?;
            proof {
                let piece = rest@.take(n as int);
                assert(run.take(done as int) + piece =~= run.take(done + n));
                assert(run.take(0) =~= Seq::<u8>::empty());
                spliced_in_pieces(was, start as nat, run.take(done as int), piece);
                assert(self@ =~= before.insert(
                    ino,
                    with_data(before[ino], spliced(was, start as nat, run.take(done + n)), mtime),
                ));
            }
            done += n;
        }
        assert(run.take(run.len() as int) =~= run);
        Ok(())
    }

    /// Sets the size of a file. The tree shrinks a file only to a block
    /// edge, so a cut inside a block cuts at the block's start and writes
    /// the kept part of the block back.
    ///
    /// On an error the cut may have been applied without the write.
    pub fn ptruncate_within(
        &mut self,
        ino: Ino,
        len: u64,
        mtime: u64,
        Ghost(allowed): Ghost<spec_fn(Crashed) -> bool>,
    ) -> (done: Result<(), StoreError>)
        requires
            old(self).inv(),
            forall|c: Crashed|
                (recovered(c) == Some(old(self).durable()) || recovered(c) == Some(
                    old(self).durable() + old(self).flushing(),
                )) ==> #[trigger] allowed(c),
        ensures
            final(self).inv(),
            !final(self).failed() ==> final(self).durable() == old(self).durable() && final(self).flushing() == old(
                self,
            ).flushing(),
            done is Ok ==> !final(self).failed() && ptruncate(old(self)@, ino, len, mtime) == Ok::<Tree, Error>(
                final(self)@,
            ),
    {
        let size = self.size(ino)?;
        if len > FILE_MAX {
            return Err(StoreError::Fs(Error::TooBig));
        }
        let kept = len % BLOCK;
        if len >= size || kept == 0 {
            return self.mutate(&Op::Truncate { ino, len, mtime });
        }
        let ghost was = self@[ino].data();
        let floor = len - kept;
        proof {
            cut_is_aligned_cut_and_write(was, len as nat);
            assert(block_floor(len as nat) == floor) by (nonlinear_arith)
                requires
                    floor == len - len % BLOCK,
            ;
        }
        let edge = self.read(ino, floor, kept as usize)?;
        self.mutate(&Op::Truncate { ino, len: floor, mtime })?;
        let ghost cut = self@;
        self.pwrite_within(ino, floor, edge.as_slice(), mtime, Ghost(allowed))?;
        assert(self@ =~= old(self)@.insert(ino, with_data(old(self)@[ino], was.subrange(0, len as int), mtime)));
        Ok(())
    }

    /// `pwrite_within` under the tightest contract.
    pub fn pwrite(&mut self, ino: Ino, off: u64, data: &[u8], mtime: u64) -> (done: Result<(), StoreError>)
        requires
            old(self).inv(),
            data.len() > 0,
        ensures
            final(self).inv(),
            done is Ok ==> pwrite(old(self)@, ino, off, data@, mtime) == Ok::<Tree, Error>(final(self)@),
    {
        let ghost (durable, flushing) = (self.durable(), self.flushing());
        self.pwrite_within(
            ino,
            off,
            data,
            mtime,
            Ghost(|c: Crashed| recovered(c) == Some(durable) || recovered(c) == Some(durable + flushing)),
        )
    }

    /// `ptruncate_within` under the tightest contract.
    pub fn ptruncate(&mut self, ino: Ino, len: u64, mtime: u64) -> (done: Result<(), StoreError>)
        requires
            old(self).inv(),
        ensures
            final(self).inv(),
            done is Ok ==> ptruncate(old(self)@, ino, len, mtime) == Ok::<Tree, Error>(final(self)@),
    {
        let ghost (durable, flushing) = (self.durable(), self.flushing());
        self.ptruncate_within(
            ino,
            len,
            mtime,
            Ghost(|c: Crashed| recovered(c) == Some(durable) || recovered(c) == Some(durable + flushing)),
        )
    }
}

} // verus!
