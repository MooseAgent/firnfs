//! a second copy of the committed log, in the half not in use. proofs
//! never rely on it: `heal` does, and takes only what the digest in
//! the head vouches for

use super::error::StoreError;
#[cfg(verus_keep_ghost)]
use super::recovered::*;
use super::store::*;
#[cfg(verus_keep_ghost)]
use crate::disk::Crashed;
use crate::disk::{read_vec, Disk};
#[cfg(verus_keep_ghost)]
use crate::model::SpecOp;
#[cfg(verus_keep_ghost)]
use crate::stored::SpecStoredOp;
use vstd::prelude::*;

verus! {

/// bytes one step copies. requests wait for a step
pub const TWIN_STEP: u64 = 0x2_0000;

#[verifier::external_body]
fn differ(a: &[u8], b: &[u8]) -> bool {
    a != b
}

impl<D: Disk> Store<D> {
    /// bytes of the committed log not compared with their copy yet
    pub fn untwinned(&self) -> u64 {
        self.head.len.saturating_sub(self.twinned)
    }

    /// where the next step reads and writes
    pub fn next_twin(&self) -> (u64, u64) {
        let (at, room) = (self.twinned, self.layout.room);
        match self.head.half {
            0 => (at, room.wrapping_add(at)),
            _ => (room.wrapping_add(at), at),
        }
    }

    /// what the device has of the committed log is not what went there.
    /// a checkpoint writes it anew from memory
    pub fn rotten(&self) -> bool {
        self.rotten
    }

    /// compares the next piece of the log with its copy, and copies it
    /// if they differ. false: none left, or a flush is out
    pub fn twin(&mut self) -> (done: Result<bool, StoreError>)
        requires
            old(self).inv(),
        ensures
            final(self).keeps(old(self)),
            final(self)@ == old(self)@,
            final(self).inv(),
            done is Ok ==> {
                &&& !final(self).failed()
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
        if self.flying || self.waiting || self.rotten || self.draft.is_some() || self.twinned >= self.head.len {
            return Ok(false);
        }
        proof {
            self.no_draft_rests(self.disk.model());
        }
        let left = self.head.len - self.twinned;
        let step = if left < TWIN_STEP {
            left
        } else {
            TWIN_STEP
        };
        let (from, to) = (self.log_at(self.head.half) + self.twinned, self.log_at(1 - self.head.half) + self.twinned);
        let Ok(piece) = read_vec(&self.disk, from, step as usize) else {
            self.rotten = true;
            return Ok(true);
        };
        let stale = match read_vec(&self.disk, to, step as usize) {
            Ok(there) => differ(there.as_slice(), piece.as_slice()),
            Err(_) => true,
        };
        if stale {
            let ghost idle = self.disk.model();
            let ghost written = idle.write(to as int, piece@);
            let ghost (sure, none) = (self.durable(), Seq::<SpecOp>::empty());
            proof {
                self.log_write_keeps_inv(to as int, piece@);
                assert(self.batch() =~= Seq::<SpecStoredOp>::empty());
                assert(self.flushing() =~= none);
                assert(sure + none =~= sure);
                self.crash_allowed(written, |c: Crashed| recovered(c) == Some(sure));
            }
            let ghost before = *self;
            if self.disk.write(to, piece.as_slice(), Ghost(|c: Crashed| recovered(c) == Some(sure))).is_err() {
                self.failed = true;
                proof {
                    self.log_write_failed(&before, to as int, piece@.len());
                }
                return Err(StoreError::Io);
            }
            self.loose = true;
            proof {
                self.log_write_keeps(&before, to as int, piece@);
                self.no_draft_rests(self.disk.model());
            }
        }
        self.twin.feed(piece.as_slice());
        self.twinned += step;
        if self.twinned == self.head.len && !self.twin.digest().same(&self.head.log) {
            self.rotten = true;
        }
        Ok(true)
    }

    /// once nothing is pending: a head that says all of the log arrived.
    /// later damage is then no torn batch to leave out. None: no need, or
    /// a commit has to come first
    pub fn rest(&mut self) -> (ticket: Result<Option<Ticket>, StoreError>)
        requires
            old(self).inv(),
        ensures
            final(self).keeps(old(self)),
            final(self)@ == old(self)@,
            final(self).inv(),
            ticket is Ok ==> {
                &&& !final(self).failed()
                &&& final(self)@ == old(self)@
                &&& final(self).durable() + final(self).flushing() == old(self).durable() + old(self).flushing()
                &&& final(self).pending() == old(self).pending()
            },
    {
        if self.failed {
            return Err(StoreError::Io);
        }
        let quiet = self.held.is_empty() && self.pend.is_empty();
        if self.flying || self.waiting || !quiet || self.head.seq >= u64::MAX - 1 {
            return Ok(None);
        }
        if self.head.safe == self.head.len && !self.loose {
            return Ok(None);
        }
        let ghost sure = self.durable();
        proof {
            Self::no_bytes_no_ops(self.held_ops@);
            Self::no_bytes_no_ops(self.pend_ops@);
            assert(self.queue() =~= Seq::<SpecStoredOp>::empty());
            assert(self.batch() =~= Seq::<SpecStoredOp>::empty());
            assert(self.flushing() =~= Seq::<SpecOp>::empty());
            assert(self.pending() =~= Seq::<SpecOp>::empty());
            assert(self.carried() =~= Seq::<SpecOp>::empty());
            assert(sure + Seq::<SpecOp>::empty() =~= sure);
        }
        if self.head.safe != self.head.len {
            let nothing: Vec<u8> = Vec::new();
            proof {
                let (body, half, len) = (self.disk.model().body, self.head.half, self.head.len);
                assert(self.held@ =~= Seq::<u8>::empty());
                assert(nothing@ =~= self.held@ + Seq::<u8>::empty());
                assert(log_in(body, half, len) + nothing@ =~= log_in(body, half, len));
            }
            self.propose(nothing.as_slice(), false, Ghost(|c: Crashed| recovered(c) == Some(sure)))?;
        }
        let ticket = self.ride(false);
        proof {
            assert(self.batch() =~= Seq::<SpecStoredOp>::empty());
            assert(self.queue() =~= Seq::<SpecStoredOp>::empty());
            assert(self.flushing() =~= Seq::<SpecOp>::empty());
            assert(self.pending() =~= Seq::<SpecOp>::empty());
        }
        Ok(Some(ticket))
    }
}

} // verus!
