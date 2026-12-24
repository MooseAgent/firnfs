//! what happens beside requests: commits, and the log's second copy

use super::turns::Turn;
use super::{release_freed, Engine, State};
use crate::log::say;
use firn_core::store::{StoreError, Ticket, TWIN_STEP};
use std::sync::atomic::Ordering;
use std::sync::Arc;
use std::thread;
use std::time::{Duration, Instant};

/// intervals without a commit until the log is completed at rest
const QUIET: u32 = 20;

/// copy steps in one interval, while changes arrive and at rest
const STEPS: u32 = 4;
const STEPS_AT_REST: u32 = 32;

impl Engine {
    pub fn turn(&self) -> Turn<'_> {
        self.turns.take()
    }

    /// flush waits without `state`
    fn land(&self, ticket: Ticket) -> Result<(), StoreError> {
        let flushed = ticket.wait();
        self.lock().store.settle(flushed)
    }

    /// what was there before flush `since` ended. false: it is on the
    /// device already
    fn flush(&self, since: u64) -> Result<bool, StoreError> {
        let Some(turn) = self.turns.flush(since) else {
            return Ok(false);
        };
        // lock is let go of before the match
        let ticket = self.lock().store.seal()?;
        let whole = match ticket {
            Some(ticket) => {
                self.pace.flushes();
                let whole = !ticket.partial();
                self.land(ticket)?;
                self.pace.lands();
                whole
            }
            None => {
                self.pace.rests();
                true
            }
        };
        turn.landed(whole);
        Ok(true)
    }

    pub fn commit(&self) -> Result<(), StoreError> {
        let since = self.turns.begun();
        while self.flush(since)? {}
        if self.view().due() {
            // awake already, or at it
            let _ = self.due.try_send(());
        }
        Ok(())
    }

    /// some more of the log's second copy. false: complete
    fn twin(&self) -> Result<bool, StoreError> {
        let _turn = self.turn();
        let (log, copy) = self.view().store.next_twin();
        for at in [log, copy] {
            self.reader.warm(at, TWIN_STEP as usize);
        }
        let mut state = self.lock();
        let more = state.store.twin()?;
        if more && state.store.rotten() {
            state.renew_log()?;
        }
        Ok(more)
    }

    /// true: nothing long begins any more
    pub fn leave(&self, leaving: bool) {
        self.leaving.store(leaving, Ordering::Relaxed);
    }

    /// everything committed, the log twice on the image and known to be:
    /// what goes wrong with the image after this is told as damage
    pub fn rest(&self) -> Result<(), StoreError> {
        self.leave(true);
        self.commit()?;
        while self.twin()? {}
        self.settle_log()
    }

    pub(super) fn settle_log(&self) -> Result<(), StoreError> {
        let _turn = self.turn();
        let ticket = self.lock().store.rest()?;
        ticket.map_or(Ok(()), |ticket| self.land(ticket))
    }

    /// each interval. `pause`: length of the log, and since how many
    fn tend(&self, pause: &mut (u64, u32)) -> Result<(), StoreError> {
        self.commit()?;
        let len = self.view().store.committed();
        *pause = match *pause {
            (was, since) if was == len => (len, since.saturating_add(1)),
            _ => (len, 0),
        };
        let quiet = pause.1 >= QUIET;
        if pause.1 == QUIET {
            release_freed();
        }
        let steps = match quiet {
            true => STEPS_AT_REST,
            false => STEPS,
        };
        for _ in 0..steps {
            let left = self.view().store.untwinned();
            // small pieces while busy would write the same block over and over
            if left == 0 || (left < TWIN_STEP && !quiet) {
                break;
            }
            self.twin()?;
        }
        match quiet && self.view().store.untwinned() == 0 {
            true => self.settle_log(),
            false => Ok(()),
        }
    }

    pub(super) fn spawn_upkeep(self: &Arc<Self>, every: Duration) {
        let engine = Arc::downgrade(self);
        let pace = self.pace.clone();
        let (mut pause, mut next) = ((0, 0), Instant::now() + every);
        thread::spawn(move || loop {
            let early = pace.ripens(next);
            let Some(engine) = engine.upgrade() else {
                return;
            };
            let done = if early && Instant::now() < next {
                engine.commit()
            } else {
                let done = engine.tend(&mut pause);
                next = Instant::now() + every;
                done
            };
            if let Err(e) = done {
                pace.over();
                say(&format!(
                    "{}: every change from here on fails, reads go on. mount again once the device is well",
                    engine.cause(&e)
                ));
                return;
            }
        });
    }
}

impl State {
    fn renew_log(&mut self) -> Result<(), StoreError> {
        say("the metadata log was damaged on the image: writing it anew from memory");
        self.checkpoint()?;
        if self.store.rotten() {
            say("there is no room to write the log anew: unmount, and the next mount repairs it from its second copy");
        }
        Ok(())
    }
}
