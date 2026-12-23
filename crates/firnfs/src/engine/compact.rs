//! a shorter log, built while requests go on. they wait only for its
//! pieces to be written, one at a time, and for the switch to it

use super::{Engine, State};
use crate::log::say;
use firn_core::store::{Draft, StoreError};
use firn_fuse::Kernel;
use std::sync::atomic::Ordering;
use std::sync::mpsc::Receiver;
use std::sync::Arc;
use std::thread;
use std::time::Instant;

/// changes a new log may lack, in bytes: requests wait while they are
/// added, about 1 ms for these
const ENOUGH: usize = 64 << 10;

const NICE: libc::c_int = 10;

/// each finds less to add than the one before, or changes come too fast
const ROUNDS: usize = 8;

impl Engine {
    /// `due`: a commit found the log worth it
    pub(super) fn spawn_compactor(self: &Arc<Self>, due: Receiver<()>) {
        let engine = Arc::downgrade(self);
        thread::spawn(move || {
            // SAFETY: plain call. requests come first where cores are few
            unsafe { libc::setpriority(libc::PRIO_PROCESS, 0, NICE) };
            // ends with the engine: that holds the sender
            while due.recv().is_ok() {
                let Some(engine) = engine.upgrade() else {
                    return;
                };
                if !engine.view().due() {
                    continue;
                }
                let _long = engine.kernel.get().map(Kernel::long_work);
                // a device that failed is told of by the next commit
                if let Err(e) = engine.compact() {
                    engine.lock().uncompacted(e);
                }
            }
        });
    }

    fn park(&self, draft: &Draft) -> Result<(), StoreError> {
        loop {
            let _turn = self.turn();
            if self.leaving.load(Ordering::Relaxed) {
                return Err(StoreError::Overtaken);
            }
            if !self.lock().store.park(draft)? {
                return Ok(());
            }
        }
    }

    fn compact(&self) -> Result<(), StoreError> {
        let (plan, released, unlogged) = {
            let mut state = self.lock();
            let plan = state.store.plan().ok_or(StoreError::Io)?;
            (plan, state.released, state.unlogged)
        };
        let mut draft = plan.build()?;
        self.park(&draft)?;
        for _ in 0..ROUNDS {
            if self.view().store.missed() <= ENOUGH {
                break;
            }
            let behind = self.lock().store.advance(draft)?;
            draft = behind.catch_up()?;
            self.park(&draft)?;
        }
        // on the device before requests have to wait for what is left
        self.commit()?;
        self.settle_log()?;
        let _turn = self.turn();
        let mut state = self.lock();
        let start = Instant::now();
        let old = {
            let _alone = self.epoch.write();
            state.store.adopt(draft)?
        };
        state.released = state.released.saturating_sub(released);
        state.unlogged = state.unlogged.saturating_sub(unlogged);
        state.pause(start);
        drop(state);
        drop(old);
        Ok(())
    }
}

impl State {
    pub(super) fn uncompacted(&mut self, e: StoreError) {
        if e == StoreError::BadPlan {
            say("the log could not be compacted, a bug in the checkpoint planner: no data is lost, but writes fail once the log is full");
        }
        if matches!(e, StoreError::BadPlan | StoreError::LogFull) {
            // until something changes there is no use in another
            self.stuck = self.store.committed();
            self.released = 0;
        }
    }
}
