//! where the threads that serve requests stop between two of them, for
//! another process to go on in their place

use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::{Condvar, Mutex, MutexGuard};
use std::time::Duration;

#[derive(Default)]
pub(crate) struct Gate {
    shut: AtomicBool,
    /// who stopped at it
    stopped: Mutex<Vec<bool>>,
    moved: Condvar,
}

impl Gate {
    fn stopped(&self) -> MutexGuard<'_, Vec<bool>> {
        self.stopped
            .lock()
            .unwrap_or_else(|poisoned| poisoned.into_inner())
    }

    /// before anyone comes by
    pub fn expects(&self, threads: usize) {
        self.stopped().resize(threads, false);
    }

    pub fn is_shut(&self) -> bool {
        self.shut.load(Ordering::Acquire)
    }

    /// waits here while it is shut
    pub fn pass(&self, who: usize) {
        if !self.is_shut() {
            return;
        }
        let mut stopped = self.stopped();
        stopped[who] = true;
        self.moved.notify_all();
        while self.is_shut() {
            stopped = (self.moved.wait(stopped)).unwrap_or_else(|poisoned| poisoned.into_inner());
        }
        stopped[who] = false;
    }

    pub fn shut(&self, shut: bool) {
        self.shut.store(shut, Ordering::Release);
        // whoever is about to wait has the lock, or sees it
        drop(self.stopped());
        self.moved.notify_all();
    }

    /// up to `patience` for one more to stop. those who have not yet
    pub fn missing(&self, patience: Duration) -> Vec<usize> {
        let missing = |stopped: &Vec<bool>| -> Vec<usize> {
            (0..stopped.len()).filter(|who| !stopped[*who]).collect()
        };
        let stopped = self.stopped();
        if missing(&stopped).is_empty() {
            return Vec::new();
        }
        let waited = self.moved.wait_timeout(stopped, patience);
        missing(&waited.unwrap_or_else(|poisoned| poisoned.into_inner()).0)
    }
}
