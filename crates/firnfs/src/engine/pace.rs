//! writers held to what the device takes. a commit flushes all that was
//! written before it, by anyone, so an fsync waits for what piles up

use std::sync::atomic::{AtomicU32, AtomicU64, Ordering};
use std::sync::{Condvar, Mutex, MutexGuard, PoisonError};
use std::thread;
use std::time::{Duration, Instant};

/// what may pile up: this long at the device's rate, and at least that
/// much. a flush then takes about as long
const PILE: (Duration, u64) = (Duration::from_millis(50), 32 << 20);

/// a smaller flush says little of the rate
const TELLING: u64 = 8 << 20;

/// taken for the rate until one was seen
const GUESS: u64 = 1 << 30;

/// longest wait of one write: other requests come to its queue too
const WAIT: Duration = Duration::from_millis(50);

pub struct Pace {
    written: AtomicU64,
    /// of those, on the device
    flushed: AtomicU64,
    /// bytes a second
    rate: AtomicU64,
    /// when the device has time for the next write
    next: Mutex<Instant>,
    /// enough for a flush, and nobody asked for one yet
    enough: Mutex<bool>,
    more: Condvar,
    /// that wait for a commit
    callers: AtomicU32,
}

pub struct Flush {
    upto: u64,
    start: Instant,
}

impl Default for Pace {
    fn default() -> Pace {
        Pace {
            written: AtomicU64::new(0),
            flushed: AtomicU64::new(0),
            rate: AtomicU64::new(GUESS),
            next: Mutex::new(Instant::now()),
            enough: Mutex::default(),
            more: Condvar::new(),
            callers: AtomicU32::new(0),
        }
    }
}

impl Pace {
    /// before a write of `len`, with no lock held
    pub fn admit(&self, len: usize) {
        let len = len as u64;
        let written = self.written.fetch_add(len, Ordering::Relaxed) + len;
        let rate = self.rate.load(Ordering::Relaxed);
        let piled = written.saturating_sub(self.flushed.load(Ordering::Relaxed));
        let most = ((rate as f64 * PILE.0.as_secs_f64()) as u64).max(PILE.1);
        // the device should not run dry between two flushes
        if piled > most / 2 && self.callers.load(Ordering::Relaxed) == 0 {
            let before = std::mem::replace(&mut *self.enough(), true);
            if !before {
                self.more.notify_one();
            }
        }
        if piled <= most {
            return;
        }
        // twice the pile, half the rate: it may have been a faster device
        let over = piled as f64 / most as f64;
        let now = Instant::now();
        let wait = {
            let mut next = self.next.lock().unwrap_or_else(PoisonError::into_inner);
            let turn = (*next).max(now);
            *next = turn + Duration::from_secs_f64(over * len as f64 / rate as f64);
            turn - now
        };
        thread::sleep(wait.min(WAIT));
    }

    fn enough(&self) -> MutexGuard<'_, bool> {
        self.enough.lock().unwrap_or_else(PoisonError::into_inner)
    }

    /// until the next commit nobody asked for
    pub fn pause(&self, every: Duration) {
        let paused = (self.more).wait_timeout_while(self.enough(), every, |enough| !*enough);
        *paused.unwrap_or_else(PoisonError::into_inner).0 = false;
    }

    /// `commit` by a caller who waits for it
    pub fn called<T>(&self, commit: impl FnOnce() -> T) -> T {
        self.callers.fetch_add(1, Ordering::Relaxed);
        let done = commit();
        self.callers.fetch_sub(1, Ordering::Relaxed);
        done
    }

    pub fn flush(&self) -> Flush {
        Flush {
            upto: self.written.load(Ordering::Relaxed),
            start: Instant::now(),
        }
    }

    pub fn landed(&self, flush: Flush) {
        let bytes = flush.upto - self.flushed.swap(flush.upto, Ordering::Relaxed);
        if bytes < TELLING {
            return;
        }
        let seen = (bytes as f64 / flush.start.elapsed().as_secs_f64()) as u64;
        let rate = self.rate.load(Ordering::Relaxed);
        self.rate.store((rate + seen) / 2 + 1, Ordering::Relaxed);
    }
}
