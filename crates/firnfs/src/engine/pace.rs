//! writers held to what the device takes. a commit flushes all that was
//! written before it, by anyone, so an fsync waits for what piles up

use std::sync::atomic::{AtomicU32, AtomicU64, Ordering};
use std::sync::{Mutex, MutexGuard, PoisonError};
use std::thread;
use std::time::{Duration, Instant};

/// what may pile up, as time the device needs for it: a flush takes
/// about as long. a small pile keeps a fast one no longer busy
const PILE: f64 = 0.1;
const SMALL: (f64, f64) = (32e6, 0.2);

/// fewer bytes say nothing of the rate. more do if there was that much
/// work for the device, in seconds, or if it took that long
const TELLING: f64 = 2e6;
const WORK: (f64, f64) = (0.02, 0.1);

/// most the rate goes up by from one flush to the next: a disk with a
/// limit is fast for a moment after a pause
const RISE: f64 = 1.25;

/// taken for the rate until one was seen
const GUESS: u64 = 1 << 30;

/// longest wait of one write: other requests come to its queue too.
/// only a slow device makes it that long
const WAIT: Duration = Duration::from_millis(250);

pub struct Pace {
    written: AtomicU64,
    /// of those, on the device
    flushed: AtomicU64,
    /// bytes a second
    rate: AtomicU64,
    /// when the device has time for the next write
    next: Mutex<Instant>,
    /// writes that wait now
    held: AtomicU32,
    /// one at a time
    under_way: Mutex<Option<Flush>>,
}

struct Flush {
    upto: u64,
    bytes: u64,
    start: Instant,
}

impl Default for Pace {
    fn default() -> Pace {
        Pace {
            written: AtomicU64::new(0),
            flushed: AtomicU64::new(0),
            rate: AtomicU64::new(GUESS),
            next: Mutex::new(Instant::now()),
            held: AtomicU32::new(0),
            under_way: Mutex::default(),
        }
    }
}

impl Pace {
    fn under_way(&self) -> MutexGuard<'_, Option<Flush>> {
        self.under_way
            .lock()
            .unwrap_or_else(PoisonError::into_inner)
    }

    /// a flush that takes long says so before it lands
    fn rate(&self) -> f64 {
        let rate = self.rate.load(Ordering::Relaxed) as f64;
        match &*self.under_way() {
            Some(flush) => {
                let bytes = (flush.bytes as f64).max(TELLING);
                rate.min(bytes / flush.start.elapsed().as_secs_f64())
            }
            None => rate,
        }
    }

    /// before a write of `len`, with no lock held
    pub fn admit(&self, len: usize) {
        let len = len as u64;
        let written = self.written.fetch_add(len, Ordering::Relaxed) + len;
        let rate = self.rate();
        let piled = written.saturating_sub(self.flushed.load(Ordering::Relaxed)) as f64;
        let most = (rate * PILE).max(SMALL.0.min(rate * SMALL.1));
        if piled <= most {
            return;
        }
        // twice the pile, half the rate: it may have been a faster device
        let taken = Duration::from_secs_f64(len as f64 / rate * piled / most);
        let now = Instant::now();
        let wait = {
            let mut next = self.next.lock().unwrap_or_else(PoisonError::into_inner);
            let turn = (*next).max(now);
            *next = turn + taken;
            turn - now
        };
        self.held.fetch_add(1, Ordering::Relaxed);
        thread::sleep(wait.min(WAIT));
        self.held.fetch_sub(1, Ordering::Relaxed);
    }

    pub fn holds(&self) -> bool {
        self.held.load(Ordering::Relaxed) > 0
    }

    pub fn flushes(&self) {
        let upto = self.written.load(Ordering::Relaxed);
        *self.under_way() = Some(Flush {
            upto,
            bytes: upto - self.flushed.load(Ordering::Relaxed),
            start: Instant::now(),
        });
    }

    pub fn landed(&self) {
        let Some(flush) = self.under_way().take() else {
            return;
        };
        self.flushed.store(flush.upto, Ordering::Relaxed);
        let rate = self.rate.load(Ordering::Relaxed) as f64;
        let (bytes, took) = (flush.bytes as f64, flush.start.elapsed().as_secs_f64());
        if bytes < TELLING || bytes < rate * WORK.0 && took < WORK.1 {
            return;
        }
        // far too high does harm at once, too low is soon made good
        let seen = bytes / took;
        let rate = ((rate.min(4.0 * seen) + seen) / 2.0).min(RISE * rate);
        self.rate.store(rate as u64 + 1, Ordering::Relaxed);
    }
}
