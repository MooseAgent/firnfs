//! writers held to what the device takes. a commit flushes all that was
//! written before it, by anyone, so an fsync waits for what piles up.
//!
//! a window, as a network has: so many bytes may be unflushed, and each
//! flush that lands lets the next ones in. how long it took sizes it

use std::sync::atomic::{AtomicBool, AtomicU32, AtomicU64, Ordering::Relaxed};
use std::sync::{Condvar, Mutex, MutexGuard, PoisonError};
use std::time::{Duration, Instant};

/// what a window may take the device, in seconds
const PILE: f64 = 0.05;

/// never narrower: half of it still tells how fast the device is, so no
/// stall leaves a window that stays small
const LEAST: u64 = 8 << 20;
const FIRST: u64 = 128 << 20;

/// change of the window by one flush, at most. a disk with a limit is
/// fast for a moment after a pause, and one slow flush may be chance
const WIDER: f64 = 1.25;
const NARROWER: f64 = 0.25;

/// a write up to this may go a little over: it adds next to nothing, and
/// would wait as long as a large one
const SMALL: u64 = 64 << 10;

/// longest wait of one write: other requests come to its thread too
const WAIT: Duration = Duration::from_millis(250);

pub struct Pace {
    /// bytes so far, and of those in a flush that began, or landed
    written: AtomicU64,
    begun: AtomicU64,
    landed: AtomicU64,
    window: AtomicU64,
    /// writes that wait now
    held: AtomicU32,
    /// since when a flush is under way
    since: Mutex<Instant>,
    room: Condvar,
    /// half a window waits for a flush to begin
    ripe: AtomicBool,
    ripened: Condvar,
}

impl Default for Pace {
    fn default() -> Pace {
        Pace {
            written: AtomicU64::new(0),
            begun: AtomicU64::new(0),
            landed: AtomicU64::new(0),
            window: AtomicU64::new(FIRST),
            held: AtomicU32::new(0),
            since: Mutex::new(Instant::now()),
            room: Condvar::new(),
            ripe: AtomicBool::new(false),
            ripened: Condvar::new(),
        }
    }
}

impl Pace {
    fn since(&self) -> MutexGuard<'_, Instant> {
        self.since.lock().unwrap_or_else(PoisonError::into_inner)
    }

    /// false: the window is full
    fn enter(&self, len: u64) -> bool {
        let window = self.window.load(Relaxed);
        let window = window + if len <= SMALL { window / 8 } else { 0 };
        let landed = self.landed.load(Relaxed);
        let open = self.written.load(Relaxed) - landed <= window;
        if open {
            self.written.fetch_add(len, Relaxed);
        }
        open
    }

    /// before a write of `len`, with no lock held
    pub fn admit(&self, len: usize) {
        let len = len as u64;
        if !self.enter(len) {
            self.held.fetch_add(1, Relaxed);
            let (_order, late) = (self.room)
                .wait_timeout_while(self.since(), WAIT, |_| !self.enter(len))
                .unwrap_or_else(PoisonError::into_inner);
            if late.timed_out() {
                self.written.fetch_add(len, Relaxed);
            }
            self.held.fetch_sub(1, Relaxed);
        }
        // one half lands while the other fills
        let waits = self.written.load(Relaxed) - self.begun.load(Relaxed);
        if waits > self.window.load(Relaxed) / 2 && !self.ripe.swap(true, Relaxed) {
            let _order = self.since();
            self.ripened.notify_one();
        }
    }

    pub fn holds(&self) -> bool {
        self.held.load(Relaxed) > 0
    }

    /// true: a flush is due before `until`
    pub fn ripens(&self, until: Instant) -> bool {
        let left = until.saturating_duration_since(Instant::now());
        let ripe = |_: &mut Instant| !self.ripe.load(Relaxed);
        drop((self.ripened).wait_timeout_while(self.since(), left, ripe));
        self.ripe.load(Relaxed)
    }

    pub fn flushes(&self) {
        *self.since() = Instant::now();
        self.begun.store(self.written.load(Relaxed), Relaxed);
        self.ripe.store(false, Relaxed);
    }

    pub fn lands(&self) {
        let since = self.since();
        let begun = self.begun.load(Relaxed);
        let bytes = begun - self.landed.swap(begun, Relaxed);
        let window = self.window.load(Relaxed);
        self.window
            .store(sized(window, bytes, since.elapsed()), Relaxed);
        self.room.notify_all();
    }

    /// device refused: so is every write from here on, and none waits
    pub fn over(&self) {
        let _order = self.since();
        self.window.store(u64::MAX / 2, Relaxed);
        self.room.notify_all();
    }
}

/// next window, after a flush of so many bytes. a small one says little:
/// only that far too much was let in, if it took too long all the same
fn sized(window: u64, bytes: u64, took: Duration) -> u64 {
    let took = took.as_secs_f64();
    if bytes < window / 2 && (bytes < LEAST / 2 || took < PILE) {
        return window;
    }
    let (now, fits) = (window as f64, bytes as f64 * PILE / took.max(1e-6));
    (fits.clamp(now * NARROWER, now * WIDER) as u64).max(LEAST)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// windows, flush by flush, on a device of so many bytes a second
    fn windows(first: u64, rate: f64, latency: f64) -> impl Iterator<Item = u64> {
        std::iter::successors(Some(first), move |&window| {
            let bytes = window / 2 + 1;
            let took = Duration::from_secs_f64(latency + bytes as f64 / rate);
            Some(sized(window, bytes, took))
        })
    }

    #[test]
    fn a_window_finds_its_device_from_anywhere() {
        for rate in [1e8, 1e9, 1e10] {
            for first in [LEAST, FIRST, 100 * FIRST] {
                let window = windows(first, rate, 1e-4).nth(40).unwrap() as f64;
                let least = (rate * PILE).max(LEAST as f64);
                assert!(window >= 0.9 * least, "{first} at {rate}: {window}");
                assert!(window <= 1.3 * least, "{first} at {rate}: {window}");
            }
        }
    }

    #[test]
    fn a_stall_is_made_good() {
        let stalled = sized(FIRST, FIRST, Duration::from_secs(60));
        assert!(stalled < FIRST);
        let flushes = windows(stalled, 1e10, 1e-4).position(|window| window >= FIRST);
        assert!(flushes.unwrap() < 10);
    }

    #[test]
    fn a_small_flush_says_little() {
        let long = Duration::from_secs(1);
        assert_eq!(sized(FIRST, 4096, long), FIRST);
        assert_eq!(sized(FIRST, 4096, Duration::from_micros(1)), FIRST);
        assert!(sized(FIRST, LEAST, long) < FIRST);
    }

    #[test]
    fn nothing_waits_for_a_device_that_is_gone() {
        let pace = Pace::default();
        pace.admit(2 * FIRST as usize);
        pace.over();
        let start = Instant::now();
        (0..1000).for_each(|_| pace.admit(1 << 20));
        assert!(start.elapsed() < WAIT);
    }
}
