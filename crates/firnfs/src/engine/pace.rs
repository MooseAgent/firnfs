//! writers held to what the device takes. a commit flushes all that was
//! written before it, by anyone, so an fsync waits for what piles up.
//!
//! a window, as a network has: so many bytes may be unflushed, and each
//! flush that lands lets the next ones in. how long it took sizes it

use std::sync::atomic::{AtomicBool, AtomicU64, Ordering::Relaxed};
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
    now: Mutex<Now>,
    room: Condvar,
    /// half a window waits for a flush to begin
    ripe: AtomicBool,
    ripened: Condvar,
}

struct Now {
    /// when the flush under way did
    begun: Instant,
    /// when a write last had to wait
    held: Option<Instant>,
}

impl Default for Pace {
    fn default() -> Pace {
        Pace {
            written: AtomicU64::new(0),
            begun: AtomicU64::new(0),
            landed: AtomicU64::new(0),
            window: AtomicU64::new(FIRST),
            now: Mutex::new(Now {
                begun: Instant::now(),
                held: None,
            }),
            room: Condvar::new(),
            ripe: AtomicBool::new(false),
            ripened: Condvar::new(),
        }
    }
}

impl Pace {
    fn now(&self) -> MutexGuard<'_, Now> {
        self.now.lock().unwrap_or_else(PoisonError::into_inner)
    }

    /// written since `then`, which may have been read as newer
    fn since_then(&self, then: &AtomicU64) -> u64 {
        let then = then.load(Relaxed);
        self.written.load(Relaxed).saturating_sub(then)
    }

    /// false: the window is full
    fn enter(&self, len: u64) -> bool {
        let window = self.window.load(Relaxed);
        let window = window + if len <= SMALL { window / 8 } else { 0 };
        let open = self.since_then(&self.landed) <= window;
        if open {
            self.written.fetch_add(len, Relaxed);
        }
        open
    }

    /// one half lands while the other fills
    fn ripen(&self) {
        let half = self.window.load(Relaxed) / 2;
        if self.since_then(&self.begun) > half && !self.ripe.swap(true, Relaxed) {
            drop(self.now());
            self.ripened.notify_one();
        }
    }

    /// before a write of `len`. false: not yet. so many wait `before` it
    pub fn admits(&self, len: usize, before: usize) -> bool {
        let len = len as u64;
        let admits = (before == 0 || len <= SMALL) && self.enter(len);
        match admits {
            true => self.ripen(),
            false => self.now().held = Some(Instant::now()),
        }
        admits
    }

    /// waits until it does, with no lock held
    pub fn admit(&self, len: usize) {
        if self.admits(len, 0) {
            return;
        }
        let bytes = len as u64;
        let (mut now, late) = (self.room)
            .wait_timeout_while(self.now(), WAIT, |_| !self.enter(bytes))
            .unwrap_or_else(PoisonError::into_inner);
        now.held = Some(Instant::now());
        drop(now);
        match late.timed_out() {
            true => self.passes(len),
            false => self.ripen(),
        }
    }

    /// whatever the window says
    pub fn passes(&self, len: usize) {
        self.written.fetch_add(len as u64, Relaxed);
        self.ripen();
    }

    /// bytes the device takes in about a second
    pub fn second(&self) -> u64 {
        (self.window.load(Relaxed) as f64 / PILE) as u64
    }

    /// a write had to wait, this short a time ago
    pub fn held_within(&self, recent: Duration) -> bool {
        (self.now().held).is_some_and(|last| last.elapsed() < recent)
    }

    /// true: a flush is due before `until`
    pub fn ripens(&self, until: Instant) -> bool {
        let left = until.saturating_duration_since(Instant::now());
        let ripe = |_: &mut Now| !self.ripe.load(Relaxed);
        drop((self.ripened).wait_timeout_while(self.now(), left, ripe));
        self.ripe.load(Relaxed)
    }

    pub fn flushes(&self) {
        self.now().begun = Instant::now();
        self.begun.store(self.written.load(Relaxed), Relaxed);
        self.ripe.store(false, Relaxed);
    }

    pub fn lands(&self) {
        let now = self.now();
        let begun = self.begun.load(Relaxed);
        let bytes = begun - self.landed.swap(begun, Relaxed);
        let window = self.window.load(Relaxed);
        self.window
            .store(sized(window, bytes, now.begun.elapsed()), Relaxed);
        self.room.notify_all();
    }

    /// nothing to flush: what was let in was refused, or changed nothing
    pub fn rests(&self) {
        let _order = self.now();
        let written = self.written.load(Relaxed);
        self.begun.store(written, Relaxed);
        self.landed.store(written, Relaxed);
        self.ripe.store(false, Relaxed);
        self.room.notify_all();
    }

    /// device refused: so is every write from here on, and none waits
    pub fn over(&self) {
        let _order = self.now();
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
    fn refused_writes_do_not_fill_the_window() {
        let pace = Pace::default();
        while pace.admits(1 << 20, 0) {}
        assert!(pace.ripens(Instant::now()));
        pace.rests();
        assert!(!pace.ripens(Instant::now()));
        assert!(pace.admits(1 << 20, 0));
        assert!(!pace.admits(1 << 20, 1), "went ahead of one that waits");
        assert!(pace.admits(4096, 1));
    }

    #[test]
    fn nothing_waits_for_a_device_that_is_gone() {
        let pace = Pace::default();
        pace.admit(2 * FIRST as usize);
        pace.over();
        let start = Instant::now();
        (0..1000).for_each(|_| assert!(pace.admits(1 << 20, 0)));
        assert!(start.elapsed() < WAIT);
    }
}
