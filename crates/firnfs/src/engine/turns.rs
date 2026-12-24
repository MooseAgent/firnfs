//! one batch is in flight at a time, so its owner has the turn. a commit
//! needs no turn, only flushes that begin after it came, by anyone: with
//! a turn to wait for it could lose the race for it again and again

use std::sync::{Condvar, Mutex, MutexGuard, PoisonError};

#[derive(Default)]
pub struct Turns {
    now: Mutex<Now>,
    over: Condvar,
}

#[derive(Default)]
struct Now {
    taken: bool,
    flushing: bool,
    /// flushes so far, and the last one that left nothing out
    landed: u64,
    whole: u64,
    /// who waits, and who of them for the turn itself
    waiting: u32,
    first: u32,
}

/// ends when dropped
pub struct Turn<'a>(&'a Turns);

impl Turns {
    fn now(&self) -> MutexGuard<'_, Now> {
        self.now.lock().unwrap_or_else(PoisonError::into_inner)
    }

    fn wait<'a>(&self, mut now: MutexGuard<'a, Now>) -> MutexGuard<'a, Now> {
        now.waiting += 1;
        let mut now = (self.over.wait(now)).unwrap_or_else(PoisonError::into_inner);
        now.waiting -= 1;
        now
    }

    /// for work no other does. goes before flushes: they come without end
    pub fn take(&self) -> Turn<'_> {
        let mut now = self.now();
        now.first += 1;
        while now.taken {
            now = self.wait(now);
        }
        now.first -= 1;
        now.taken = true;
        Turn(self)
    }

    /// number of the newest flush that began
    pub fn begun(&self) -> u64 {
        let now = self.now();
        now.landed + now.flushing as u64
    }

    /// to flush in. none: what was there after flush `since` began is on
    /// the device. a flush may leave out unhashed data, the next takes it
    pub fn flush(&self, since: u64) -> Option<Turn<'_>> {
        let mut now = self.now();
        while now.whole <= since && now.landed < since + 2 {
            if !now.taken && now.first == 0 {
                now.taken = true;
                now.flushing = true;
                return Some(Turn(self));
            }
            now = self.wait(now);
        }
        None
    }
}

impl Turn<'_> {
    pub fn landed(self, whole: bool) {
        let mut now = self.0.now();
        now.landed += 1;
        if whole {
            now.whole = now.landed;
        }
    }
}

impl Drop for Turn<'_> {
    fn drop(&mut self) {
        let mut now = self.0.now();
        now.taken = false;
        now.flushing = false;
        if now.waiting > 0 {
            self.0.over.notify_all();
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::sync::atomic::{AtomicBool, AtomicU64, Ordering::SeqCst};
    use std::thread;

    /// numbers given to changes: up to which they are applied, left out
    /// by the last flush, and on the device
    #[derive(Default)]
    struct Device {
        turns: Turns,
        applied: AtomicU64,
        left: AtomicU64,
        landed: AtomicU64,
    }

    impl Device {
        /// every flush leaves out what is new, as beside a stream
        fn flush(&self, since: u64) -> bool {
            let Some(turn) = self.turns.flush(since) else {
                return false;
            };
            let taken = self.left.swap(self.applied.load(SeqCst), SeqCst);
            thread::yield_now();
            self.landed.store(taken, SeqCst);
            turn.landed(false);
            true
        }
    }

    #[test]
    fn a_commit_waits_for_what_came_before_it_and_no_more() {
        let (device, over) = (Device::default(), AtomicBool::new(false));
        thread::scope(|threads| {
            // these never stop taking turns
            for _ in 0..2 {
                threads.spawn(|| {
                    while !over.load(SeqCst) {
                        device.flush(device.turns.begun());
                    }
                });
            }
            let commits = (0..4).map(|_| {
                threads.spawn(|| {
                    for _ in 0..2000 {
                        let own = device.applied.fetch_add(1, SeqCst) + 1;
                        let since = device.turns.begun();
                        while device.flush(since) {}
                        assert!(device.landed.load(SeqCst) >= own);
                    }
                })
            });
            commits
                .collect::<Vec<_>>()
                .into_iter()
                .for_each(|thread| thread.join().unwrap());
            // comes to its turn beside them
            (0..100).for_each(|_| drop(device.turns.take()));
            over.store(true, SeqCst);
        });
    }

    #[test]
    fn a_whole_flush_is_enough() {
        let turns = Turns::default();
        let since = turns.begun();
        turns.flush(since).unwrap().landed(true);
        assert!(turns.flush(since).is_none());
        // refused: it does not count
        let since = turns.begun();
        drop(turns.flush(since));
        assert!(turns.flush(since).is_some());
    }
}
