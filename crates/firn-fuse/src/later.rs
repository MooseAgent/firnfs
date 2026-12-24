//! requests that cannot be served yet wait here, as data: a thread that
//! waited with one could not read the next, and that may be what it
//! waits for

use crate::session::MAX_BACKGROUND;
use std::collections::VecDeque;
use std::mem;
use std::sync::atomic::{AtomicUsize, Ordering::Relaxed};
use std::sync::{Condvar, Mutex, MutexGuard, PoisonError};
use std::time::{Duration, Instant};

/// between two looks at those that wait
pub(crate) const LOOK: Duration = Duration::from_millis(2);

/// so many may wait to be admitted, each with a buffer of its own: all
/// the kernel sends unasked, and as many again
const MOST: usize = 2 * MAX_BACKGROUND as usize;

pub(crate) struct Waiting {
    pub request: Vec<u8>,
    pub len: usize,
    pub came: Instant,
    pub admitted: bool,
}

#[derive(Default)]
pub(crate) struct Later {
    now: Mutex<Now>,
    moved: Condvar,
    /// not admitted yet, in order
    before: AtomicUsize,
}

#[derive(Default)]
struct Now {
    fresh: VecDeque<Waiting>,
    all: usize,
    /// buffers of served ones
    spare: Vec<Vec<u8>>,
    closed: bool,
}

impl Later {
    fn now(&self) -> MutexGuard<'_, Now> {
        self.now.lock().unwrap_or_else(PoisonError::into_inner)
    }

    fn until(&self, done: impl Fn(&Now) -> bool) -> MutexGuard<'_, Now> {
        (self.moved.wait_while(self.now(), |now| !done(now)))
            .unwrap_or_else(PoisonError::into_inner)
    }

    /// who comes now is behind so many
    pub fn before(&self) -> usize {
        self.before.load(Relaxed)
    }

    /// leaves another buffer in place of the request's
    pub fn add(&self, request: &mut Vec<u8>, len: usize, admitted: bool) {
        let mut now = self.until(|_| admitted || self.before() < MOST);
        self.before.fetch_add(!admitted as usize, Relaxed);
        let spare = now.spare.pop();
        let other = spare.unwrap_or_else(|| vec![0; request.len()]);
        now.fresh.push_back(Waiting {
            request: mem::replace(request, other),
            len,
            came: Instant::now(),
            admitted,
        });
        now.all += 1;
        self.moved.notify_all();
    }

    /// more of them, after a moment if some wait. false: no more come
    pub fn look(&self, waiting: &mut VecDeque<Waiting>) -> bool {
        let idle = |now: &mut Now| now.fresh.is_empty() && !now.closed;
        let mut now = match waiting.is_empty() {
            true => self.until(|now| !now.fresh.is_empty() || now.closed),
            false => {
                let now = self.moved.wait_timeout_while(self.now(), LOOK, idle);
                now.unwrap_or_else(PoisonError::into_inner).0
            }
        };
        waiting.append(&mut now.fresh);
        !(now.closed && waiting.is_empty())
    }

    pub fn admitted(&self) {
        self.before.fetch_sub(1, Relaxed);
        self.moved_on();
    }

    pub fn served(&self, request: Vec<u8>) {
        let mut now = self.now();
        now.all -= 1;
        now.spare.push(request);
        let unused = match now.all {
            0 => mem::take(&mut now.spare),
            _ => Vec::new(),
        };
        drop(now);
        drop(unused);
        self.moved.notify_all();
    }

    fn moved_on(&self) {
        // whoever is about to wait has the lock, or sees it
        drop(self.now());
        self.moved.notify_all();
    }

    /// until all are served
    pub fn empties(&self) {
        drop(self.until(|now| now.all == 0));
    }

    /// nobody adds any more
    pub fn close(&self) {
        self.now().closed = true;
        self.moved.notify_all();
    }
}
