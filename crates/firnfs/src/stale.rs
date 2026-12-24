//! what the kernel caches and must ask for again. a thread of its own
//! says so: the kernel may make the sender wait for a request

use firn_fuse::Kernel;
use std::collections::VecDeque;
use std::sync::{Condvar, Mutex, MutexGuard};
use std::time::Duration;

pub enum Stale {
    Name { dir: u64, name: Vec<u8> },
    Attr { id: u64 },
}

#[derive(Default)]
struct Queue {
    waiting: VecDeque<Stale>,
    /// one is on its way to the kernel
    sending: bool,
    stopped: bool,
}

#[derive(Default)]
pub struct Invalidations {
    queue: Mutex<Queue>,
    changed: Condvar,
}

impl Invalidations {
    fn queue(&self) -> MutexGuard<'_, Queue> {
        self.queue
            .lock()
            .unwrap_or_else(|poisoned| poisoned.into_inner())
    }

    pub fn add(&self, stale: Stale) {
        self.queue().waiting.push_back(stale);
        self.changed.notify_all();
    }

    /// for the thread
    pub fn send(&self, kernel: &Kernel) -> ! {
        let mut queue = self.queue();
        loop {
            let next = match queue.stopped {
                true => None,
                false => queue.waiting.pop_front(),
            };
            let Some(stale) = next else {
                queue = (self.changed.wait(queue)).unwrap_or_else(|poisoned| poisoned.into_inner());
                continue;
            };
            queue.sending = true;
            drop(queue);
            // failure: nothing cached, or unmounted, or the TTL ends it
            let _ = match stale {
                Stale::Name { dir, name } => kernel.forget_name(dir, &name),
                Stale::Attr { id } => kernel.forget_attr(id),
            };
            queue = self.queue();
            queue.sending = false;
            self.changed.notify_all();
        }
    }

    /// true: nothing is on its way, and what comes now stays here
    pub fn stop(&self, patience: Duration) -> bool {
        let mut queue = self.queue();
        queue.stopped = true;
        let waited = (self.changed).wait_timeout_while(queue, patience, |queue| queue.sending);
        !waited
            .unwrap_or_else(|poisoned| poisoned.into_inner())
            .1
            .timed_out()
    }

    pub fn go_on(&self) {
        self.queue().stopped = false;
        self.changed.notify_all();
    }

    pub fn take(&self) -> VecDeque<Stale> {
        std::mem::take(&mut self.queue().waiting)
    }
}
