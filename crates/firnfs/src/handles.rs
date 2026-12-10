//! What the kernel's node ids stand for.
//!
//! A directory is named by its volume and inode. Anything else is named by
//! its owner and inode: the volume that last changed it. A fork inherits
//! nodes with their owners, so a file no fork has changed has one name in
//! all of them, the kernel sees one inode, and its cached pages serve
//! every volume. The core proves that such a file is the same in each
//! (`model/lineage.rs`).

use firn_core::model::{Ino, Vol};
use firn_fuse::abi::ROOT_ID;
use firn_fuse::Errno;
use std::collections::HashMap;

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Key {
    /// The directory of volumes.
    Top,
    Node {
        vol: Vol,
        ino: Ino,
    },
}

/// A change that reached a file through a name that does not own it.
struct Break {
    key: Key,
    /// The name turned out to lie in a sealed volume.
    refused: bool,
}

pub struct Handles {
    ids: HashMap<Key, u64>,
    /// The key and how many lookups the kernel holds on it.
    held: HashMap<u64, (Key, u64)>,
    next: u64,
    /// By the thread that made the change. See `Handles::stale`.
    breaks: HashMap<u32, Break>,
}

/// Breaks left behind by callers that never came back are dropped once
/// this many have gathered.
const MAX_BREAKS: usize = 4096;

impl Default for Handles {
    fn default() -> Handles {
        Handles {
            ids: HashMap::from([(Key::Top, ROOT_ID)]),
            held: HashMap::from([(ROOT_ID, (Key::Top, 1))]),
            next: ROOT_ID + 1,
            breaks: HashMap::new(),
        }
    }
}

impl Handles {
    pub fn key(&self, id: u64) -> Option<Key> {
        self.held.get(&id).map(|held| held.0)
    }

    pub fn holds(&self, key: Key) -> bool {
        self.ids.contains_key(&key)
    }

    /// The id the kernel knows `key` by, if it knows it.
    pub fn id(&self, key: Key) -> Option<u64> {
        self.ids.get(&key).copied()
    }

    /// The id for `key`, with one more lookup held on it.
    pub fn remember(&mut self, key: Key) -> u64 {
        let id = *self.ids.entry(key).or_insert_with(|| {
            self.next += 1;
            self.next - 1
        });
        self.held.entry(id).or_insert((key, 0)).1 += 1;
        id
    }

    /// Returns the key once the kernel holds nothing on it.
    pub fn forget(&mut self, id: u64, count: u64) -> Option<Key> {
        let held = self.held.get_mut(&id)?;
        held.1 = held.1.saturating_sub(count);
        if held.1 > 0 || id == ROOT_ID {
            return None;
        }
        let key = self.held.remove(&id)?.0;
        self.ids.remove(&key);
        Some(key)
    }

    /// The answer to a change aimed at `key`, a file whose owner is
    /// sealed. The caller reached it through a name in some fork, and the
    /// request does not say which.
    ///
    /// `ESTALE` makes the kernel look the name up again and retry once.
    /// That lookup comes from the same thread and names the fork, so it
    /// can hand the fork its own copy (`Handles::breaking`). If it finds
    /// the name in a sealed volume instead, the retry comes back here and
    /// gets `EROFS`.
    pub fn stale(&mut self, thread: u32, key: Key) -> Errno {
        if self
            .breaks
            .get(&thread)
            .is_some_and(|b| b.key == key && b.refused)
        {
            self.breaks.remove(&thread);
            return libc::EROFS;
        }
        if self.breaks.len() >= MAX_BREAKS {
            self.breaks.clear();
        }
        self.breaks.insert(
            thread,
            Break {
                key,
                refused: false,
            },
        );
        libc::ESTALE
    }

    /// The file `thread` was last turned away from, if it has not come
    /// back for it yet.
    pub fn breaking(&self, thread: u32) -> Option<Key> {
        self.breaks.get(&thread).map(|b| b.key)
    }

    /// Ends the break `thread` asked for. `refused` when the volume it
    /// looked in cannot change: the retry is then told so.
    pub fn broke(&mut self, thread: u32, refused: bool) {
        match self.breaks.get_mut(&thread) {
            Some(b) if refused => b.refused = true,
            _ => drop(self.breaks.remove(&thread)),
        }
    }
}
