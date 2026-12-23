//! kernel node ids. forks share a file's inode (`model/lineage.rs`)

use firn_core::model::{Ino, Vol};
use firn_fuse::abi::ROOT_ID;
use firn_fuse::Errno;
use std::collections::HashMap;

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Key {
    /// directory of volumes
    Top,
    Node {
        vol: Vol,
        ino: Ino,
    },
    /// file a tar stream for the volume is written to
    Intake {
        vol: Vol,
    },
}

/// change reached a file through a non-owning name
struct Break {
    key: Key,
    /// name was in a sealed volume
    refused: bool,
}

struct Refused {
    why: Errno,
    /// what there was to give then
    room: Room,
}

/// free blocks, free bytes of the log
pub type Room = (u64, u64);

pub struct Handles {
    ids: HashMap<Key, u64>,
    /// key, lookups held by kernel
    held: HashMap<u64, (Key, u64)>,
    next: u64,
    /// by caller thread. see `Handles::stale`
    breaks: HashMap<u32, Break>,
    /// why the kernel's write of pages it had taken failed. see `refuse`
    refused: HashMap<u64, Refused>,
}

/// abandoned breaks dropped at this many
const MAX_BREAKS: usize = 4096;

impl Default for Handles {
    fn default() -> Handles {
        Handles::below(Key::Top)
    }
}

impl Handles {
    /// `root`: what the mount point shows
    pub fn below(root: Key) -> Handles {
        Handles {
            ids: HashMap::from([(root, ROOT_ID)]),
            held: HashMap::from([(ROOT_ID, (root, 1))]),
            next: ROOT_ID + 1,
            breaks: HashMap::new(),
            refused: HashMap::new(),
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

    /// ids of the volume's own nodes the kernel holds
    pub fn within(&self, vol: Vol) -> impl Iterator<Item = (u64, Ino)> + '_ {
        (self.ids.iter()).filter_map(move |(key, id)| match key {
            Key::Node { vol: held, ino } if *held == vol => Some((*id, *ino)),
            _ => None,
        })
    }

    pub fn id(&self, key: Key) -> Option<u64> {
        self.ids.get(&key).copied()
    }

    /// one more lookup held
    pub fn remember(&mut self, key: Key) -> u64 {
        let id = *self.ids.entry(key).or_insert_with(|| {
            self.next += 1;
            self.next - 1
        });
        self.held.entry(id).or_insert((key, 0)).1 += 1;
        id
    }

    /// Some: kernel holds nothing more
    pub fn forget(&mut self, id: u64, count: u64) -> Option<Key> {
        let held = self.held.get_mut(&id)?;
        held.1 = held.1.saturating_sub(count);
        if held.1 > 0 || id == ROOT_ID {
            return None;
        }
        let key = self.held.remove(&id)?.0;
        self.ids.remove(&key);
        self.refused.remove(&id);
        Some(key)
    }

    /// the write returned long ago, before its pages came here. the next
    /// one on the file is told
    pub fn refuse(&mut self, id: u64, why: Errno, room: Room) {
        self.refused.insert(id, Refused { why, room });
    }

    /// not for want of space if there is more by now
    pub fn refused(&self, id: u64, room: Room) -> Option<Errno> {
        let Refused { why, room: then } = self.refused.get(&id)?;
        let more = room.0 > then.0 || room.1 > then.1;
        (*why != libc::ENOSPC || !more).then_some(*why)
    }

    /// once is enough
    pub fn told(&mut self, id: u64) {
        self.refused.remove(&id);
    }

    /// ESTALE: kernel re-looks the name up, which names the fork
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

    pub fn breaking(&self, thread: u32) -> Option<Key> {
        self.breaks.get(&thread).map(|b| b.key)
    }

    /// `refused`: volume cannot change, retry is told
    pub fn broke(&mut self, thread: u32, refused: bool) {
        match self.breaks.get_mut(&thread) {
            Some(b) if refused => b.refused = true,
            _ => drop(self.breaks.remove(&thread)),
        }
    }
}
