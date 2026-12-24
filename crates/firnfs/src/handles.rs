//! kernel node ids. forks share a file's inode (`model/lineage.rs`)

use crate::handover::{Reader, Writer};
use firn_core::model::{Ino, Vol};
use firn_fuse::abi::ROOT_ID;
use firn_fuse::Errno;
use std::collections::HashMap;
use std::hash::{BuildHasher, Hasher, RandomState};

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

impl Key {
    fn write(&self, to: &mut Writer) {
        let (kind, vol, ino) = match *self {
            Key::Top => (0, 0, 0),
            Key::Node { vol, ino } => (1, vol, ino),
            Key::Intake { vol } => (2, vol, 0),
        };
        to.words([kind, vol, ino]);
    }

    fn read(from: &mut Reader) -> Option<Key> {
        let (kind, vol, ino) = (from.word()?, from.word()?, from.word()?);
        match kind {
            0 => Some(Key::Top),
            1 => Some(Key::Node { vol, ino }),
            2 => Some(Key::Intake { vol }),
            _ => None,
        }
    }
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

/// for keys the server made itself. seeded: a tenant sees inode numbers,
/// and could keep those that meet in the table
#[derive(Clone)]
struct Mix(u64);

impl Mix {
    fn seeded() -> Mix {
        Mix(RandomState::new().hash_one(0))
    }
}

impl BuildHasher for Mix {
    type Hasher = Mix;

    fn build_hasher(&self) -> Mix {
        self.clone()
    }
}

impl Hasher for Mix {
    fn write_u64(&mut self, word: u64) {
        let product = (self.0 ^ word) as u128 * 0x9e37_79b9_7f4a_7c15;
        self.0 = (product >> 64) as u64 ^ product as u64;
    }

    fn write(&mut self, bytes: &[u8]) {
        bytes.iter().for_each(|byte| self.write_u64(*byte as u64));
    }

    fn finish(&self) -> u64 {
        self.0
    }
}

struct Slot {
    key: Key,
    /// lookups the kernel holds. 0: free
    count: u64,
    /// of keys that were in it
    turn: u32,
}

/// an id is a slot and its turn: no id comes twice
fn id_of(slot: usize, turn: u32) -> u64 {
    (turn as u64) << 32 | slot as u64 + ROOT_ID
}

fn slot_of(id: u64) -> usize {
    ((id & u32::MAX as u64) as usize).wrapping_sub(ROOT_ID as usize)
}

pub struct Handles {
    ids: HashMap<Key, u64, Mix>,
    slots: Vec<Slot>,
    free: Vec<u32>,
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
        Handles::of(vec![Slot {
            key: root,
            count: 1,
            turn: 0,
        }])
    }

    fn of(slots: Vec<Slot>) -> Handles {
        let mut ids = HashMap::with_hasher(Mix::seeded());
        let mut free = Vec::new();
        for (n, slot) in slots.iter().enumerate() {
            match slot.count {
                0 => free.push(n as u32),
                _ => drop(ids.insert(slot.key, id_of(n, slot.turn))),
            }
        }
        Handles {
            ids,
            slots,
            free,
            breaks: HashMap::new(),
            refused: HashMap::new(),
        }
    }
}

/// for the server that follows
impl Handles {
    pub fn write(&self, to: &mut Writer) {
        to.each(self.slots.iter(), |to, slot| {
            slot.key.write(to);
            to.words([slot.count, slot.turn as u64]);
        });
        to.each(self.breaks.iter(), |to, (thread, broken)| {
            to.word(*thread as u64);
            broken.key.write(to);
            to.word(broken.refused as u64);
        });
        to.each(self.refused.iter(), |to, (id, refused)| {
            let Refused { why, room } = *refused;
            to.words([*id, why as u64, room.0, room.1]);
        });
    }

    pub fn read(from: &mut Reader) -> Option<Handles> {
        let slots = from.each(|from| {
            Some(Slot {
                key: Key::read(from)?,
                count: from.word()?,
                turn: from.word()? as u32,
            })
        })?;
        let breaks = from.each(|from| {
            let thread = from.word()? as u32;
            let (key, refused) = (Key::read(from)?, from.word()? != 0);
            Some((thread, Break { key, refused }))
        })?;
        let refused = from.each(|from| {
            let (id, why) = (from.word()?, from.word()? as Errno);
            let room = (from.word()?, from.word()?);
            Some((id, Refused { why, room }))
        })?;
        Some(Handles {
            breaks: breaks.into_iter().collect(),
            refused: refused.into_iter().collect(),
            ..Handles::of(slots)
        })
    }
}

impl Handles {
    /// None: not an id the kernel holds
    fn slot(&self, id: u64) -> Option<&Slot> {
        let slot = self.slots.get(slot_of(id))?;
        (slot.count > 0 && id_of(slot_of(id), slot.turn) == id).then_some(slot)
    }

    pub fn key(&self, id: u64) -> Option<Key> {
        self.slot(id).map(|slot| slot.key)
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
            let slot = match self.free.pop() {
                Some(slot) => slot as usize,
                None => {
                    self.slots.push(Slot {
                        key,
                        count: 0,
                        turn: 0,
                    });
                    self.slots.len() - 1
                }
            };
            self.slots[slot].key = key;
            id_of(slot, self.slots[slot].turn)
        });
        self.slots[slot_of(id)].count += 1;
        id
    }

    /// Some: kernel holds nothing more
    pub fn forget(&mut self, id: u64, count: u64) -> Option<Key> {
        self.slot(id)?;
        let slot = &mut self.slots[slot_of(id)];
        if slot.count > count || id == ROOT_ID {
            slot.count = slot.count.saturating_sub(count).max(1);
            return None;
        }
        slot.count = 0;
        slot.turn = slot.turn.wrapping_add(1);
        let key = slot.key;
        self.free.push(slot_of(id) as u32);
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

#[cfg(test)]
mod tests {
    use super::*;
    use std::collections::{BTreeMap, BTreeSet};

    fn node(ino: Ino) -> Key {
        Key::Node { vol: 7, ino }
    }

    /// beside a map that says what the kernel holds, through a handover
    /// now and then
    #[test]
    fn the_kernels_ids_name_what_they_named() {
        let mut seed = 9u64;
        let mut below = |n: u64| {
            seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1);
            (seed >> 33) % n
        };
        let mut handles = Handles::default();
        let mut held: BTreeMap<u64, (Key, u64)> = BTreeMap::new();
        let mut gone = BTreeSet::new();
        for step in 0..200_000 {
            let key = node(below(500));
            match below(3) {
                0 => {
                    let Some(id) = handles.id(key) else { continue };
                    let there = held.get_mut(&id).unwrap();
                    let count = 1 + below(there.1);
                    there.1 -= count;
                    let last = there.1 == 0;
                    assert_eq!(handles.forget(id, count), last.then_some(key));
                    if last {
                        held.remove(&id);
                        gone.insert(id);
                    }
                }
                _ => {
                    let id = handles.remember(key);
                    assert!(!gone.contains(&id));
                    let there = held.entry(id).or_insert((key, 0));
                    assert_eq!(there.0, key);
                    there.1 += 1;
                }
            }
            if step % 20_000 == 0 {
                let mut to = Writer::default();
                handles.write(&mut to);
                handles = Handles::read(&mut Reader::of(&to)).unwrap();
            }
        }
        for (id, (key, _)) in &held {
            assert_eq!(
                (handles.key(*id), handles.id(*key)),
                (Some(*key), Some(*id))
            );
        }
        assert!(gone.iter().all(|id| handles.key(*id).is_none()));
        assert_eq!(handles.key(ROOT_ID), Some(Key::Top));
        assert_eq!(handles.within(7).count(), held.len());
    }
}
