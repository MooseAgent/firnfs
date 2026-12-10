#[cfg(verus_keep_ghost)]
use crate::digest::digest;
use crate::digest::{mix_more, START};
use crate::model::Ino;
use std::collections::BTreeMap;
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::std_specs::btree::btree_map_inv;

verus! {

broadcast use vstd::std_specs::btree::group_btree_axioms;

fn same_bytes(a: &[u8], b: &[u8]) -> (eq: bool)
    ensures
        eq == (a@ == b@),
{
    if a.len() != b.len() {
        return false;
    }
    let mut i = 0;
    while i < a.len()
        invariant
            i <= a.len() == b.len(),
            forall|j: int| 0 <= j < i ==> a@[j] == b@[j],
        decreases a.len() - i,
    {
        if a[i] != b[i] {
            return false;
        }
        i += 1;
    }
    assert(a@ =~= b@);
    true
}

struct Entry {
    name: Vec<u8>,
    ino: Ino,
}

fn find(bucket: &Vec<Entry>, name: &[u8]) -> (at: Option<usize>)
    ensures
        match at {
            Some(i) => i < bucket.len() && bucket[i as int].name@ == name@,
            None => forall|i: int| 0 <= i < bucket.len() ==> (#[trigger] bucket[i]).name@ != name@,
        },
{
    let mut i = 0;
    while i < bucket.len()
        invariant
            i <= bucket.len(),
            forall|j: int| 0 <= j < i ==> (#[trigger] bucket[j]).name@ != name@,
        decreases bucket.len() - i,
    {
        if same_bytes(bucket[i].name.as_slice(), name) {
            return Some(i);
        }
        i += 1;
    }
    None
}

/// A bucket agrees with the map: it is not empty, every entry hashes here
/// and is in the map with this inode, and no name repeats.
spec fn agrees(map: Map<Seq<u8>, Ino>, h: u64, bucket: Seq<Entry>) -> bool {
    &&& bucket.len() > 0
    &&& forall|i: int|
        0 <= i < bucket.len() ==> {
            let e = #[trigger] bucket[i];
            digest(e.name@) == h && map.contains_key(e.name@) && map[e.name@] == e.ino
        }
    &&& forall|i: int, j: int|
        0 <= i < j < bucket.len() ==> (#[trigger] bucket[i]).name@ != (#[trigger] bucket[j]).name@
}

spec fn has(bucket: Seq<Entry>, name: Seq<u8>) -> bool {
    exists|i: int| 0 <= i < bucket.len() && (#[trigger] bucket[i]).name@ == name
}

/// Directory contents: a hash table whose buckets hang off an ordered map.
/// The ghost map is the view; the invariant ties the buckets to it.
pub struct Names {
    buckets: BTreeMap<u64, Vec<Entry>>,
    #[allow(dead_code)]
    map: Ghost<Map<Seq<u8>, Ino>>,
}

impl View for Names {
    type V = Map<Seq<u8>, Ino>;

    closed spec fn view(&self) -> Map<Seq<u8>, Ino> {
        self.map@
    }
}

impl Names {
    pub closed spec fn inv(&self) -> bool {
        &&& btree_map_inv(&self.buckets)
        &&& forall|h: u64| #[trigger]
            self.buckets@.contains_key(h) ==> agrees(self.map@, h, self.buckets@[h]@)
        &&& forall|name: Seq<u8>| #[trigger]
            self.map@.contains_key(name) ==> self.buckets@.contains_key(digest(name)) && has(
                self.buckets@[digest(name)]@,
                name,
            )
    }

    pub fn new() -> (names: Names)
        ensures
            names.inv(),
            names@ == Map::<Seq<u8>, Ino>::empty(),
    {
        Names { buckets: BTreeMap::new(), map: Ghost(Map::empty()) }
    }

    pub fn get(&self, name: &[u8]) -> (ino: Option<Ino>)
        requires
            self.inv(),
        ensures
            ino == if self@.contains_key(name@) {
                Some(self@[name@])
            } else {
                None
            },
    {
        let bucket = self.buckets.get(&mix_more(START, name))?;
        match find(bucket, name) {
            Some(i) => Some(bucket[i].ino),
            None => None,
        }
    }

    pub fn insert(&mut self, name: Vec<u8>, ino: Ino)
        requires
            old(self).inv(),
        ensures
            final(self).inv(),
            final(self)@ == old(self)@.insert(name@, ino),
    {
        let ghost key = name@;
        let ghost before = self.buckets@;
        let ghost map = self.map@.insert(key, ino);
        let h = mix_more(START, name.as_slice());
        let mut bucket = match self.buckets.remove(&h) {
            Some(bucket) => bucket,
            None => Vec::new(),
        };
        let ghost was = bucket@;
        let at = find(&bucket, name.as_slice());
        match at {
            Some(i) => bucket.set(i, Entry { name, ino }),
            None => bucket.push(Entry { name, ino }),
        }
        proof {
            let put = match at {
                Some(i) => i as int,
                None => was.len() as int,
            };
            assert(bucket@[put].name@ == key);
            assert(has(bucket@, key));
            assert(agrees(map, h, bucket@));
            assert forall|k: Seq<u8>| has(was, k) implies #[trigger] has(bucket@, k) by {
                let i = choose|i: int| 0 <= i < was.len() && (#[trigger] was[i]).name@ == k;
                if k != key {
                    assert(bucket@[i].name@ == k);
                }
            }
        }
        self.buckets.insert(h, bucket);
        proof {
            self.map@ = map;
            assert forall|g: u64| #[trigger] self.buckets@.contains_key(g) implies agrees(
                map,
                g,
                self.buckets@[g]@,
            ) by {
                if g != h {
                    assert(agrees(old(self).map@, g, before[g]@));
                }
            }
            assert forall|k: Seq<u8>| #[trigger] map.contains_key(k) implies self.buckets@.contains_key(
                digest(k),
            ) && has(self.buckets@[digest(k)]@, k) by {
                if k != key {
                    assert(old(self).map@.contains_key(k));
                }
            }
        }
    }

    pub fn remove(&mut self, name: &[u8])
        requires
            old(self).inv(),
        ensures
            final(self).inv(),
            final(self)@ == old(self)@.remove(name@),
    {
        let ghost key = name@;
        let ghost before = self.buckets@;
        let h = mix_more(START, name);
        let Some(mut bucket) = self.buckets.remove(&h) else {
            assert(self.map@.remove(key) =~= self.map@);
            assert(self.buckets@ =~= before);
            return;
        };
        let ghost was = bucket@;
        let Some(i) = find(&bucket, name) else {
            self.buckets.insert(h, bucket);
            assert(self.map@.remove(key) =~= self.map@);
            assert(self.buckets@ =~= before);
            return;
        };
        bucket.swap_remove(i);
        let ghost map = self.map@.remove(key);
        proof {
            assert forall|k: Seq<u8>| has(was, k) && k != key implies has(bucket@, k) by {
                let j = choose|j: int| 0 <= j < was.len() && (#[trigger] was[j]).name@ == k;
                if j == was.len() - 1 {
                    assert(bucket@[i as int].name@ == k);
                } else {
                    assert(bucket@[j].name@ == k);
                }
            }
            assert(forall|j: int| 0 <= j < bucket@.len() ==> (#[trigger] bucket@[j]).name@ != key);
        }
        if bucket.len() > 0 {
            proof {
                assert(agrees(map, h, bucket@));
            }
            self.buckets.insert(h, bucket);
        }
        proof {
            self.map@ = map;
            assert forall|g: u64| #[trigger] self.buckets@.contains_key(g) implies agrees(
                map,
                g,
                self.buckets@[g]@,
            ) by {
                if g != h {
                    assert(agrees(old(self).map@, g, before[g]@));
                }
            }
            assert forall|k: Seq<u8>| #[trigger] map.contains_key(k) implies self.buckets@.contains_key(
                digest(k),
            ) && has(self.buckets@[digest(k)]@, k) by {
                assert(old(self).map@.contains_key(k));
                if digest(k) == h {
                    assert(has(was, k));
                }
            }
        }
    }

    pub fn is_empty(&self) -> (empty: bool)
        requires
            self.inv(),
        ensures
            empty == self@.dom().is_empty(),
    {
        let empty = self.buckets.len() == 0;
        proof {
            let (buckets, map) = (self.buckets@, self.map@);
            if empty {
                buckets.dom().lemma_len0_is_empty();
                assert forall|k: Seq<u8>| !map.contains_key(k) by {
                    assert(!buckets.dom().contains(digest(k)));
                }
                assert(map.dom() =~= Set::empty());
            } else {
                let h = buckets.dom().choose();
                assert(buckets.contains_key(h));
                assert(map.contains_key(buckets[h]@[0].name@));
            }
        }
        empty
    }
}

} // verus!
impl Names {
    pub fn iter(&self) -> impl Iterator<Item = (&[u8], Ino)> {
        self.buckets
            .values()
            .flatten()
            .map(|entry| (entry.name.as_slice(), entry.ino))
    }
}

impl Clone for Entry {
    fn clone(&self) -> Entry {
        Entry {
            name: self.name.clone(),
            ino: self.ino,
        }
    }
}

impl Clone for Names {
    fn clone(&self) -> Names {
        Names {
            buckets: self.buckets.clone(),
            map: self.map,
        }
    }
}
