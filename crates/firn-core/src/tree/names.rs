//! a directory's names, in a tree over their hashes. O(1) copy, and a
//! change copies one path

use crate::arc::{copied, edit};
#[cfg(verus_keep_ghost)]
use crate::digest::digest;
use crate::digest::hash;
use crate::model::Ino;
use std::sync::Arc;
use vstd::prelude::*;

verus! {

/// more names than this in a leaf: it becomes a branch
const LEAF: usize = 32;

/// a branch goes by the next four bits
const FAN: usize = 16;

/// of the root: the top four bits a hash uses, see `digest.rs`
const TOP: u32 = 59;

struct Entry {
    hash: u64,
    name: Vec<u8>,
    ino: Ino,
}

/// both in the order of hashes
enum Table {
    Leaf(Vec<Entry>),
    Branch(Vec<Option<Arc<Table>>>),
}

spec fn slot(h: u64, shift: u32) -> int {
    ((h >> shift) & 15) as int
}

fn slot_of(h: u64, shift: u32) -> (i: usize)
    requires
        shift < 64,
    ensures
        i == slot(h, shift),
        i < FAN,
{
    assert((h >> shift) & 15 < 16) by (bit_vector);
    ((h >> shift) & 15) as usize
}

spec fn holds(leaf: Seq<Entry>, name: Seq<u8>) -> bool {
    exists|i: int| 0 <= i < leaf.len() && (#[trigger] leaf[i]).name@ == name
}

spec fn look(leaf: Seq<Entry>, name: Seq<u8>) -> Option<Ino> {
    if holds(leaf, name) {
        Some(leaf[choose|i: int| 0 <= i < leaf.len() && (#[trigger] leaf[i]).name@ == name].ino)
    } else {
        None
    }
}

/// no name twice
spec fn distinct(leaf: Seq<Entry>) -> bool {
    forall|i: int, j: int|
        0 <= i < j < leaf.len() ==> (#[trigger] leaf[i]).name@ != (#[trigger] leaf[j]).name@
}

spec fn find(t: Table, shift: u32, name: Seq<u8>) -> Option<Ino>
    decreases shift, 1nat,
{
    match t {
        Table::Leaf(leaf) => look(leaf@, name),
        Table::Branch(kids) => if shift >= 4 && slot(digest(name), shift) < kids@.len() {
            match kids@[slot(digest(name), shift)] {
                Some(kid) => find(*kid, (shift - 4) as u32, name),
                None => None,
            }
        } else {
            None
        },
    }
}

/// `here`: hashes that belong below this level
spec fn wf(t: Table, shift: u32, here: spec_fn(u64) -> bool) -> bool
    decreases shift,
{
    match t {
        Table::Leaf(leaf) => {
            &&& distinct(leaf@)
            &&& forall|i: int|
                0 <= i < leaf@.len() ==> {
                    let e = #[trigger] leaf@[i];
                    e.hash == digest(e.name@) && here(e.hash)
                }
        },
        Table::Branch(kids) => {
            &&& 4 <= shift < 64
            &&& kids@.len() == FAN
            &&& forall|i: int|
                0 <= i < FAN ==> (#[trigger] kids@[i] matches Some(kid) ==> wf(
                    *kid,
                    (shift - 4) as u32,
                    down(here, shift, i),
                ))
        },
    }
}

spec fn down(here: spec_fn(u64) -> bool, shift: u32, i: int) -> spec_fn(u64) -> bool {
    |h: u64| here(h) && slot(h, shift) == i
}

proof fn look_at(leaf: Seq<Entry>, i: int)
    requires
        distinct(leaf),
        0 <= i < leaf.len(),
    ensures
        look(leaf, leaf[i].name@) == Some(leaf[i].ino),
{
    let name = leaf[i].name@;
    assert(holds(leaf, name));
    let j = choose|j: int| 0 <= j < leaf.len() && (#[trigger] leaf[j]).name@ == name;
    assert(leaf[j].name@ == leaf[i].name@);
}

/// names of a leaf as a map, from what one entry changed
proof fn looks(was: Seq<Entry>, now: Seq<Entry>, name: Seq<u8>, ino: Option<Ino>)
    requires
        distinct(was),
        distinct(now),
        look(now, name) == ino,
        forall|i: int| 0 <= i < was.len() && (#[trigger] was[i]).name@ != name ==> exists|j: int|
            0 <= j < now.len() && (#[trigger] now[j]).name@ == was[i].name@ && now[j].ino == was[i].ino,
        forall|j: int| 0 <= j < now.len() && (#[trigger] now[j]).name@ != name ==> holds(was, now[j].name@),
    ensures
        forall|other: Seq<u8>| #[trigger] look(now, other) == if other == name {
            ino
        } else {
            look(was, other)
        },
{
    assert forall|other: Seq<u8>| #[trigger] look(now, other) == if other == name {
        ino
    } else {
        look(was, other)
    } by {
        if other != name {
            if holds(was, other) {
                let i = choose|i: int| 0 <= i < was.len() && (#[trigger] was[i]).name@ == other;
                look_at(was, i);
                let j = choose|j: int|
                    0 <= j < now.len() && (#[trigger] now[j]).name@ == was[i].name@ && now[j].ino == was[i].ino;
                look_at(now, j);
            } else if holds(now, other) {
                let j = choose|j: int| 0 <= j < now.len() && (#[trigger] now[j]).name@ == other;
                assert(holds(was, now[j].name@));
            }
        }
    }
}

/// where the name is, or where it goes
fn seek(leaf: &Vec<Entry>, h: u64, name: &[u8]) -> (at: (bool, usize))
    ensures
        at.1 <= leaf@.len(),
        at.0 ==> at.1 < leaf@.len() && leaf@[at.1 as int].name@ == name@,
        !at.0 && h == digest(name@) && (forall|i: int|
            0 <= i < leaf@.len() ==> (#[trigger] leaf@[i]).hash == digest(leaf@[i].name@)) ==> !holds(leaf@, name@),
{
    let (mut i, mut at) = (0, leaf.len());
    while i < leaf.len()
        invariant
            i <= leaf@.len(),
            at <= leaf@.len(),
            forall|j: int| 0 <= j < i && (#[trigger] leaf@[j]).hash == h ==> leaf@[j].name@ != name@,
        decreases leaf@.len() - i,
    {
        let entry = &leaf[i];
        if entry.hash == h {
            let same = entry.name.as_slice() == name;
            if same {
                assert(leaf@[i as int].name@ =~= name@);
                return (true, i);
            }
            assert(leaf@[i as int].name@ != name@);
        } else if entry.hash > h && at == leaf.len() {
            at = i;
        }
        i += 1;
    }
    (false, at)
}

impl Table {
    fn get(&self, shift: u32, h: u64, name: &[u8]) -> (ino: Option<Ino>)
        requires
            exists|here: spec_fn(u64) -> bool| wf(*self, shift, here),
            shift < 64,
            h == digest(name@),
        ensures
            ino == find(*self, shift, name@),
        decreases shift,
    {
        let ghost here = choose|here: spec_fn(u64) -> bool| wf(*self, shift, here);
        match self {
            Table::Leaf(leaf) => {
                let (there, at) = seek(leaf, h, name);
                if there {
                    proof {
                        look_at(leaf@, at as int);
                    }
                    Some(leaf[at].ino)
                } else {
                    None
                }
            },
            Table::Branch(kids) => {
                let i = slot_of(h, shift);
                match &kids[i] {
                    Some(kid) => {
                        assert(wf(**kid, (shift - 4) as u32, down(here, shift, i as int)));
                        kid.get(shift - 4, h, name)
                    },
                    None => None,
                }
            },
        }
    }

    /// a full leaf, one level down
    fn split(leaf: Vec<Entry>, shift: u32, Ghost(here): Ghost<spec_fn(u64) -> bool>) -> (branch: Table)
        requires
            wf(Table::Leaf(leaf), shift, here),
            4 <= shift < 64,
        ensures
            wf(branch, shift, here),
            forall|name: Seq<u8>| #[trigger] find(branch, shift, name) == look(leaf@, name),
    {
        let ghost all = leaf@;
        let mut rest = leaf;
        let mut parts: Vec<Vec<Entry>> = Vec::with_capacity(FAN);
        while parts.len() < FAN
            invariant
                parts@.len() <= FAN,
                forall|i: int| 0 <= i < parts@.len() ==> (#[trigger] parts@[i])@.len() == 0,
            decreases FAN - parts@.len(),
        {
            parts.push(Vec::new());
        }
        while rest.len() > 0
            invariant
                parts@.len() == FAN,
                shift < 64,
                rest@.len() <= all.len(),
                rest@ == all.take(rest@.len() as int),
                distinct(all),
                forall|i: int|
                    0 <= i < all.len() ==> {
                        let e = #[trigger] all[i];
                        e.hash == digest(e.name@) && here(e.hash)
                    },
                // in its part, and nothing else is
                forall|i: int| rest@.len() <= i < all.len() ==> holds(parts@[slot((#[trigger] all[i]).hash, shift)]@, all[i].name@),
                forall|p: int, j: int|
                    0 <= p < FAN && 0 <= j < (#[trigger] parts@[p])@.len() ==> {
                        let e = #[trigger] parts@[p]@[j];
                        &&& e.hash == digest(e.name@) && here(e.hash) && slot(e.hash, shift) == p
                        &&& exists|i: int| rest@.len() <= i < all.len() && #[trigger] all[i] == e
                    },
                forall|p: int| 0 <= p < FAN ==> distinct((#[trigger] parts@[p])@),
            decreases rest@.len(),
        {
            let ghost before = parts@;
            let ghost n = rest@.len() - 1;
            let entry = rest.pop().unwrap();
            assert(entry == all[n]);
            let p = slot_of(entry.hash, shift);
            let mut part = Vec::new();
            core::mem::swap(&mut part, &mut parts[p]);
            let ghost was = part@;
            // from the last one back: the order stays
            part.insert(0, entry);
            proof {
                assert(part@ =~= was.insert(0, entry));
                assert forall|a: int, b: int| 0 <= a < b < part@.len() implies (#[trigger] part@[a]).name@ != (#[trigger] part@[b]).name@ by {
                    if a == 0 {
                        assert(part@[b] == was[b - 1]);
                        let i = choose|i: int| rest@.len() + 1 <= i < all.len() && #[trigger] all[i] == before[p as int]@[b - 1];
                        assert(all[n].name@ != all[i].name@);
                    } else {
                        assert(part@[a] == was[a - 1] && part@[b] == was[b - 1]);
                    }
                }
            }
            parts.set(p, part);
            proof {
                assert forall|i: int| rest@.len() <= i < all.len() implies holds(
                    parts@[slot((#[trigger] all[i]).hash, shift)]@,
                    all[i].name@,
                ) by {
                    let q = slot(all[i].hash, shift);
                    if i == n {
                        assert(parts@[p as int]@[0].name@ == all[i].name@);
                    } else {
                        assert(holds(before[q]@, all[i].name@));
                        let j = choose|j: int| 0 <= j < before[q]@.len() && (#[trigger] before[q]@[j]).name@ == all[i].name@;
                        if q == p {
                            assert(parts@[q]@[j + 1] == before[q]@[j]);
                        } else {
                            assert(parts@[q]@[j] == before[q]@[j]);
                        }
                    }
                }
                assert forall|q: int, j: int| 0 <= q < FAN && 0 <= j < (#[trigger] parts@[q])@.len() implies {
                    let e = #[trigger] parts@[q]@[j];
                    &&& e.hash == digest(e.name@) && here(e.hash) && slot(e.hash, shift) == q
                    &&& exists|i: int| rest@.len() <= i < all.len() && #[trigger] all[i] == e
                } by {
                    if q == p {
                        if j == 0 {
                            assert(all[n] == parts@[q]@[j]);
                        } else {
                            assert(parts@[q]@[j] == before[q]@[j - 1]);
                        }
                    } else {
                        assert(parts@[q]@[j] == before[q]@[j]);
                    }
                }
            }
        }
        let ghost whole = parts@;
        let mut kids: Vec<Option<Arc<Table>>> = Vec::with_capacity(FAN);
        // turned around twice: taken from the end
        let mut turned: Vec<Option<Arc<Table>>> = Vec::with_capacity(FAN);
        while parts.len() > 0
            invariant
                whole.len() == FAN,
                parts@.len() + turned@.len() == FAN,
                parts@ == whole.take(parts@.len() as int),
                forall|j: int|
                    0 <= j < turned@.len() ==> kid_is(#[trigger] turned@[j], whole[FAN - 1 - j]),
            decreases parts@.len(),
        {
            let part = parts.pop().unwrap();
            turned.push(if part.len() == 0 { None } else { Some(Arc::new(Table::Leaf(part))) });
        }
        while turned.len() > 0
            invariant
                whole.len() == FAN,
                kids@.len() + turned@.len() == FAN,
                forall|j: int|
                    0 <= j < turned@.len() ==> kid_is(#[trigger] turned@[j], whole[FAN - 1 - j]),
                forall|j: int| 0 <= j < kids@.len() ==> kid_is(#[trigger] kids@[j], whole[j]),
            decreases turned@.len(),
        {
            let kid = turned.pop().unwrap();
            kids.push(kid);
        }
        let branch = Table::Branch(kids);
        proof {
            assert forall|i: int| 0 <= i < FAN implies (#[trigger] kids@[i] matches Some(kid) ==> wf(
                *kid,
                (shift - 4) as u32,
                down(here, shift, i),
            )) by {
                assert(kid_is(kids@[i], whole[i]));
                assert(distinct(whole[i]@));
            }
            assert forall|name: Seq<u8>| #[trigger] find(branch, shift, name) == look(all, name) by {
                let h = digest(name);
                assert((h >> shift) & 15 < 16) by (bit_vector);
                let p = slot(h, shift);
                assert(0 <= p < FAN);
                assert(kid_is(kids@[p], whole[p]));
                assert(find(branch, shift, name) == look(whole[p]@, name)) by {
                    if let Some(kid) = kids@[p] {
                        assert(find(branch, shift, name) == find(*kid, (shift - 4) as u32, name));
                        assert(find(Table::Leaf(whole[p]), (shift - 4) as u32, name) == look(whole[p]@, name));
                    }
                }
                if holds(all, name) {
                    let i = choose|i: int| 0 <= i < all.len() && (#[trigger] all[i]).name@ == name;
                    look_at(all, i);
                    assert(holds(whole[p]@, name));
                    let j = choose|j: int| 0 <= j < whole[p]@.len() && (#[trigger] whole[p]@[j]).name@ == name;
                    look_at(whole[p]@, j);
                    let k = choose|k: int| 0 <= k < all.len() && #[trigger] all[k] == whole[p]@[j];
                    look_at(all, k);
                } else if holds(whole[p]@, name) {
                    let j = choose|j: int| 0 <= j < whole[p]@.len() && (#[trigger] whole[p]@[j]).name@ == name;
                    let k = choose|k: int| 0 <= k < all.len() && #[trigger] all[k] == whole[p]@[j];
                    assert(all[k].name@ == name);
                }
            }
        }
        branch
    }

    fn insert(&mut self, shift: u32, h: u64, name: Vec<u8>, ino: Ino, Ghost(here): Ghost<spec_fn(u64) -> bool>)
        requires
            wf(*old(self), shift, here),
            shift < 64,
            h == digest(name@),
            here(h),
        ensures
            wf(*final(self), shift, here),
            forall|other: Seq<u8>| #[trigger] find(*final(self), shift, other) == if other == name@ {
                Some(ino)
            } else {
                find(*old(self), shift, other)
            },
        decreases shift,
    {
        let ghost was = *self;
        let ghost key = name@;
        let mut full = false;
        match self {
            Table::Leaf(leaf) => {
                let ghost before = leaf@;
                let (there, at) = seek(leaf, h, name.as_slice());
                let entry = Entry { hash: h, name, ino };
                if there {
                    leaf.set(at, entry);
                    proof {
                        assert forall|i: int, j: int| 0 <= i < j < leaf@.len() implies (#[trigger] leaf@[i]).name@
                            != (#[trigger] leaf@[j]).name@ by {
                            assert(before[i].name@ != before[j].name@);
                        }
                        look_at(leaf@, at as int);
                        assert forall|i: int| 0 <= i < before.len() && (#[trigger] before[i]).name@ != key implies exists|j: int|
                            0 <= j < leaf@.len() && (#[trigger] leaf@[j]).name@ == before[i].name@ && leaf@[j].ino == before[i].ino by {
                            assert(leaf@[i] == before[i]);
                        }
                        assert forall|j: int| 0 <= j < leaf@.len() && (#[trigger] leaf@[j]).name@ != key implies holds(
                            before,
                            leaf@[j].name@,
                        ) by {
                            assert(before[j] == leaf@[j]);
                        }
                        looks(before, leaf@, key, Some(ino));
                    }
                } else {
                    leaf.insert(at, entry);
                    proof {
                        assert(leaf@ =~= before.insert(at as int, entry));
                        let back = |j: int| if j < at { j } else { j - 1 };
                        assert forall|j: int| 0 <= j < leaf@.len() && j != at implies #[trigger] leaf@[j] == before[back(j)] by {}
                        assert forall|i: int, j: int| 0 <= i < j < leaf@.len() implies (#[trigger] leaf@[i]).name@
                            != (#[trigger] leaf@[j]).name@ by {
                            if i == at {
                                assert(leaf@[j] == before[back(j)]);
                                assert(!holds(before, key));
                            } else if j == at {
                                assert(leaf@[i] == before[back(i)]);
                                assert(!holds(before, key));
                            } else {
                                assert(leaf@[i] == before[back(i)] && leaf@[j] == before[back(j)]);
                            }
                        }
                        look_at(leaf@, at as int);
                        assert forall|i: int| 0 <= i < before.len() && (#[trigger] before[i]).name@ != key implies exists|j: int|
                            0 <= j < leaf@.len() && (#[trigger] leaf@[j]).name@ == before[i].name@ && leaf@[j].ino == before[i].ino by {
                            let j = if i < at { i } else { i + 1 };
                            assert(leaf@[j] == before[i]);
                        }
                        assert forall|j: int| 0 <= j < leaf@.len() && (#[trigger] leaf@[j]).name@ != key implies holds(
                            before,
                            leaf@[j].name@,
                        ) by {
                            assert(leaf@[j] == before[back(j)]);
                        }
                        looks(before, leaf@, key, Some(ino));
                        assert forall|j: int| 0 <= j < leaf@.len() implies {
                            let e = #[trigger] leaf@[j];
                            e.hash == digest(e.name@) && here(e.hash)
                        } by {
                            if j != at {
                                assert(leaf@[j] == before[back(j)]);
                            }
                        }
                    }
                    full = leaf.len() > LEAF && shift >= 4;
                }
            },
            Table::Branch(kids) => {
                let i = slot_of(h, shift);
                let ghost before = *kids;
                let ghost below = down(here, shift, i as int);
                let mut taken = None;
                core::mem::swap(&mut taken, &mut kids[i]);
                let mut kid = match taken {
                    Some(kid) => kid,
                    None => Arc::new(Table::Leaf(Vec::new())),
                };
                let ghost under = kid;
                assert(wf(*kid, (shift - 4) as u32, below));
                edit(&mut kid).insert(shift - 4, h, name, ino, Ghost(below));
                let ghost after = kid;
                kids.set(i, Some(kid));
                proof {
                    assert forall|other: Seq<u8>| #[trigger] find(Table::Branch(*kids), shift, other) == if other == key {
                        Some(ino)
                    } else {
                        find(was, shift, other)
                    } by {
                        let g = digest(other);
                        assert((g >> shift) & 15 < 16) by (bit_vector);
                        if slot(g, shift) == i {
                            assert(find(Table::Branch(*kids), shift, other) == find(*after, (shift - 4) as u32, other));
                            assert(find(was, shift, other) == find(*under, (shift - 4) as u32, other));
                        } else {
                            assert(kids@[slot(g, shift)] == before@[slot(g, shift)]);
                        }
                    }
                    assert forall|j: int| 0 <= j < FAN implies (#[trigger] kids@[j] matches Some(kid) ==> wf(
                        *kid,
                        (shift - 4) as u32,
                        down(here, shift, j),
                    )) by {
                        if j != i {
                            assert(kids@[j] == before@[j]);
                        }
                    }
                }
            },
        }
        if full {
            let ghost whole = *self;
            let mut leaf = Table::Leaf(Vec::new());
            core::mem::swap(self, &mut leaf);
            if let Table::Leaf(leaf) = leaf {
                *self = Table::split(leaf, shift, Ghost(here));
                assert forall|other: Seq<u8>| #[trigger] find(*self, shift, other) == find(whole, shift, other) by {}
            }
        }
    }

    fn remove(&mut self, shift: u32, h: u64, name: &[u8], Ghost(here): Ghost<spec_fn(u64) -> bool>)
        requires
            wf(*old(self), shift, here),
            shift < 64,
            h == digest(name@),
        ensures
            wf(*final(self), shift, here),
            forall|other: Seq<u8>| #[trigger] find(*final(self), shift, other) == if other == name@ {
                None
            } else {
                find(*old(self), shift, other)
            },
        decreases shift,
    {
        let ghost was = *self;
        let mut empty = false;
        match self {
            Table::Leaf(leaf) => {
                let ghost before = leaf@;
                let (there, at) = seek(leaf, h, name);
                if !there {
                    return;
                }
                leaf.remove(at);
                proof {
                    assert(leaf@ =~= before.remove(at as int));
                    let back = |j: int| if j < at { j } else { j + 1 };
                    assert forall|j: int| 0 <= j < leaf@.len() implies #[trigger] leaf@[j] == before[back(j)] by {}
                    assert forall|i: int, j: int| 0 <= i < j < leaf@.len() implies (#[trigger] leaf@[i]).name@
                        != (#[trigger] leaf@[j]).name@ by {
                        assert(leaf@[i] == before[back(i)] && leaf@[j] == before[back(j)]);
                    }
                    assert forall|j: int| 0 <= j < leaf@.len() implies (#[trigger] leaf@[j]).name@ != name@ by {
                        assert(leaf@[j] == before[back(j)]);
                    }
                    assert(look(leaf@, name@) is None);
                    assert forall|i: int| 0 <= i < before.len() && (#[trigger] before[i]).name@ != name@ implies exists|j: int|
                        0 <= j < leaf@.len() && (#[trigger] leaf@[j]).name@ == before[i].name@ && leaf@[j].ino == before[i].ino by {
                        let j = if i < at { i } else { i - 1 };
                        assert(leaf@[j] == before[i]);
                    }
                    assert forall|j: int| 0 <= j < leaf@.len() && (#[trigger] leaf@[j]).name@ != name@ implies holds(
                        before,
                        leaf@[j].name@,
                    ) by {
                        assert(leaf@[j] == before[back(j)]);
                    }
                    looks(before, leaf@, name@, None);
                }
            },
            Table::Branch(kids) => {
                let i = slot_of(h, shift);
                let ghost before = *kids;
                let ghost below = down(here, shift, i as int);
                let mut taken = None;
                core::mem::swap(&mut taken, &mut kids[i]);
                let Some(mut kid) = taken else {
                    assert(kids@ =~= before@);
                    return;
                };
                let ghost under = kid;
                assert(wf(*kid, (shift - 4) as u32, below));
                edit(&mut kid).remove(shift - 4, h, name, Ghost(below));
                let ghost after = kid;
                if !kid.is_bare() {
                    kids.set(i, Some(kid));
                }
                proof {
                    assert forall|other: Seq<u8>| #[trigger] find(Table::Branch(*kids), shift, other) == if other == name@ {
                        None
                    } else {
                        find(was, shift, other)
                    } by {
                        let g = digest(other);
                        assert((g >> shift) & 15 < 16) by (bit_vector);
                        if slot(g, shift) == i {
                            assert(find(Table::Branch(*kids), shift, other) == find(*after, (shift - 4) as u32, other));
                            assert(find(was, shift, other) == find(*under, (shift - 4) as u32, other));
                        } else {
                            assert(kids@[slot(g, shift)] == before@[slot(g, shift)]);
                        }
                    }
                    assert forall|j: int| 0 <= j < FAN implies (#[trigger] kids@[j] matches Some(kid) ==> wf(
                        *kid,
                        (shift - 4) as u32,
                        down(here, shift, j),
                    )) by {
                        if j != i {
                            assert(kids@[j] == before@[j]);
                        }
                    }
                }
                empty = kids[i].is_none() && none_in(kids);
            },
        }
        if empty {
            let ghost branch = *self;
            assert forall|other: Seq<u8>| #[trigger] find(branch, shift, other) is None by {}
            *self = Table::Leaf(Vec::new());
            assert forall|other: Seq<u8>| #[trigger] find(*self, shift, other) == if other == name@ {
                None
            } else {
                find(was, shift, other)
            } by {
                assert(find(branch, shift, other) is None);
            }
        }
    }

    /// a leaf without a name
    fn is_bare(&self) -> (yes: bool)
        ensures
            yes ==> forall|shift: u32, name: Seq<u8>| #[trigger] find(*self, shift, name) is None,
    {
        match self {
            Table::Leaf(leaf) => leaf.len() == 0,
            Table::Branch(_) => false,
        }
    }

    /// some name, if there is one
    fn is_empty(&self, shift: u32, Ghost(here): Ghost<spec_fn(u64) -> bool>) -> (empty: bool)
        requires
            wf(*self, shift, here),
            shift < 64,
        ensures
            empty ==> forall|name: Seq<u8>| #[trigger] find(*self, shift, name) is None,
            !empty ==> exists|name: Seq<u8>| #[trigger] find(*self, shift, name) is Some && here(digest(name)),
        decreases shift,
    {
        match self {
            Table::Leaf(leaf) => {
                proof {
                    if leaf@.len() > 0 {
                        look_at(leaf@, 0);
                        assert(find(*self, shift, leaf@[0].name@) is Some);
                    }
                }
                leaf.len() == 0
            },
            Table::Branch(kids) => {
                let mut i = 0;
                while i < FAN
                    invariant
                        i <= FAN,
                        shift < 64,
                        kids@.len() == FAN,
                        *self == Table::Branch(*kids),
                        wf(*self, shift, here),
                        forall|j: int| 0 <= j < i ==> nameless(#[trigger] kids@[j], shift),
                    decreases FAN - i,
                {
                    if let Some(kid) = &kids[i] {
                        let ghost below = down(here, shift, i as int);
                        if !kid.is_empty(shift - 4, Ghost(below)) {
                            proof {
                                let name = choose|name: Seq<u8>| #[trigger] find(**kid, (shift - 4) as u32, name) is Some
                                    && below(digest(name));
                                assert(find(Table::Branch(*kids), shift, name) == find(**kid, (shift - 4) as u32, name));
                                assert(find(*self, shift, name) is Some && here(digest(name)));
                            }
                            return false;
                        }
                    }
                    i += 1;
                }
                assert forall|name: Seq<u8>| #[trigger] find(*self, shift, name) is None by {
                    let g = digest(name);
                    assert((g >> shift) & 15 < 16) by (bit_vector);
                    let p = slot(g, shift);
                    assert(0 <= p < FAN);
                    assert(nameless(kids@[p], shift));
                    assert(find(Table::Branch(*kids), shift, name) == match kids@[p] {
                        Some(kid) => find(*kid, (shift - 4) as u32, name),
                        None => None,
                    });
                }
                true
            },
        }
    }
}

/// below a branch at `shift`
spec fn nameless(kid: Option<Arc<Table>>, shift: u32) -> bool {
    kid matches Some(kid) ==> forall|name: Seq<u8>| #[trigger] find(*kid, (shift - 4) as u32, name) is None
}

spec fn kid_is(kid: Option<Arc<Table>>, part: Vec<Entry>) -> bool {
    match kid {
        Some(kid) => *kid == Table::Leaf(part),
        None => part@.len() == 0,
    }
}

fn none_in(kids: &Vec<Option<Arc<Table>>>) -> (yes: bool)
    ensures
        yes ==> forall|i: int| 0 <= i < kids@.len() ==> #[trigger] kids@[i] is None,
{
    let mut i = 0;
    while i < kids.len()
        invariant
            i <= kids@.len(),
            forall|j: int| 0 <= j < i ==> #[trigger] kids@[j] is None,
        decreases kids@.len() - i,
    {
        if kids[i].is_some() {
            return false;
        }
        i += 1;
    }
    true
}

pub struct Names {
    root: Arc<Table>,
    #[allow(dead_code)]
    map: Ghost<Map<Seq<u8>, Ino>>,
}

impl View for Names {
    type V = Map<Seq<u8>, Ino>;

    closed spec fn view(&self) -> Map<Seq<u8>, Ino> {
        self.map@
    }
}

spec fn anywhere() -> spec_fn(u64) -> bool {
    |h: u64| true
}

impl Names {
    pub closed spec fn inv(&self) -> bool {
        &&& wf(*self.root, TOP, anywhere())
        &&& forall|name: Seq<u8>| #[trigger] find(*self.root, TOP, name) == if self.map@.contains_key(name) {
            Some(self.map@[name])
        } else {
            None
        }
    }

    pub fn new() -> (names: Names)
        ensures
            names.inv(),
            names@ == Map::<Seq<u8>, Ino>::empty(),
    {
        Names { root: Arc::new(Table::Leaf(Vec::new())), map: Ghost(Map::empty()) }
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
        self.root.get(TOP, hash(name), name)
    }

    pub fn insert(&mut self, name: Vec<u8>, ino: Ino)
        requires
            old(self).inv(),
        ensures
            final(self).inv(),
            final(self)@ == old(self)@.insert(name@, ino),
    {
        let ghost map = self.map@.insert(name@, ino);
        let h = hash(name.as_slice());
        edit(&mut self.root).insert(TOP, h, name, ino, Ghost(anywhere()));
        proof {
            self.map@ = map;
        }
    }

    pub fn remove(&mut self, name: &[u8])
        requires
            old(self).inv(),
        ensures
            final(self).inv(),
            final(self)@ == old(self)@.remove(name@),
    {
        let ghost map = self.map@.remove(name@);
        edit(&mut self.root).remove(TOP, hash(name), name, Ghost(anywhere()));
        proof {
            self.map@ = map;
        }
    }

    pub fn is_empty(&self) -> (empty: bool)
        requires
            self.inv(),
        ensures
            empty == self@.dom().is_empty(),
    {
        let empty = self.root.is_empty(TOP, Ghost(anywhere()));
        proof {
            if empty {
                assert forall|k: Seq<u8>| !self.map@.contains_key(k) by {
                    assert(find(*self.root, TOP, k) is None);
                }
                assert(self.map@.dom() =~= Set::empty());
            } else {
                let name = choose|name: Seq<u8>| #[trigger] find(*self.root, TOP, name) is Some && anywhere()(digest(name));
                assert(self.map@.contains_key(name));
            }
        }
        empty
    }
}

} // verus!
impl Names {
    /// hash order from `from`: a stable place to resume
    pub fn from(&self, from: u64) -> impl Iterator<Item = (u64, &[u8], Ino)> {
        let mut levels = Vec::new();
        below(&self.root, TOP, from, &mut levels);
        let mut leaf: std::slice::Iter<Entry> = [].iter();
        std::iter::from_fn(move || loop {
            if let Some(entry) = leaf.next() {
                return Some((entry.hash, entry.name.as_slice(), entry.ino));
            }
            match levels.pop()? {
                Below::Leaf(entries) => leaf = entries.iter(),
                Below::Branch(kids) => {
                    levels.extend(kids.iter().rev().flatten().map(|kid| at(kid)))
                }
            }
        })
    }
}

/// what is left to list, the next one last
enum Below<'a> {
    Leaf(&'a [Entry]),
    Branch(&'a [Option<Arc<Table>>]),
}

fn at(table: &Table) -> Below<'_> {
    match table {
        Table::Leaf(leaf) => Below::Leaf(leaf),
        Table::Branch(kids) => Below::Branch(kids),
    }
}

/// down to where `from` is or would be
fn below<'a>(table: &'a Table, shift: u32, from: u64, levels: &mut Vec<Below<'a>>) {
    match table {
        Table::Leaf(leaf) => {
            let first = leaf.partition_point(|entry| entry.hash < from);
            levels.push(Below::Leaf(&leaf[first..]));
        }
        Table::Branch(kids) => {
            let i = slot_of(from, shift);
            levels.push(Below::Branch(&kids[i + 1..]));
            if let Some(kid) = &kids[i] {
                below(kid, shift - 4, from, levels);
            }
        }
    }
}

impl Clone for Entry {
    fn clone(&self) -> Entry {
        Entry {
            name: self.name.clone(),
            ..*self
        }
    }
}

impl Clone for Table {
    fn clone(&self) -> Table {
        match self {
            Table::Leaf(leaf) => Table::Leaf(leaf.clone()),
            Table::Branch(kids) => Table::Branch(copied(kids)),
        }
    }
}

impl Clone for Names {
    fn clone(&self) -> Names {
        Names {
            root: self.root.clone(),
            map: self.map,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::collections::BTreeMap;

    /// what a listing sees, beside an ordered map. it is not proved
    #[test]
    fn a_listing_has_every_name_once_in_order_from_anywhere() {
        let mut seed = 5u64;
        let mut below = |n: u64| {
            seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1);
            (seed >> 33) % n
        };
        for many in [20, 300, 20_000] {
            let (mut names, mut plain) = (Names::new(), BTreeMap::new());
            let mut copies = Vec::new();
            for step in 0..4 * many {
                let name = format!("name {}", below(many)).into_bytes();
                let h = hash(&name);
                match below(3) {
                    0 => {
                        names.remove(&name);
                        plain.remove(&(h, name));
                    }
                    _ => {
                        names.insert(name.clone(), step);
                        plain.insert((h, name), step);
                    }
                }
                if step % many == 0 {
                    copies.push((names.clone(), plain.clone()));
                }
            }
            copies.push((names, plain));
            for (names, plain) in &copies {
                let from = below(1 << 62);
                for from in [0, from, u64::MAX >> 1] {
                    let mut listed: Vec<_> = (names.from(from))
                        .map(|(h, name, ino)| ((h, name.to_vec()), ino))
                        .collect();
                    assert!(listed.is_sorted_by_key(|((h, _), _)| *h));
                    listed.sort();
                    let there = plain.range((from, Vec::new())..);
                    let there: Vec<_> = there.map(|(k, ino)| (k.clone(), *ino)).collect();
                    assert_eq!(listed, there);
                }
            }
            let (mut names, plain) = copies.pop().unwrap();
            for (_, name) in plain.keys() {
                assert!(!names.is_empty());
                names.remove(name);
            }
            assert!(names.is_empty() && names.from(0).next().is_none());
        }
    }
}
