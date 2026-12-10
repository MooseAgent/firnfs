//! The nodes of a tree: a map from inode to node that copies in constant
//! time. A copy shares everything with its source until one of them
//! changes, and a change copies one path from the root.

use super::node::Node;
use crate::model::Ino;
use std::sync::Arc;
#[cfg(verus_keep_ghost)]
use vstd::arithmetic::div_mod::{
    lemma_div_by_multiple_is_strongly_ordered, lemma_div_multiples_vanish,
    lemma_fundamental_div_mod, lemma_fundamental_div_mod_converse,
};
use vstd::prelude::*;

verus! {

/// Slots per level. Eleven levels of 64 cover every inode.
const FAN: usize = 64;

/// Inodes under one slot of the root.
const TOP: u64 = 0x1000_0000_0000_0000;

/// The value behind `a`, to change in place. Not verified: `Arc::make_mut`
/// hands out the value itself when nothing else holds it and a copy of it
/// otherwise, and a copy equals what it was copied from.
#[verifier::external_body]
fn edit<T: Clone>(a: &mut Arc<T>) -> (t: &mut T)
    ensures
        *t == **old(a),
        **final(a) == *final(t),
{
    Arc::make_mut(a)
}

/// The value behind `a`, moved out if nothing else holds it and copied
/// otherwise. Not verified, for the same reason as `edit`.
#[verifier::external_body]
fn own<T: Clone>(a: Arc<T>) -> (t: T)
    ensures
        t == *a,
{
    Arc::unwrap_or_clone(a)
}

/// Not verified: two handles to one allocation hold one value.
#[verifier::external_body]
fn shared<T>(a: &Arc<T>, b: &Arc<T>) -> (same: bool)
    ensures
        same ==> **a == **b,
{
    Arc::ptr_eq(a, b)
}

/// One level of the map. `span` inodes lie under each slot: a level with
/// `span` one holds nodes in `vals`, any other holds levels in `kids`.
pub struct Level {
    kids: Vec<Option<Arc<Level>>>,
    vals: Vec<Option<Arc<Node>>>,
}

spec fn find(l: Level, span: nat, key: nat) -> Option<Node>
    decreases span,
{
    if span == 1 {
        if key < l.vals@.len() {
            match l.vals@[key as int] {
                Some(v) => Some(*v),
                None => None,
            }
        } else {
            None
        }
    } else if span > 1 && key / span < l.kids@.len() {
        match l.kids@[(key / span) as int] {
            Some(k) => find(*k, span / 64, key % span),
            None => None,
        }
    } else {
        None
    }
}

/// A power of 64: what `span` is at some level.
spec fn tiered(span: nat) -> bool
    decreases span,
{
    span == 1 || (span > 1 && span % 64 == 0 && tiered(span / 64))
}

spec fn wf(l: Level, span: nat) -> bool
    decreases span,
{
    if span == 1 {
        l.vals@.len() == FAN
    } else {
        &&& tiered(span)
        &&& l.kids@.len() == FAN
        &&& forall|i: int| 0 <= i < FAN ==> (#[trigger] l.kids@[i] matches Some(k) ==> wf(*k, span / 64))
    }
}

proof fn slot_in_range(span: nat, key: nat)
    requires
        span > 0,
        key < 64 * span,
    ensures
        key / span < 64,
{
    lemma_div_by_multiple_is_strongly_ordered(key as int, 64 * span as int, 64, span as int);
    lemma_div_multiples_vanish(64, span as int);
}

/// Two keys under one level are equal when they pick the same slot and
/// agree below it.
proof fn key_splits(span: nat, a: nat, b: nat)
    requires
        span > 0,
    ensures
        (a == b) == (a / span == b / span && a % span == b % span),
{
    lemma_fundamental_div_mod(a as int, span as int);
    lemma_fundamental_div_mod(b as int, span as int);
}

fn blank(span: u64) -> (l: Level)
    requires
        tiered(span as nat),
    ensures
        wf(l, span as nat),
        forall|key: nat| find(l, span as nat, key) is None,
{
    let mut kids = Vec::new();
    let mut vals = Vec::new();
    let mut i = 0;
    while i < FAN
        invariant
            i <= FAN,
            span == 1 ==> vals@.len() == i && kids@.len() == 0,
            span != 1 ==> kids@.len() == i && vals@.len() == 0,
            forall|j: int| 0 <= j < vals@.len() ==> vals@[j] is None,
            forall|j: int| 0 <= j < kids@.len() ==> kids@[j] is None,
        decreases FAN - i,
    {
        if span == 1 {
            vals.push(None);
        } else {
            kids.push(None);
        }
        i += 1;
    }
    Level { kids, vals }
}

/// Whether the level holds nothing. Never a false positive.
fn hollow(l: &Level, span: u64) -> (yes: bool)
    requires
        wf(*l, span as nat),
    ensures
        yes ==> forall|key: nat| find(*l, span as nat, key) is None,
{
    let mut i = 0;
    while i < FAN
        invariant
            i <= FAN,
            wf(*l, span as nat),
            forall|j: int| 0 <= j < i ==> if span == 1 {
                l.vals@[j] is None
            } else {
                l.kids@[j] is None
            },
        decreases FAN - i,
    {
        let free = if span == 1 {
            l.vals[i].is_none()
        } else {
            l.kids[i].is_none()
        };
        if !free {
            return false;
        }
        i += 1;
    }
    true
}

fn seek(l: &Level, span: u64, key: u64) -> (found: Option<&Node>)
    requires
        wf(*l, span as nat),
        key < 64 * span,
    ensures
        match found {
            Some(node) => find(*l, span as nat, key as nat) == Some(*node),
            None => find(*l, span as nat, key as nat) is None,
        },
    decreases span,
{
    if span == 1 {
        match &l.vals[key as usize] {
            Some(v) => Some(v.as_ref()),
            None => None,
        }
    } else {
        proof {
            slot_in_range(span as nat, key as nat);
        }
        match &l.kids[(key / span) as usize] {
            Some(k) => seek(k.as_ref(), span / 64, key % span),
            None => None,
        }
    }
}

/// Puts `val` at `key` and returns what was there.
fn set(l: &mut Level, span: u64, key: u64, val: Option<Arc<Node>>) -> (was: Option<Arc<Node>>)
    requires
        wf(*old(l), span as nat),
        key < 64 * span,
    ensures
        wf(*final(l), span as nat),
        match was {
            Some(node) => find(*old(l), span as nat, key as nat) == Some(*node),
            None => find(*old(l), span as nat, key as nat) is None,
        },
        forall|other: nat|
            other < 64 * span ==> #[trigger] find(*final(l), span as nat, other) == if other == key {
                match val {
                    Some(node) => Some(*node),
                    None => None,
                }
            } else {
                find(*old(l), span as nat, other)
            },
    decreases span,
{
    if span == 1 {
        let mut slot = val;
        core::mem::swap(&mut slot, &mut l.vals[key as usize]);
        slot
    } else {
        proof {
            slot_in_range(span as nat, key as nat);
        }
        let at = (key / span) as usize;
        let ghost before = *l;
        let mut slot = None;
        core::mem::swap(&mut slot, &mut l.kids[at]);
        let mut kid = match slot {
            Some(kid) => kid,
            None => Arc::new(blank(span / 64)),
        };
        let ghost below = kid;
        let clearing = val.is_none();
        let was = set(edit(&mut kid), span / 64, key % span, val);
        let ghost after = kid;
        // An emptied level goes, so that equal maps have equal shapes.
        l.kids[at] = if clearing && hollow(kid.as_ref(), span / 64) {
            None
        } else {
            Some(kid)
        };
        proof {
            assert forall|other: nat| other < 64 * span implies #[trigger] find(*l, span as nat, other)
                == if other == key {
                match val {
                    Some(node) => Some(*node),
                    None => None,
                }
            } else {
                find(before, span as nat, other)
            } by {
                slot_in_range(span as nat, other);
                key_splits(span as nat, other, key as nat);
                if other / (span as nat) == at {
                    assert(find(*l, span as nat, other) == find(*after, (span / 64) as nat, other % (span as nat)));
                    assert(find(before, span as nat, other) == find(
                        *below,
                        (span / 64) as nat,
                        other % (span as nat),
                    ));
                } else {
                    assert(l.kids@[(other / (span as nat)) as int] == before.kids@[(other / (span as nat)) as int]);
                }
            }
            assert forall|i: int| 0 <= i < FAN implies (#[trigger] l.kids@[i] matches Some(k) ==> wf(
                *k,
                (span / 64) as nat,
            )) by {
                if i != at {
                    assert(l.kids@[i] == before.kids@[i]);
                }
            }
        }
        was
    }
}

/// What two maps hold at one key, compared by `Node::same_but_names`.
spec fn alike(a: Option<Node>, b: Option<Node>) -> bool {
    match (a, b) {
        (Some(a), Some(b)) => a.alike(&b),
        (None, None) => true,
        _ => false,
    }
}

/// Whether two levels hold alike nodes at the same keys. Never a false
/// positive. Levels the two share are not walked.
fn levels_alike(a: &Level, b: &Level, span: u64) -> (yes: bool)
    requires
        wf(*a, span as nat),
        wf(*b, span as nat),
    ensures
        yes ==> forall|key: nat|
            key < 64 * span ==> alike(#[trigger] find(*a, span as nat, key), find(*b, span as nat, key)),
    decreases span,
{
    let mut i = 0;
    while i < FAN
        invariant
            i <= FAN,
            wf(*a, span as nat),
            wf(*b, span as nat),
            forall|key: nat|
                key < 64 * span && key / (span as nat) < i ==> alike(
                    #[trigger] find(*a, span as nat, key),
                    find(*b, span as nat, key),
                ),
        decreases FAN - i,
    {
        let same = if span == 1 {
            match (&a.vals[i], &b.vals[i]) {
                (Some(x), Some(y)) => {
                    proof {
                        x.alike_itself();
                    }
                    shared(x, y) || x.same_but_names(y.as_ref())
                },
                (None, None) => true,
                _ => false,
            }
        } else {
            match (&a.kids[i], &b.kids[i]) {
                (Some(x), Some(y)) => {
                    proof {
                        assert forall|key: nat| alike(#[trigger] find(**x, (span / 64) as nat, key), find(**x, (span / 64) as nat, key)) by {
                            if let Some(node) = find(**x, (span / 64) as nat, key) {
                                node.alike_itself();
                            }
                        }
                    }
                    shared(x, y) || levels_alike(x.as_ref(), y.as_ref(), span / 64)
                },
                (None, None) => true,
                _ => false,
            }
        };
        if !same {
            return false;
        }
        proof {
            assert forall|key: nat| key < 64 * span && key / (span as nat) < i + 1 implies alike(
                #[trigger] find(*a, span as nat, key),
                find(*b, span as nat, key),
            ) by {
                if key / (span as nat) == i {
                    if span == 1 {
                        assert(key / 1 == key);
                        assert(key == i);
                        assert(alike(find(*a, 1, key), find(*b, 1, key)));
                    } else {
                        let below = key % (span as nat);
                        assert(below < 64 * (span / 64));
                        if let (Some(x), Some(y)) = (a.kids@[i as int], b.kids@[i as int]) {
                            assert(find(*a, span as nat, key) == find(*x, (span / 64) as nat, below));
                            assert(find(*b, span as nat, key) == find(*y, (span / 64) as nat, below));
                            assert(alike(find(*x, (span / 64) as nat, below), find(*y, (span / 64) as nat, below)));
                        }
                    }
                }
            }
        }
        i += 1;
    }
    proof {
        assert forall|key: nat| key < 64 * span implies alike(
            #[trigger] find(*a, span as nat, key),
            find(*b, span as nat, key),
        ) by {
            slot_in_range(span as nat, key);
        }
    }
    true
}

/// `alike`, on a device holding `body`.
spec fn alike_on(a: Option<Node>, b: Option<Node>, body: Seq<u8>) -> bool {
    match (a, b) {
        (Some(a), Some(b)) => crate::model::same_but_names(a.model(body), b.model(body)),
        (None, None) => true,
        _ => false,
    }
}

/// `levels_alike` for two levels that each came from another by a few
/// changes, when those two others are known to be alike. Where `a` still
/// shares with `was_a` and `b` with `was_b`, nothing is walked: the time
/// taken follows what changed, not what the levels hold.
fn levels_alike_since(
    a: &Level,
    was_a: &Level,
    b: &Level,
    was_b: &Level,
    span: u64,
    Ghost(body): Ghost<Seq<u8>>,
) -> (yes: bool)
    requires
        wf(*a, span as nat),
        wf(*was_a, span as nat),
        wf(*b, span as nat),
        wf(*was_b, span as nat),
        forall|key: nat|
            key < 64 * span ==> alike_on(
                #[trigger] find(*was_a, span as nat, key),
                find(*was_b, span as nat, key),
                body,
            ),
    ensures
        yes ==> forall|key: nat|
            key < 64 * span ==> alike_on(#[trigger] find(*a, span as nat, key), find(*b, span as nat, key), body),
    decreases span,
{
    let mut i = 0;
    while i < FAN
        invariant
            i <= FAN,
            wf(*a, span as nat),
            wf(*was_a, span as nat),
            wf(*b, span as nat),
            wf(*was_b, span as nat),
            forall|key: nat|
                key < 64 * span ==> alike_on(
                    #[trigger] find(*was_a, span as nat, key),
                    find(*was_b, span as nat, key),
                    body,
                ),
            forall|key: nat|
                key < 64 * span && key / (span as nat) < i ==> alike_on(
                    #[trigger] find(*a, span as nat, key),
                    find(*b, span as nat, key),
                    body,
                ),
        decreases FAN - i,
    {
        let same = if span == 1 {
            match (&a.vals[i], &b.vals[i]) {
                (Some(x), Some(y)) => {
                    let kept = match (&was_a.vals[i], &was_b.vals[i]) {
                        (Some(was_x), Some(was_y)) => shared(x, was_x) && shared(y, was_y),
                        _ => false,
                    };
                    proof {
                        x.alike_itself();
                        assert(alike_on(find(*was_a, 1, i as nat), find(*was_b, 1, i as nat), body));
                    }
                    kept || shared(x, y) || x.same_but_names(y.as_ref())
                },
                (None, None) => true,
                _ => false,
            }
        } else {
            match (&a.kids[i], &b.kids[i]) {
                (Some(x), Some(y)) => match (&was_a.kids[i], &was_b.kids[i]) {
                    (Some(was_x), Some(was_y)) => {
                        proof {
                            let below = (span / 64) as nat;
                            assert forall|key: nat| key < 64 * below implies alike_on(
                                #[trigger] find(**was_x, below, key),
                                find(**was_y, below, key),
                                body,
                            ) by {
                                let up = i as nat * span as nat + key;
                                lemma_fundamental_div_mod_converse(up as int, span as int, i as int, key as int);
                                assert(up < 64 * span) by (nonlinear_arith)
                                    requires
                                        up == i * span + key,
                                        key < span,
                                        i < 64,
                                ;
                                assert(find(*was_a, span as nat, up) == find(**was_x, below, key));
                                assert(find(*was_b, span as nat, up) == find(**was_y, below, key));
                            }
                        }
                        (shared(x, was_x) && shared(y, was_y)) || levels_alike_since(
                            x.as_ref(),
                            was_x.as_ref(),
                            y.as_ref(),
                            was_y.as_ref(),
                            span / 64,
                            Ghost(body),
                        )
                    },
                    _ => shared(x, y) || levels_alike(x.as_ref(), y.as_ref(), span / 64),
                },
                (None, None) => true,
                _ => false,
            }
        };
        if !same {
            return false;
        }
        proof {
            assert forall|key: nat| key < 64 * span && key / (span as nat) < i + 1 implies alike_on(
                #[trigger] find(*a, span as nat, key),
                find(*b, span as nat, key),
                body,
            ) by {
                if key / (span as nat) == i {
                    if span == 1 {
                        assert(key / 1 == key);
                        assert(key == i);
                        assert(alike_on(find(*was_a, 1, key), find(*was_b, 1, key), body));
                        if let (Some(x), Some(y)) = (a.vals@[i as int], b.vals@[i as int]) {
                            x.alike_itself();
                        }
                        assert(alike_on(find(*a, 1, key), find(*b, 1, key), body));
                    } else {
                        let below = key % (span as nat);
                        assert(below < 64 * (span / 64));
                        assert(alike_on(find(*was_a, span as nat, key), find(*was_b, span as nat, key), body));
                        if let (Some(x), Some(y)) = (a.kids@[i as int], b.kids@[i as int]) {
                            assert(find(*a, span as nat, key) == find(*x, (span / 64) as nat, below));
                            assert(find(*b, span as nat, key) == find(*y, (span / 64) as nat, below));
                            if let Some(node) = find(*x, (span / 64) as nat, below) {
                                node.alike_itself();
                            }
                            assert(alike(find(*x, (span / 64) as nat, below), find(*y, (span / 64) as nat, below))
                                ==> alike_on(
                                find(*x, (span / 64) as nat, below),
                                find(*y, (span / 64) as nat, below),
                                body,
                            ));
                            assert(alike_on(
                                find(*x, (span / 64) as nat, below),
                                find(*y, (span / 64) as nat, below),
                                body,
                            ));
                        }
                    }
                }
            }
        }
        i += 1;
    }
    proof {
        assert forall|key: nat| key < 64 * span implies alike_on(
            #[trigger] find(*a, span as nat, key),
            find(*b, span as nat, key),
            body,
        ) by {
            slot_in_range(span as nat, key);
        }
    }
    true
}

pub struct Nodes {
    root: Arc<Level>,
    count: usize,
    #[allow(dead_code)]
    map: Ghost<Map<Ino, Node>>,
}

impl View for Nodes {
    type V = Map<Ino, Node>;

    closed spec fn view(&self) -> Map<Ino, Node> {
        self.map@
    }
}

impl Nodes {
    pub closed spec fn inv(&self) -> bool {
        &&& wf(*self.root, TOP as nat)
        &&& forall|ino: Ino| #[trigger] find(*self.root, TOP as nat, ino as nat) == self.map@.get(ino)
        &&& forall|key: nat| u64::MAX < key < 64 * TOP ==> #[trigger] find(*self.root, TOP as nat, key) is None
    }

    pub fn new() -> (nodes: Nodes)
        ensures
            nodes.inv(),
            nodes@ == Map::<Ino, Node>::empty(),
    {
        assert(tiered(TOP as nat)) by (compute_only);
        Nodes { root: Arc::new(blank(TOP)), count: 0, map: Ghost(Map::empty()) }
    }

    /// A copy that shares every level with `self`.
    pub fn fork(&self) -> (nodes: Nodes)
        ensures
            nodes == *self,
    {
        Nodes { root: self.root.clone(), count: self.count, map: self.map }
    }

    pub fn get(&self, ino: Ino) -> (node: Option<&Node>)
        requires
            self.inv(),
        ensures
            match node {
                Some(node) => self@.contains_key(ino) && self@[ino] == *node,
                None => !self@.contains_key(ino),
            },
    {
        seek(self.root.as_ref(), TOP, ino)
    }

    pub fn put(&mut self, ino: Ino, node: Node)
        requires
            old(self).inv(),
        ensures
            final(self).inv(),
            final(self)@ == old(self)@.insert(ino, node),
    {
        let was = set(edit(&mut self.root), TOP, ino, Some(Arc::new(node)));
        if was.is_none() && self.count < usize::MAX {
            self.count += 1;
        }
        proof {
            self.map@ = self.map@.insert(ino, node);
        }
    }

    pub fn take(&mut self, ino: Ino) -> (node: Node)
        requires
            old(self).inv(),
            old(self)@.contains_key(ino),
        ensures
            final(self).inv(),
            final(self)@ == old(self)@.remove(ino),
            node == old(self)@[ino],
    {
        let was = set(edit(&mut self.root), TOP, ino, None);
        if self.count > 0 {
            self.count -= 1;
        }
        proof {
            self.map@ = self.map@.remove(ino);
        }
        own(was.unwrap())
    }

    /// Whether the two maps have the same inodes and alike nodes at each.
    /// Never a false positive.
    pub fn alike(&self, other: &Nodes) -> (yes: bool)
        requires
            self.inv(),
            other.inv(),
        ensures
            yes ==> self@.dom() == other@.dom() && forall|ino: Ino|
                self@.contains_key(ino) ==> (#[trigger] self@[ino]).alike(&other@[ino]),
    {
        let yes = shared(&self.root, &other.root) || levels_alike(self.root.as_ref(), other.root.as_ref(), TOP);
        proof {
            if yes {
                assert forall|ino: Ino| alike(#[trigger] self@.get(ino), other@.get(ino)) by {
                    let (a, b) = (find(*self.root, TOP as nat, ino as nat), find(*other.root, TOP as nat, ino as nat));
                    if *self.root == *other.root {
                        if let Some(node) = a {
                            node.alike_itself();
                        }
                    } else {
                        assert(alike(a, b));
                    }
                }
                assert forall|ino: Ino| self@.contains_key(ino) == other@.contains_key(ino) by {
                    assert(alike(self@.get(ino), other@.get(ino)));
                }
                assert(self@.dom() =~= other@.dom());
                assert forall|ino: Ino| self@.contains_key(ino) implies (#[trigger] self@[ino]).alike(
                    &other@[ino],
                ) by {
                    assert(alike(self@.get(ino), other@.get(ino)));
                }
            }
        }
        yes
    }

    /// `alike` on a device holding `body`, for two maps that each came
    /// from another by a few changes, when those two others are alike.
    /// Takes time in what changed.
    pub fn alike_since(&self, was: &Nodes, other: &Nodes, other_was: &Nodes, Ghost(body): Ghost<Seq<u8>>) -> (yes:
        bool)
        requires
            self.inv(),
            was.inv(),
            other.inv(),
            other_was.inv(),
            was@.dom() == other_was@.dom(),
            forall|ino: Ino|
                was@.contains_key(ino) ==> crate::model::same_but_names(
                    (#[trigger] was@[ino]).model(body),
                    other_was@[ino].model(body),
                ),
        ensures
            yes ==> self@.dom() == other@.dom() && forall|ino: Ino|
                self@.contains_key(ino) ==> crate::model::same_but_names(
                    (#[trigger] self@[ino]).model(body),
                    other@[ino].model(body),
                ),
    {
        proof {
            assert forall|key: nat| key < 64 * TOP implies alike_on(
                #[trigger] find(*was.root, TOP as nat, key),
                find(*other_was.root, TOP as nat, key),
                body,
            ) by {
                if key > u64::MAX {
                    assert(find(*was.root, TOP as nat, key) is None);
                    assert(find(*other_was.root, TOP as nat, key) is None);
                }
                let ino = key as Ino;
                assert(find(*was.root, TOP as nat, ino as nat) == was@.get(ino));
                assert(find(*other_was.root, TOP as nat, ino as nat) == other_was@.get(ino));
                assert(was@.contains_key(ino) == other_was@.contains_key(ino));
                if was@.contains_key(ino) {
                    assert(crate::model::same_but_names(was@[ino].model(body), other_was@[ino].model(body)));
                }
            }
        }
        let yes = levels_alike_since(
            self.root.as_ref(),
            was.root.as_ref(),
            other.root.as_ref(),
            other_was.root.as_ref(),
            TOP,
            Ghost(body),
        );
        proof {
            if yes {
                assert forall|ino: Ino| alike_on(#[trigger] self@.get(ino), other@.get(ino), body) by {
                    assert(alike_on(
                        find(*self.root, TOP as nat, ino as nat),
                        find(*other.root, TOP as nat, ino as nat),
                        body,
                    ));
                }
                assert forall|ino: Ino| self@.contains_key(ino) == other@.contains_key(ino) by {
                    assert(alike_on(self@.get(ino), other@.get(ino), body));
                }
                assert(self@.dom() =~= other@.dom());
                assert forall|ino: Ino| self@.contains_key(ino) implies crate::model::same_but_names(
                    (#[trigger] self@[ino]).model(body),
                    other@[ino].model(body),
                ) by {
                    assert(alike_on(self@.get(ino), other@.get(ino), body));
                }
            }
        }
        yes
    }
}

} // verus!
impl Clone for Level {
    fn clone(&self) -> Level {
        Level {
            kids: self.kids.clone(),
            vals: self.vals.clone(),
        }
    }
}

fn walk<'a>(level: &'a Level, span: u64, base: Ino, out: &mut Vec<(Ino, &'a Node)>) {
    for (slot, val) in level.vals.iter().enumerate() {
        if let Some(node) = val {
            out.push((base + slot as u64, node));
        }
    }
    for (slot, kid) in level.kids.iter().enumerate() {
        if let Some(kid) = kid {
            walk(kid, span / FAN as u64, base + slot as u64 * span, out);
        }
    }
}

type Change<'a> = (Ino, Option<&'a Node>, Option<&'a Node>);

fn differ<'a>(
    a: Option<&'a Level>,
    b: Option<&'a Level>,
    span: u64,
    base: Ino,
    out: &mut Vec<Change<'a>>,
) {
    for slot in 0..FAN {
        // Slots of the root past the last inode are never filled.
        let at = base.wrapping_add((slot as u64).wrapping_mul(span));
        if span == 1 {
            let val = |l: Option<&'a Level>| l.and_then(|l| l.vals[slot].as_ref());
            match (val(a), val(b)) {
                (None, None) => {}
                (Some(x), Some(y)) if Arc::ptr_eq(x, y) => {}
                (x, y) => out.push((at, x.map(|x| &**x), y.map(|y| &**y))),
            }
        } else {
            let kid = |l: Option<&'a Level>| l.and_then(|l| l.kids[slot].as_ref());
            match (kid(a), kid(b)) {
                (None, None) => {}
                (Some(x), Some(y)) if Arc::ptr_eq(x, y) => {}
                (x, y) => differ(x.map(|x| &**x), y.map(|y| &**y), span / FAN as u64, at, out),
            }
        }
    }
}

impl Nodes {
    /// Inodes at which the two maps do not share a node, with the node
    /// each has. Takes time in what differs, not in what the maps hold.
    pub fn diff<'a>(&'a self, other: &'a Nodes) -> Vec<Change<'a>> {
        let mut out = Vec::new();
        if !Arc::ptr_eq(&self.root, &other.root) {
            differ(Some(&self.root), Some(&other.root), TOP, 0, &mut out);
        }
        out
    }

    pub fn len(&self) -> usize {
        self.count
    }

    /// The largest inode.
    pub fn last(&self) -> Option<Ino> {
        let (mut level, mut span, mut base) = (&*self.root, TOP, 0);
        loop {
            if span == 1 {
                let slot = level.vals.iter().rposition(Option::is_some)?;
                return Some(base + slot as u64);
            }
            let slot = level.kids.iter().rposition(Option::is_some)?;
            (level, base) = (level.kids[slot].as_deref()?, base + slot as u64 * span);
            span /= FAN as u64;
        }
    }

    /// Every node, by rising inode.
    pub fn iter(&self) -> impl Iterator<Item = (Ino, &Node)> {
        let mut out = Vec::with_capacity(self.count);
        walk(&self.root, TOP, 0, &mut out);
        out.into_iter()
    }
}
