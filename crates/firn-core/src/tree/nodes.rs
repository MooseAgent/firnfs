//! inode map, O(1) copy, deep as its largest inode needs

use super::node::Node;
use crate::arc::{edit, own, shared};
use crate::model::Ino;
use std::sync::Arc;
#[cfg(verus_keep_ghost)]
use vstd::arithmetic::div_mod::{
    lemma_div_by_multiple_is_strongly_ordered, lemma_div_multiples_vanish,
    lemma_fundamental_div_mod, lemma_fundamental_div_mod_converse,
};
use vstd::prelude::*;

verus! {

const FAN: usize = 64;

/// tallest root's slot: eleven levels cover u64
#[cfg(verus_keep_ghost)]
const TOP: u64 = 0x1000_0000_0000_0000;

/// span 1: nodes in `vals`. else levels in `kids`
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

/// power of 64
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

proof fn key_splits(span: nat, a: nat, b: nat)
    requires
        span > 0,
    ensures
        (a == b) == (a / span == b / span && a % span == b % span),
{
    lemma_fundamental_div_mod(a as int, span as int);
    lemma_fundamental_div_mod(b as int, span as int);
}

/// no power of 64 lies strictly between
proof fn tier_above(span: nat, top: nat)
    requires
        tiered(span),
        tiered(top),
        span < top,
    ensures
        64 * span <= top,
        tiered(64 * span),
    decreases span,
{
    if span > 1 {
        tier_above(span / 64, top / 64);
    }
    assert((64 * span) / 64 == span);
}

/// keys past a level's reach
proof fn beyond(l: &Level, span: nat, key: nat)
    requires
        wf(*l, span),
        tiered(span),
        key >= 64 * span,
    ensures
        find(*l, span, key) is None,
{
    if span > 1 {
        assert(key / span >= 64) by (nonlinear_arith)
            requires
                key >= 64 * span,
                span > 0,
        ;
    }
}

fn blank(span: u64) -> (l: Level)
    requires
        tiered(span as nat),
    ensures
        wf(l, span as nat),
        forall|key: nat| find(l, span as nat, key) is None,
        span != 1 ==> forall|i: int| 0 <= i < FAN ==> l.kids@[i] is None,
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
        // emptied level goes: equal maps, equal shapes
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

spec fn alike(a: Option<Node>, b: Option<Node>) -> bool {
    match (a, b) {
        (Some(a), Some(b)) => a.alike(&b),
        (None, None) => true,
        _ => false,
    }
}

/// shared levels not walked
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

spec fn alike_on(a: Option<Node>, b: Option<Node>, body: Seq<u8>) -> bool {
    match (a, b) {
        (Some(a), Some(b)) => crate::model::same_but_names(a.model(body), b.model(body)),
        (None, None) => true,
        _ => false,
    }
}

/// since-fork compare: still-shared levels not walked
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
                    proof {
                        x.alike_itself();
                        assert(alike_on(find(*was_a, 1, i as nat), find(*was_b, 1, i as nat), body));
                    }
                    match (&was_a.vals[i], &was_b.vals[i]) {
                        (Some(was_x), Some(was_y)) => (shared(x, was_x) && shared(y, was_y)) || shared(x, y)
                            || x.same_but_names_since(was_x.as_ref(), y.as_ref(), was_y.as_ref(), Ghost(body)),
                        _ => shared(x, y) || x.same_but_names(y.as_ref()),
                    }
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

/// same map, taller root: old root is its first slot
fn raise(root: &Arc<Level>, from: u64, to: u64) -> (top: Arc<Level>)
    requires
        wf(**root, from as nat),
        tiered(from as nat),
        tiered(to as nat),
        from <= to,
    ensures
        wf(*top, to as nat),
        forall|key: nat| #[trigger] find(*top, to as nat, key) == find(**root, from as nat, key),
{
    let (mut top, mut span) = (root.clone(), from);
    while span < to
        invariant
            tiered(span as nat),
            tiered(to as nat),
            tiered(from as nat),
            span <= to,
            wf(*top, span as nat),
            wf(**root, from as nat),
            forall|key: nat| #[trigger] find(*top, span as nat, key) == find(**root, from as nat, key),
        decreases to - span,
    {
        proof {
            tier_above(span as nat, to as nat);
        }
        let ghost under = top;
        let mut up = blank(span * 64);
        up.kids.set(0, Some(top));
        proof {
            assert forall|key: nat| #[trigger] find(up, 64 * span as nat, key) == find(*under, span as nat, key) by {
                let wide = 64 * span as nat;
                if key < wide {
                    assert(key / wide == 0 && key % wide == key) by (nonlinear_arith)
                        requires
                            key < wide,
                    ;
                } else {
                    beyond(&under, span as nat, key);
                    if key / wide < FAN {
                        assert(key / wide != 0) by (nonlinear_arith)
                            requires
                                key >= wide,
                                wide > 0,
                        ;
                    }
                }
            }
        }
        top = Arc::new(up);
        span = span * 64;
    }
    top
}

pub struct Nodes {
    root: Arc<Level>,
    /// one root slot's reach. only grows
    span: u64,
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
        &&& tiered(self.span as nat)
        &&& self.span <= TOP
        &&& wf(*self.root, self.span as nat)
        &&& forall|ino: Ino| #[trigger] find(*self.root, self.span as nat, ino as nat) == self.map@.get(ino)
        &&& forall|key: nat| u64::MAX < key ==> #[trigger] find(*self.root, self.span as nat, key) is None
    }

    pub fn new() -> (nodes: Nodes)
        ensures
            nodes.inv(),
            nodes@ == Map::<Ino, Node>::empty(),
    {
        Nodes { root: Arc::new(blank(1)), span: 1, count: 0, map: Ghost(Map::empty()) }
    }

    pub fn fork(&self) -> (nodes: Nodes)
        ensures
            nodes == *self,
    {
        Nodes { root: self.root.clone(), span: self.span, count: self.count, map: self.map }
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
        if ino / 64 >= self.span {
            proof {
                beyond(&self.root, self.span as nat, ino as nat);
            }
            return None;
        }
        seek(self.root.as_ref(), self.span, ino)
    }

    /// root tall enough for `ino`
    fn reach(&mut self, ino: Ino)
        requires
            old(self).inv(),
        ensures
            final(self).inv(),
            final(self)@ == old(self)@,
            ino < 64 * final(self).span,
    {
        let mut span = self.span;
        proof {
            assert(tiered(TOP as nat)) by (compute_only);
        }
        while ino / 64 >= span
            invariant
                tiered(span as nat),
                tiered(TOP as nat),
                self.span <= span <= TOP,
            decreases TOP - span,
        {
            proof {
                tier_above(span as nat, TOP as nat);
            }
            span = span * 64;
        }
        self.root = raise(&self.root, self.span, span);
        self.span = span;
    }

    pub fn put(&mut self, ino: Ino, node: Node)
        requires
            old(self).inv(),
        ensures
            final(self).inv(),
            final(self)@ == old(self)@.insert(ino, node),
    {
        self.reach(ino);
        let ghost under = self.root;
        let was = set(edit(&mut self.root), self.span, ino, Some(Arc::new(node)));
        if was.is_none() && self.count < usize::MAX {
            self.count += 1;
        }
        proof {
            self.map@ = self.map@.insert(ino, node);
            assert forall|key: nat| key >= 64 * self.span implies #[trigger] find(
                *self.root,
                self.span as nat,
                key,
            ) == find(*under, self.span as nat, key) by {
                beyond(&self.root, self.span as nat, key);
                beyond(&under, self.span as nat, key);
            }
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
        let ghost under = self.root;
        proof {
            if ino >= 64 * self.span {
                beyond(&under, self.span as nat, ino as nat);
            }
        }
        let was = set(edit(&mut self.root), self.span, ino, None);
        if self.count > 0 {
            self.count -= 1;
        }
        proof {
            self.map@ = self.map@.remove(ino);
            assert forall|key: nat| key >= 64 * self.span implies #[trigger] find(
                *self.root,
                self.span as nat,
                key,
            ) == find(*under, self.span as nat, key) by {
                beyond(&self.root, self.span as nat, key);
                beyond(&under, self.span as nat, key);
            }
        }
        own(was.unwrap())
    }

    pub fn alike(&self, other: &Nodes) -> (yes: bool)
        requires
            self.inv(),
            other.inv(),
        ensures
            yes ==> self@.dom() == other@.dom() && forall|ino: Ino|
                self@.contains_key(ino) ==> (#[trigger] self@[ino]).alike(&other@[ino]),
    {
        let span = top(self.span, other.span);
        let (mine, theirs) = (raise(&self.root, self.span, span), raise(&other.root, other.span, span));
        let yes = shared(&mine, &theirs) || levels_alike(mine.as_ref(), theirs.as_ref(), span);
        proof {
            if yes {
                assert forall|ino: Ino| alike(#[trigger] self@.get(ino), other@.get(ino)) by {
                    let (a, b) = (find(*mine, span as nat, ino as nat), find(*theirs, span as nat, ino as nat));
                    assert(a == find(*self.root, self.span as nat, ino as nat));
                    assert(b == find(*other.root, other.span as nat, ino as nat));
                    if ino >= 64 * span {
                        beyond(&mine, span as nat, ino as nat);
                        beyond(&theirs, span as nat, ino as nat);
                    } else if *mine == *theirs {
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

    /// since-fork compare: time in what changed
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
        let span = top(top(self.span, was.span), top(other.span, other_was.span));
        let a = raise(&self.root, self.span, span);
        let was_a = raise(&was.root, was.span, span);
        let b = raise(&other.root, other.span, span);
        let was_b = raise(&other_was.root, other_was.span, span);
        proof {
            assert forall|key: nat| alike_on(#[trigger] find(*was_a, span as nat, key), find(*was_b, span as nat, key), body) by {
                assert(find(*was_a, span as nat, key) == find(*was.root, was.span as nat, key));
                assert(find(*was_b, span as nat, key) == find(*other_was.root, other_was.span as nat, key));
                if key <= u64::MAX {
                    let ino = key as Ino;
                    assert(find(*was.root, was.span as nat, ino as nat) == was@.get(ino));
                    assert(find(*other_was.root, other_was.span as nat, ino as nat) == other_was@.get(ino));
                    assert(was@.contains_key(ino) == other_was@.contains_key(ino));
                }
            }
        }
        let yes = levels_alike_since(a.as_ref(), was_a.as_ref(), b.as_ref(), was_b.as_ref(), span, Ghost(body));
        proof {
            if yes {
                assert forall|ino: Ino| alike_on(#[trigger] self@.get(ino), other@.get(ino), body) by {
                    assert(find(*a, span as nat, ino as nat) == find(*self.root, self.span as nat, ino as nat));
                    assert(find(*b, span as nat, ino as nat) == find(*other.root, other.span as nat, ino as nat));
                    if ino >= 64 * span {
                        beyond(&a, span as nat, ino as nat);
                        beyond(&b, span as nat, ino as nat);
                    }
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

fn top(a: u64, b: u64) -> (c: u64)
    ensures
        c == a || c == b,
        a <= c,
        b <= c,
{
    if a > b {
        a
    } else {
        b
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

/// smallest inode at or above `from`
fn at_or_above(level: &Level, span: u64, base: Ino, from: Ino) -> Option<Ino> {
    let first = (from.saturating_sub(base) / span) as usize;
    if span == 1 {
        let vals = level.vals.iter().enumerate().skip(first);
        let (slot, _) = vals.into_iter().find(|(_, val)| val.is_some())?;
        return Some(base + slot as u64);
    }
    let kids = level.kids.iter().enumerate().skip(first);
    kids.filter_map(|(slot, kid)| Some((slot, kid.as_ref()?)))
        .find_map(|(slot, kid)| {
            at_or_above(kid, span / FAN as u64, base + slot as u64 * span, from)
        })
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
        // root slots past last inode never filled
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

/// unequal heights: taller's first slot covers the shorter tree
fn uneven<'a>(a: (Option<&'a Level>, u64), b: (Option<&'a Level>, u64), out: &mut Vec<Change<'a>>) {
    let ((a, a_span), (b, b_span)) = (a, b);
    if a_span == b_span {
        return differ(a, b, a_span, 0, out);
    }
    let span = a_span.max(b_span);
    let below = span / FAN as u64;
    let kid = |l: Option<&'a Level>, slot: usize| l.and_then(|l| l.kids[slot].as_deref());
    match a_span > b_span {
        true => uneven((kid(a, 0), below), (b, b_span), out),
        false => uneven((a, a_span), (kid(b, 0), below), out),
    }
    for slot in 1..FAN {
        let at = (slot as u64).wrapping_mul(span);
        match a_span > b_span {
            true => differ(kid(a, slot), None, below, at, out),
            false => differ(None, kid(b, slot), below, at, out),
        }
    }
}

impl Nodes {
    /// time in what differs
    pub fn diff<'a>(&'a self, other: &'a Nodes) -> Vec<Change<'a>> {
        let mut out = Vec::new();
        if !Arc::ptr_eq(&self.root, &other.root) {
            uneven(
                (Some(&self.root), self.span),
                (Some(&other.root), other.span),
                &mut out,
            );
        }
        out
    }

    pub fn len(&self) -> usize {
        self.count
    }

    pub fn last(&self) -> Option<Ino> {
        let (mut level, mut span, mut base) = (&*self.root, self.span, 0);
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

    pub fn next(&self, from: Ino) -> Option<Ino> {
        at_or_above(&self.root, self.span, 0, from)
    }

    /// rising inode
    pub fn iter(&self) -> impl Iterator<Item = (Ino, &Node)> {
        let mut out = Vec::with_capacity(self.count);
        walk(&self.root, self.span, 0, &mut out);
        out.into_iter()
    }
}
