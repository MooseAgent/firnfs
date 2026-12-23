//! where a file's blocks are, in a tree over block numbers. a hole is
//! not in it: a file costs what it holds, however long it is

#[cfg(verus_keep_ghost)]
use super::radix::slot_holds;
use super::radix::split;
use crate::arc::{copied, edit, shared};
use crate::disk::{Extent, Sum};
use crate::model::BLOCK;
use std::ops::{ControlFlow, Range};
use std::sync::Arc;
use vstd::prelude::*;

verus! {

/// where a block of a file is. `len` 0: a hole, or space kept for one
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Block {
    pub addr: u64,
    /// of the first `of` bytes: what was written there. a truncation
    /// leaves them as they are
    pub crc: u32,
    pub of: u16,
    /// bytes of the file in it
    pub len: u16,
}

pub const HOLE: Block = Block { addr: 0, crc: 0, of: 0, len: 0 };

/// a hole that a write will find room for
pub const KEPT: Block = Block { addr: 0, crc: 0, of: 1, len: 0 };

pub open spec fn nowhere() -> Extent {
    Extent { addr: 0, len: 0 }
}

impl Block {
    /// a hole has no address
    pub open spec fn extent(self) -> Extent {
        if self.len == 0 {
            nowhere()
        } else {
            Extent { addr: self.addr, len: self.len as u64 }
        }
    }

    /// 1, or 0 for a hole
    fn held(&self) -> u32 {
        if self.of == 0 {
            0
        } else {
            1
        }
    }

    pub fn is_hole(&self) -> (yes: bool)
        ensures
            yes ==> self.len == 0,
    {
        self.len == 0 && self.of == 0
    }

    pub fn is_kept(&self) -> bool {
        self.len == 0 && self.of > 0
    }

    pub fn sum(&self) -> Sum {
        Sum { of: self.of, crc: self.crc }
    }

    /// holes are one, whatever their address
    pub fn same(&self, other: &Block) -> (yes: bool)
        ensures
            yes ==> self.extent() == other.extent(),
    {
        self.len == other.len && self.of == other.of && (self.len == 0 || (self.addr == other.addr && self.crc
            == other.crc))
    }
}

/// block `i` of a run
pub open spec fn piece(at: Extent, i: int) -> Extent {
    Extent {
        addr: (at.addr + i * BLOCK) as u64,
        len: if at.len - i * BLOCK < BLOCK {
            (at.len - i * BLOCK) as u64
        } else {
            BLOCK
        },
    }
}

/// what goes to a range of blocks
pub enum Fill<'a> {
    /// from block `first` on. `sums` begins `skip` blocks before
    Run { first: u64, at: Extent, sums: &'a [u32], skip: u64 },
    One(Block),
    /// holes become kept ones
    Keep,
}

impl Fill<'_> {
    pub open spec fn covers(self, from: int, to: int) -> bool {
        match self {
            Fill::Run { first, at, skip, .. } => {
                &&& first <= from
                &&& (to - first - 1) * BLOCK < at.len
                &&& at.addr + at.len <= u64::MAX
                &&& to - first + skip <= u64::MAX
            },
            _ => true,
        }
    }

    pub open spec fn given(self, k: int, was: Extent) -> Extent {
        match self {
            Fill::Run { first, at, .. } => piece(at, k - first),
            Fill::One(block) => block.extent(),
            Fill::Keep => was,
        }
    }

    fn block(&self, k: u64, was: Block) -> (block: Block)
        requires
            self.covers(k as int, k + 1),
        ensures
            block.extent() == self.given(k as int, was.extent()),
    {
        match self {
            Fill::Run { first, at, sums, skip } => {
                let done = (k - *first) * BLOCK;
                let len = if at.len - done < BLOCK {
                    at.len - done
                } else {
                    BLOCK
                };
                let nth = (k - *first + *skip) as usize;
                let crc = if nth < sums.len() {
                    sums[nth]
                } else {
                    0
                };
                Block { addr: at.addr + done, crc, of: len as u16, len: len as u16 }
            },
            Fill::One(block) => *block,
            Fill::Keep => if was.is_hole() {
                KEPT
            } else {
                was
            },
        }
    }
}

/// 1 MiB of file. a leaf is copied in one piece
const LEAF: usize = 256;

/// few: a copy of a branch counts each of its kids up, far apart in memory
const FAN: usize = 16;

/// the last slot is in use: holes from there on
pub enum Level {
    /// up to `LEAF`. span 1
    Leaf(Vec<Block>),
    /// up to `FAN`
    Branch(Vec<Option<Arc<Level>>>),
}

/// blocks under a level whose slots have `span` each
spec fn reach(span: nat) -> nat {
    if span == 1 {
        LEAF as nat
    } else {
        FAN as nat * span
    }
}

/// span of the next level down
spec fn under(span: nat) -> nat {
    if span == LEAF {
        1
    } else {
        span / 16
    }
}

spec fn tiered(span: nat) -> bool
    decreases span,
{
    span == 1 || {
        &&& 1 <= under(span) < span
        &&& reach(under(span)) == span
        &&& tiered(under(span))
    }
}

proof fn tier_up(span: nat)
    requires
        tiered(span),
    ensures
        tiered(reach(span)),
        under(reach(span)) == span,
        span < reach(span),
        span == 1 || span >= LEAF,
    decreases span,
{
    if span > 1 {
        tier_up(under(span));
        assert((16 * span) / 16 == span);
    }
}

/// none lies strictly between two neighbours
proof fn tier_above(span: nat, top: nat)
    requires
        tiered(span),
        tiered(top),
        span < top,
    ensures
        span <= under(top),
        reach(span) <= top,
    decreases span + top,
{
    let next = under(top);
    if span < next {
        tier_above(span, next);
    } else if next < span {
        tier_above(next, span);
    }
}

fn step(span: u64) -> (next: u64)
    ensures
        next == under(span as nat),
{
    if span == LEAF as u64 {
        1
    } else {
        span / 16
    }
}

/// a file has less than 2^32 blocks
fn reach_of(span: u64) -> (blocks: u64)
    requires
        span <= u32::MAX,
    ensures
        blocks == reach(span as nat),
        blocks <= 0x100_0000_0000,
{
    if span == 1 {
        LEAF as u64
    } else {
        assert(FAN * span <= 0x100_0000_0000) by (nonlinear_arith)
            requires
                FAN == 16,
                span <= u32::MAX,
        ;
        FAN as u64 * span
    }
}

spec fn find(l: Level, span: nat, k: nat) -> Extent
    decreases span,
{
    match l {
        Level::Leaf(blocks) => if k < blocks@.len() {
            blocks@[k as int].extent()
        } else {
            nowhere()
        },
        Level::Branch(kids) => if under(span) < span && k / span < kids@.len() {
            match kids@[(k / span) as int] {
                Some(kid) => find(*kid, under(span), k % span),
                None => nowhere(),
            }
        } else {
            nowhere()
        },
    }
}

spec fn wf(l: Level, span: nat) -> bool
    decreases span,
{
    match l {
        Level::Leaf(blocks) => span == 1 && blocks@.len() <= LEAF,
        Level::Branch(kids) => {
            &&& span > 1
            &&& tiered(span)
            &&& kids@.len() <= FAN
            &&& forall|i: int| 0 <= i < kids@.len() ==> (#[trigger] kids@[i] matches Some(kid) ==> wf(*kid, under(span)))
        },
    }
}

/// holes past a level's reach
proof fn beyond(l: Level, span: nat, k: nat)
    requires
        wf(l, span),
        k >= reach(span),
    ensures
        find(l, span, k) == nowhere(),
{
    if span > 1 {
        slot_holds(span, FAN as nat, FAN as nat, k);
    }
}

impl Level {
    /// `room`: slots about to be used
    fn new(span: u64, room: usize) -> (l: Level)
        requires
            tiered(span as nat),
        ensures
            wf(l, span as nat),
            forall|k: nat| #[trigger] find(l, span as nat, k) == nowhere(),
    {
        if span == 1 {
            Level::Leaf(Vec::with_capacity(room))
        } else {
            Level::Branch(Vec::with_capacity(1))
        }
    }

    fn is_empty(&self, Ghost(span): Ghost<nat>) -> (yes: bool)
        ensures
            yes ==> forall|k: nat| #[trigger] find(*self, span, k) == nowhere(),
    {
        match self {
            Level::Leaf(blocks) => blocks.len() == 0,
            Level::Branch(kids) => kids.len() == 0,
        }
    }

    fn get(&self, span: u64, k: u64) -> (block: Block)
        requires
            wf(*self, span as nat),
        ensures
            block.extent() == find(*self, span as nat, k as nat),
        decreases span,
    {
        match self {
            Level::Leaf(blocks) => if k < blocks.len() as u64 {
                blocks[k as usize]
            } else {
                HOLE
            },
            Level::Branch(kids) => {
                let (i, rest) = split(k, span);
                if i < kids.len() as u64 {
                    match &kids[i as usize] {
                        Some(kid) => kid.get(step(span), rest),
                        None => HOLE,
                    }
                } else {
                    HOLE
                }
            },
        }
    }

    /// the leaf that block `k` is in
    fn leaf(&self, span: u64, k: u64) -> (found: Leaf<'_>)
        requires
            wf(*self, span as nat),
            k < reach(span as nat) <= u64::MAX,
        ensures
            found.from <= k < found.to <= reach(span as nat),
            forall|j: nat| found.from <= j < found.to ==> #[trigger] found.find(j) == find(*self, span as nat, j),
        decreases span,
    {
        match self {
            Level::Leaf(blocks) => Leaf { blocks: Some(blocks), from: 0, to: LEAF as u64 },
            Level::Branch(kids) => {
                let (i, rest) = split(k, span);
                let none = Leaf { blocks: None, from: k, to: k + 1 };
                if i >= kids.len() as u64 {
                    return none;
                }
                let Some(kid) = &kids[i as usize] else {
                    return none;
                };
                proof {
                    slot_holds(span as nat, FAN as nat, i as nat, k as nat);
                    slot_holds(span as nat, FAN as nat, (i + 1) as nat, 0);
                }
                let there = kid.leaf(step(span), rest);
                let start = i * span;
                let found = Leaf { from: start + there.from, to: start + there.to, ..there };
                proof {
                    assert forall|j: nat| found.from <= j < found.to implies #[trigger] found.find(j) == find(
                        *self,
                        span as nat,
                        j,
                    ) by {
                        slot_holds(span as nat, FAN as nat, i as nat, j);
                        assert(there.find((j - start) as nat) == find(**kid, under(span as nat), (j - start) as nat));
                    }
                }
                found
            },
        }
    }

    /// blocks `from` to `to`, `base` further on in the file. how many
    /// more are held, wrapping
    fn fill(&mut self, span: u64, base: u64, from: u64, to: u64, with: &Fill) -> (more: u32)
        requires
            wf(*old(self), span as nat),
            tiered(span as nat),
            from < to <= reach(span as nat),
            base + reach(span as nat) <= u64::MAX,
            with.covers(base + from, base + to),
        ensures
            wf(*final(self), span as nat),
            forall|k: nat|
                k < reach(span as nat) ==> #[trigger] find(*final(self), span as nat, k) == if from <= k < to {
                    with.given(base + k, find(*old(self), span as nat, k))
                } else {
                    find(*old(self), span as nat, k)
                },
        decreases span,
    {
        let ghost was = *self;
        let mut more: u32 = 0;
        match self {
            Level::Leaf(blocks) => {
                while blocks.len() < to as usize
                    invariant
                        blocks@.len() <= LEAF,
                        to <= LEAF,
                        forall|k: nat| #[trigger] find(Level::Leaf(*blocks), 1, k) == find(was, 1, k),
                    decreases to - blocks@.len(),
                {
                    let ghost before = *blocks;
                    blocks.push(HOLE);
                    assert forall|k: nat| #[trigger] find(Level::Leaf(*blocks), 1, k) == find(was, 1, k) by {
                        assert(find(Level::Leaf(before), 1, k) == find(was, 1, k));
                    }
                }
                let ghost padded = *blocks;
                let mut k = from as usize;
                while k < to as usize
                    invariant
                        from <= k <= to <= blocks@.len() <= LEAF,
                        base + LEAF <= u64::MAX,
                        with.covers(base + from, base + to),
                        blocks@.len() == padded@.len(),
                        forall|i: int|
                            0 <= i < blocks@.len() ==> (#[trigger] blocks@[i]).extent() == if from <= i < k {
                                with.given(base + i, padded@[i].extent())
                            } else {
                                padded@[i].extent()
                            },
                    decreases to - k,
                {
                    let before = blocks[k];
                    assert(with.covers(base + k, base + k + 1));
                    let block = with.block(base + k as u64, before);
                    more = more.wrapping_add(block.held()).wrapping_sub(before.held());
                    blocks.set(k, block);
                    k += 1;
                }
                assert forall|k: nat| k < LEAF implies #[trigger] find(Level::Leaf(*blocks), 1, k) == if from <= k < to {
                    with.given(base + k, find(was, 1, k))
                } else {
                    find(was, 1, k)
                } by {
                    assert(find(Level::Leaf(padded), 1, k) == find(was, 1, k));
                }
            },
            Level::Branch(kids) => {
                let mut i = split(from, span).0 as usize;
                proof {
                    slot_holds(span as nat, FAN as nat, i as nat, from as nat);
                    slot_holds(span as nat, FAN as nat, FAN as nat, from as nat);
                }
                while (i as u64) * span < to
                    invariant
                        span > 1,
                        tiered(span as nat),
                        i <= FAN,
                        i as nat * span as nat <= reach(span as nat),
                        from < to <= reach(span as nat),
                        base + reach(span as nat) <= u64::MAX,
                        with.covers(base + from, base + to),
                        wf(Level::Branch(*kids), span as nat),
                        from < i as nat * span as nat + span,
                        forall|k: nat|
                            k < reach(span as nat) ==> #[trigger] find(Level::Branch(*kids), span as nat, k) == if from <= k < to && k
                                < i as nat * span as nat {
                                with.given(base + k, find(was, span as nat, k))
                            } else {
                                find(was, span as nat, k)
                            },
                    decreases FAN - i,
                {
                    let start = i as u64 * span;
                    let ghost before = *kids;
                    proof {
                        slot_holds(span as nat, FAN as nat, FAN as nat, start as nat);
                        slot_holds(span as nat, FAN as nat, i as nat, 0);
                        assert(i < FAN);
                        slot_holds(span as nat, FAN as nat, (i + 1) as nat, 0);
                    }
                    let low = if from > start {
                        from - start
                    } else {
                        0
                    };
                    let high = if to - start < span {
                        to - start
                    } else {
                        span
                    };
                    while kids.len() <= i
                        invariant
                            i < FAN,
                            span > 1,
                            wf(Level::Branch(*kids), span as nat),
                            kids@.len() >= before@.len(),
                            forall|j: int| 0 <= j < before@.len() ==> kids@[j] == before@[j],
                            forall|j: int| before@.len() <= j < kids@.len() ==> kids@[j] is None,
                        decreases i + 1 - kids@.len(),
                    {
                        kids.push(None);
                    }
                    let mut slot = None;
                    core::mem::swap(&mut slot, &mut kids[i]);
                    let mut kid = match slot {
                        Some(kid) => kid,
                        None => Arc::new(Level::new(step(span), if high < LEAF as u64 { high as usize } else { LEAF })),
                    };
                    let ghost below = kid;
                    more = more.wrapping_add(edit(&mut kid).fill(step(span), base + start, low, high, with));
                    let ghost after = kid;
                    kids.set(i, Some(kid));
                    proof {
                        assert forall|k: nat| k < reach(span as nat) implies #[trigger] find(Level::Branch(*kids), span as nat, k)
                            == if from <= k < to && k < (i + 1) as nat * span as nat {
                            with.given(base + k, find(was, span as nat, k))
                        } else {
                            find(was, span as nat, k)
                        } by {
                            slot_holds(span as nat, FAN as nat, i as nat, k);
                            slot_holds(span as nat, FAN as nat, FAN as nat, k);
                            let old_at = find(Level::Branch(before), span as nat, k);
                            if k / (span as nat) == i {
                                let r = k % (span as nat);
                                assert(old_at == find(*below, under(span as nat), r));
                                assert(find(Level::Branch(*kids), span as nat, k) == find(*after, under(span as nat), r));
                            } else {
                                assert(find(Level::Branch(*kids), span as nat, k) == old_at);
                            }
                        }
                    }
                    i += 1;
                }
            },
        }
        more
    }

    /// holes from `from` to `to`. how many fewer are held
    fn clear(&mut self, span: u64, from: u64, to: u64) -> (less: u32)
        requires
            wf(*old(self), span as nat),
            tiered(span as nat),
            from <= to <= reach(span as nat),
            reach(span as nat) <= u64::MAX,
        ensures
            wf(*final(self), span as nat),
            forall|k: nat|
                k < reach(span as nat) ==> #[trigger] find(*final(self), span as nat, k) == if from <= k < to {
                    nowhere()
                } else {
                    find(*old(self), span as nat, k)
                },
        decreases span,
    {
        let ghost was = *self;
        let mut less: u32 = 0;
        match self {
            Level::Leaf(blocks) => {
                let mut k = from as usize;
                while k < to as usize && k < blocks.len()
                    invariant
                        from <= k,
                        blocks@.len() <= LEAF,
                        forall|k0: nat| #[trigger]
                            find(Level::Leaf(*blocks), 1, k0) == if from <= k0 < k && k0 < to {
                                nowhere()
                            } else {
                                find(was, 1, k0)
                            },
                    decreases blocks@.len() - k,
                {
                    let ghost before = *blocks;
                    less = less.wrapping_add(blocks[k].held());
                    blocks.set(k, HOLE);
                    k += 1;
                    assert forall|k0: nat| #[trigger] find(Level::Leaf(*blocks), 1, k0) == if from <= k0 < k && k0 < to {
                        nowhere()
                    } else {
                        find(was, 1, k0)
                    } by {
                        assert(find(Level::Leaf(before), 1, k0) == if from <= k0 < k - 1 && k0 < to {
                            nowhere()
                        } else {
                            find(was, 1, k0)
                        });
                    }
                }
                let ghost cleared = *blocks;
                while blocks.len() > 0 && blocks[blocks.len() - 1].is_hole()
                    invariant
                        blocks@.len() <= LEAF,
                        forall|k0: nat| #[trigger]
                            find(Level::Leaf(*blocks), 1, k0) == find(Level::Leaf(cleared), 1, k0),
                    decreases blocks@.len(),
                {
                    let ghost before = *blocks;
                    blocks.pop();
                    assert forall|k0: nat| #[trigger]
                        find(Level::Leaf(*blocks), 1, k0) == find(Level::Leaf(cleared), 1, k0) by {
                        assert(find(Level::Leaf(before), 1, k0) == find(Level::Leaf(cleared), 1, k0));
                    }
                }
                assert forall|k0: nat| k0 < LEAF implies #[trigger] find(Level::Leaf(*blocks), 1, k0) == if from <= k0
                    < to {
                    nowhere()
                } else {
                    find(was, 1, k0)
                } by {
                    assert(find(Level::Leaf(*blocks), 1, k0) == find(Level::Leaf(cleared), 1, k0));
                }
            },
            Level::Branch(kids) => {
                let mut i = split(from, span).0 as usize;
                proof {
                    slot_holds(span as nat, FAN as nat, i as nat, from as nat);
                }
                while i < kids.len() && (i as u64) * span < to
                    invariant
                        span > 1,
                        tiered(span as nat),
                        i < kids@.len() ==> i as nat * span as nat <= reach(span as nat),
                        from <= to <= reach(span as nat),
                        reach(span as nat) <= u64::MAX,
                        wf(Level::Branch(*kids), span as nat),
                        from < i as nat * span as nat + span,
                        forall|k: nat|
                            k < reach(span as nat) ==> #[trigger] find(Level::Branch(*kids), span as nat, k) == if from <= k < to && k
                                < i as nat * span as nat {
                                nowhere()
                            } else {
                                find(was, span as nat, k)
                            },
                    decreases kids@.len() - i,
                {
                    let start = i as u64 * span;
                    let ghost before = *kids;
                    let low = if from > start {
                        from - start
                    } else {
                        0
                    };
                    let high = if to - start < span {
                        to - start
                    } else {
                        span
                    };
                    proof {
                        slot_holds(span as nat, FAN as nat, i as nat, 0);
                        slot_holds(span as nat, FAN as nat, (i + 1) as nat, 0);
                    }
                    let mut slot = None;
                    core::mem::swap(&mut slot, &mut kids[i]);
                    let ghost mut below = None::<Arc<Level>>;
                    if let Some(mut kid) = slot {
                        if low == 0 && high == span {
                            less = less.wrapping_add(held_in(&kid));
                        } else {
                            less = less.wrapping_add(edit(&mut kid).clear(step(span), low, high));
                            proof {
                                below = Some(kid);
                            }
                            if !kid.is_empty(Ghost(under(span as nat))) {
                                kids.set(i, Some(kid));
                            }
                        }
                    }
                    proof {
                        assert forall|k: nat| k < reach(span as nat) implies #[trigger] find(Level::Branch(*kids), span as nat, k)
                            == if from <= k < to && k < (i + 1) as nat * span as nat {
                            nowhere()
                        } else {
                            find(was, span as nat, k)
                        } by {
                            slot_holds(span as nat, FAN as nat, i as nat, k);
                            slot_holds(span as nat, FAN as nat, FAN as nat, k);
                            let old_at = find(Level::Branch(before), span as nat, k);
                            if k / (span as nat) != i {
                                assert(find(Level::Branch(*kids), span as nat, k) == old_at);
                            } else {
                                let r = k % (span as nat);
                                assert(find(Level::Branch(*kids), span as nat, k) == match below {
                                    Some(below) => find(*below, under(span as nat), r),
                                    None => nowhere(),
                                });
                            }
                        }
                    }
                    i += 1;
                }
                let ghost cleared = *kids;
                proof {
                    assert forall|k: nat| k < reach(span as nat) implies #[trigger] find(Level::Branch(cleared), span as nat, k)
                        == if from <= k < to {
                        nowhere()
                    } else {
                        find(was, span as nat, k)
                    } by {
                        slot_holds(span as nat, FAN as nat, i as nat, k);
                    }
                }
                while kids.len() > 0 && kids[kids.len() - 1].is_none()
                    invariant
                        span > 1,
                        wf(Level::Branch(*kids), span as nat),
                        forall|k: nat| #[trigger]
                            find(Level::Branch(*kids), span as nat, k) == find(Level::Branch(cleared), span as nat, k),
                    decreases kids@.len(),
                {
                    let ghost before = *kids;
                    kids.pop();
                    assert forall|k: nat| #[trigger]
                        find(Level::Branch(*kids), span as nat, k) == find(Level::Branch(cleared), span as nat, k) by {
                        assert(find(Level::Branch(before), span as nat, k) == find(Level::Branch(cleared), span as nat, k));
                    }
                }
            },
        }
        less
    }
}

/// what is known of blocks `from` to `to`
#[derive(Clone, Copy)]
struct Leaf<'a> {
    blocks: Option<&'a Vec<Block>>,
    from: u64,
    to: u64,
}

impl Leaf<'_> {
    spec fn find(self, k: nat) -> Extent {
        match self.blocks {
            Some(blocks) if self.from <= k < self.from + blocks@.len() => blocks@[k - self.from].extent(),
            _ => nowhere(),
        }
    }
}

/// reads blocks one after another without going down for each
pub struct Cursor<'a> {
    of: &'a Blocks,
    leaf: Leaf<'a>,
}

impl<'a> Cursor<'a> {
    pub closed spec fn all(self) -> Seq<Extent> {
        self.of@
    }

    pub closed spec fn wf(self) -> bool {
        forall|k: nat|
            self.leaf.from <= k < self.leaf.to ==> #[trigger] self.leaf.find(k) == stored(self.of@, k as int)
    }

    pub fn new(of: &'a Blocks) -> (cursor: Cursor<'a>)
        ensures
            cursor.wf(),
            cursor.all() == of@,
    {
        Cursor { of, leaf: Leaf { blocks: None, from: 0, to: 0 } }
    }

    /// hole past end
    pub fn get(&mut self, k: usize) -> (block: Block)
        requires
            old(self).wf(),
            k < u64::MAX,
        ensures
            final(self).wf(),
            final(self).all() == old(self).all(),
            block.extent() == stored(old(self).all(), k as int),
    {
        let at = k as u64;
        if at < self.leaf.from || at >= self.leaf.to {
            self.leaf = self.of.leaf(at);
        }
        assert(self.leaf.find(k as nat) == stored(self.of@, k as int));
        let i = (at - self.leaf.from) as usize;
        match self.leaf.blocks {
            Some(blocks) if i < blocks.len() => blocks[i],
            _ => HOLE,
        }
    }
}

/// a tree, or one of its levels, or nothing
#[derive(Clone, Copy)]
struct Part<'a> {
    level: Option<&'a Arc<Level>>,
    span: u64,
}

impl<'a> Part<'a> {
    spec fn find(self, k: nat) -> Extent {
        match self.level {
            Some(level) => find(**level, self.span as nat, k),
            None => nowhere(),
        }
    }

    spec fn wf(self) -> bool {
        &&& tiered(self.span as nat)
        &&& self.level matches Some(level) ==> wf(**level, self.span as nat)
    }

    /// slot `i` of a level of that span above this one, or this one's
    fn slot(self, span: u64, i: usize) -> (kid: Part<'a>)
        requires
            self.wf(),
            tiered(span as nat),
            self.span <= span,
            1 < span,
            i < FAN,
        ensures
            kid.wf(),
            kid.span <= under(span as nat),
            forall|k: nat| k < span ==> #[trigger] kid.find(k) == self.find(i as nat * span as nat + k),
    {
        let none = Part { level: None, span: 1 };
        let kid = if self.span < span {
            if i == 0 {
                self
            } else {
                none
            }
        } else {
            match self.level {
                Some(level) => match level.as_ref() {
                    Level::Branch(kids) if i < kids.len() => Part { level: kids[i].as_ref(), span: step(span) },
                    _ => none,
                },
                None => none,
            }
        };
        proof {
            if self.span < span {
                tier_above(self.span as nat, span as nat);
            }
            assert forall|k: nat| k < span implies #[trigger] kid.find(k) == self.find(i as nat * span as nat + k) by {
                let at = i as nat * span as nat + k;
                slot_holds(span as nat, FAN as nat, i as nat, at);
                if self.span < span && i > 0 {
                    if let Some(level) = self.level {
                        slot_holds(span as nat, FAN as nat, 1, at);
                        beyond(**level, self.span as nat, at);
                    }
                }
            }
        }
        kid
    }

    /// one level, or none in both
    fn is(self, other: Part) -> (yes: bool)
        ensures
            yes ==> forall|k: nat| #[trigger] self.find(k) == other.find(k),
    {
        match (self.level, other.level) {
            (Some(a), Some(b)) => self.span == other.span && shared(a, b),
            (None, None) => true,
            _ => false,
        }
    }

    fn at(self, k: usize) -> (block: Block)
        requires
            self.wf(),
        ensures
            block.extent() == self.find(k as nat),
    {
        match self.level {
            Some(level) => level.get(self.span, k as u64),
            None => HOLE,
        }
    }
}

/// `a` and `b` agree on a block, or both have it as before
spec fn agreed(a: Part, was_a: Part, b: Part, was_b: Part, limit: int, k: nat) -> bool {
    a.find(k) == b.find(k) || (k < limit && a.find(k) == was_a.find(k) && b.find(k) == was_b.find(k))
}

/// what is shared is not walked. `limit`: up to there, as before will do
fn agree(a: Part, was_a: Part, b: Part, was_b: Part, span: u64, limit: u64) -> (yes: bool)
    requires
        tiered(span as nat),
        a.wf() && was_a.wf() && b.wf() && was_b.wf(),
        a.span <= span && was_a.span <= span && b.span <= span && was_b.span <= span,
        span <= u32::MAX,
    ensures
        yes ==> forall|k: nat| k < reach(span as nat) ==> #[trigger] agreed(a, was_a, b, was_b, limit as int, k),
    decreases span,
{
    if a.is(b) || (reach_of(span) <= limit && a.is(was_a) && b.is(was_b)) {
        return true;
    }
    let mut i: usize = 0;
    if span == 1 {
        while i < LEAF
            invariant
                i <= LEAF,
                a.wf() && b.wf(),
                forall|k: nat| k < i ==> #[trigger] agreed(a, was_a, b, was_b, limit as int, k),
            decreases LEAF - i,
        {
            if !a.at(i).same(&b.at(i)) {
                return false;
            }
            i += 1;
        }
        return true;
    }
    while i < FAN
        invariant
            i <= FAN,
            span > 1,
            tiered(span as nat),
            a.wf() && was_a.wf() && b.wf() && was_b.wf(),
            a.span <= span && was_a.span <= span && b.span <= span && was_b.span <= span,
            span <= u32::MAX,
            forall|k: nat| k < i as nat * span as nat ==> #[trigger] agreed(a, was_a, b, was_b, limit as int, k),
        decreases FAN - i,
    {
        proof {
            slot_holds(span as nat, FAN as nat, i as nat, 0);
        }
        let start = i as u64 * span;
        let left = if limit > start {
            limit - start
        } else {
            0
        };
        let (x, was_x) = (a.slot(span, i), was_a.slot(span, i));
        let (y, was_y) = (b.slot(span, i), was_b.slot(span, i));
        if !agree(x, was_x, y, was_y, step(span), left) {
            return false;
        }
        proof {
            assert forall|k: nat| k < (i + 1) as nat * span as nat implies #[trigger] agreed(
                a,
                was_a,
                b,
                was_b,
                limit as int,
                k,
            ) by {
                slot_holds(span as nat, FAN as nat, i as nat, k);
                if k >= start {
                    let r = (k - start) as nat;
                    assert(agreed(x, was_x, y, was_y, left as int, r));
                    assert(k == i as nat * span as nat + r);
                }
            }
        }
        i += 1;
    }
    true
}

pub struct Blocks {
    root: Option<Arc<Level>>,
    /// one root slot's reach
    span: u32,
    len: u32,
    /// not holes. nothing proved rests on it
    held: u32,
}

/// hole past end
pub open spec fn stored(blocks: Seq<Extent>, i: int) -> Extent {
    if 0 <= i < blocks.len() {
        blocks[i]
    } else {
        nowhere()
    }
}

impl View for Blocks {
    type V = Seq<Extent>;

    closed spec fn view(&self) -> Seq<Extent> {
        Seq::new(self.len as nat, |k: int| self.find(k as nat))
    }
}

impl Blocks {
    spec fn find(self, k: nat) -> Extent {
        match self.root {
            Some(root) => find(*root, self.span as nat, k),
            None => nowhere(),
        }
    }

    #[verifier::type_invariant]
    spec fn inv(self) -> bool {
        &&& tiered(self.span as nat)
        &&& self.root matches Some(root) ==> wf(*root, self.span as nat)
        &&& forall|k: nat| k >= self.len ==> #[trigger] self.find(k) == nowhere()
    }

    pub fn new() -> (blocks: Blocks)
        ensures
            blocks@ == Seq::<Extent>::empty(),
    {
        let blocks = Blocks { root: None, span: 1, len: 0, held: 0 };
        assert(blocks@ =~= Seq::empty());
        blocks
    }

    pub fn len(&self) -> (len: usize)
        ensures
            len == self@.len(),
    {
        self.len as usize
    }

    /// hole past end
    pub fn get(&self, k: usize) -> (block: Block)
        ensures
            block.extent() == stored(self@, k as int),
    {
        proof {
            use_type_invariant(self);
            assert(self.find(k as nat) == stored(self@, k as int));
        }
        self.part().at(k)
    }

    fn leaf(&self, k: u64) -> (found: Leaf<'_>)
        requires
            k < u64::MAX,
        ensures
            found.from <= k < found.to,
            forall|j: nat| found.from <= j < found.to ==> #[trigger] found.find(j) == stored(self@, j as int),
    {
        proof {
            use_type_invariant(self);
        }
        let span = self.span as u64;
        let ghost whole = self.root;
        match &self.root {
            Some(root) if k < reach_of(span) => {
                let found = root.leaf(span, k);
                assert forall|j: nat| found.from <= j < found.to implies #[trigger] found.find(j) == stored(
                    self@,
                    j as int,
                ) by {
                    assert(self.find(j) == stored(self@, j as int));
                }
                found
            },
            _ => {
                assert(self.find(k as nat) == nowhere()) by {
                    if whole is Some {
                        beyond(*whole->0, span as nat, k as nat);
                    }
                }
                assert(self.find(k as nat) == stored(self@, k as int));
                Leaf { blocks: None, from: k, to: k + 1 }
            },
        }
    }

    fn part(&self) -> (part: Part<'_>)
        ensures
            part.wf(),
            forall|k: nat| #[trigger] part.find(k) == self.find(k),
            part.span <= u32::MAX,
    {
        proof {
            use_type_invariant(self);
        }
        Part { level: self.root.as_ref(), span: self.span as u64 }
    }

    /// blocks `first` to `stop`. holes before them if they start past end
    pub fn fill(&mut self, first: usize, stop: usize, with: &Fill)
        requires
            first < stop <= u32::MAX,
            with.covers(first as int, stop as int),
        ensures
            final(self)@.len() == if old(self)@.len() > stop {
                old(self)@.len()
            } else {
                stop as nat
            },
            forall|k: int|
                0 <= k < final(self)@.len() ==> #[trigger] final(self)@[k] == if first <= k < stop {
                    with.given(k, stored(old(self)@, k))
                } else {
                    stored(old(self)@, k)
                },
    {
        let mut was = Blocks::new();
        core::mem::swap(self, &mut was);
        proof {
            use_type_invariant(&was);
        }
        let ghost before = was;
        let (mut root, mut span) = (was.root, was.span as u64);
        let (mut len, mut held) = (was.len, was.held);
        // taller, until it reaches the last one
        while reach_of(span) < stop as u64
            invariant
                stop <= u32::MAX,
                span <= u32::MAX,
                tiered(span as nat),
                root matches Some(root) ==> wf(*root, span as nat),
                forall|k: nat| #[trigger]
                    before.find(k) == match root {
                        Some(root) => find(*root, span as nat, k),
                        None => nowhere(),
                    },
            decreases stop - span,
        {
            let ghost below = root;
            proof {
                tier_up(span as nat);
            }
            root = match root {
                Some(kid) => {
                    let mut kids = Vec::with_capacity(1);
                    kids.push(Some(kid));
                    Some(Arc::new(Level::Branch(kids)))
                },
                None => None,
            };
            proof {
                if below is Some {
                    let wide = reach(span as nat);
                    assert forall|k: nat| #[trigger] find(*root->0, wide, k) == find(*below->0, span as nat, k) by {
                        slot_holds(wide, FAN as nat, 0, k);
                        if k >= wide {
                            beyond(*below->0, span as nat, k);
                        }
                    }
                }
            }
            span = reach_of(span);
        }
        let mut top = match root {
            Some(root) => root,
            None => Arc::new(Level::new(span, if stop < LEAF { stop } else { LEAF })),
        };
        let ghost raised = top;
        let more = edit(&mut top).fill(span, 0, first as u64, stop as u64, with);
        held = held.wrapping_add(more);
        if (len as usize) < stop {
            len = stop as u32;
        }
        proof {
            assert forall|k: nat| k >= len implies #[trigger] find(*top, span as nat, k) == nowhere() by {
                assert(before.find(k) == nowhere());
                if k >= reach(span as nat) {
                    beyond(*top, span as nat, k);
                }
            }
        }
        *self = Blocks { root: Some(top), span: span as u32, len, held };
        proof {
            assert forall|k: int| 0 <= k < self@.len() implies #[trigger] self@[k] == if first <= k < stop {
                with.given(k, stored(before@, k))
            } else {
                stored(before@, k)
            } by {
                assert(before.find(k as nat) == stored(before@, k));
                assert(self@[k] == find(*top, span as nat, k as nat));
                assert(before.find(k as nat) == find(*raised, span as nat, k as nat));
                if k >= reach(span as nat) {
                    beyond(*top, span as nat, k as nat);
                    beyond(*raised, span as nat, k as nat);
                } else {
                    assert(0 + k == k);
                }
            }
        }
    }

    /// holes, from `from` to `to`
    pub fn clear(&mut self, from: usize, to: usize)
        requires
            from <= to <= old(self)@.len(),
        ensures
            final(self)@.len() == old(self)@.len(),
            forall|k: int|
                0 <= k < final(self)@.len() ==> #[trigger] final(self)@[k] == if from <= k < to {
                    nowhere()
                } else {
                    old(self)@[k]
                },
    {
        let mut was = Blocks::new();
        core::mem::swap(self, &mut was);
        proof {
            use_type_invariant(&was);
        }
        let ghost before = was;
        let (mut root, mut span) = (was.root, was.span as u64);
        let (len, mut held) = (was.len, was.held);
        let end = reach_of(span);
        let high = if to as u64 > end {
            end
        } else {
            to as u64
        };
        let ghost cleared = |k: nat|
            if from <= k < to {
                nowhere()
            } else {
                before.find(k)
            };
        if let Some(mut top) = root {
            let ghost whole = top;
            if (from as u64) < high {
                let less = edit(&mut top).clear(span, from as u64, high);
                held = held.wrapping_sub(less);
            }
            proof {
                assert forall|k: nat| #[trigger] cleared(k) == find(*top, span as nat, k) by {
                    assert(before.find(k) == find(*whole, span as nat, k));
                    if k >= reach(span as nat) {
                        beyond(*top, span as nat, k);
                        beyond(*whole, span as nat, k);
                    }
                }
            }
            root = if top.is_empty(Ghost(span as nat)) {
                assert forall|k: nat| #[trigger] cleared(k) == nowhere() by {
                    assert(find(*top, span as nat, k) == nowhere());
                }
                span = 1;
                None
            } else {
                Some(top)
            };
        }
        // no taller than it has to be
        loop
            invariant
                span <= u32::MAX,
                tiered(span as nat),
                root matches Some(root) ==> wf(*root, span as nat),
                forall|k: nat| #[trigger]
                    cleared(k) == match root {
                        Some(root) => find(*root, span as nat, k),
                        None => nowhere(),
                    },
            decreases span,
        {
            let kid = match &root {
                Some(top) => match top.as_ref() {
                    Level::Branch(kids) if kids.len() == 1 => kids[0].clone(),
                    _ => None,
                },
                None => None,
            };
            let Some(kid) = kid else {
                break;
            };
            proof {
                assert forall|k: nat| #[trigger] find(*root->0, span as nat, k) == find(*kid, under(span as nat), k) by {
                    slot_holds(span as nat, FAN as nat, 0, k);
                    if k >= span {
                        beyond(*kid, under(span as nat), k);
                    }
                }
            }
            root = Some(kid);
            span = step(span);
        }
        proof {
            assert forall|k: nat| k >= len implies #[trigger] cleared(k) == nowhere() by {
                assert(before.find(k) == nowhere());
            }
        }
        proof {
            let now = Blocks { root, span: span as u32, len, held };
            assert forall|k: nat| #[trigger] now.find(k) == cleared(k) by {}
        }
        *self = Blocks { root, span: span as u32, len, held };
        proof {
            assert forall|k: int| 0 <= k < self@.len() implies #[trigger] self@[k] == if from <= k < to {
                nowhere()
            } else {
                before@[k]
            } by {
                assert(cleared(k as nat) == self.find(k as nat));
                assert(before.find(k as nat) == before@[k]);
            }
        }
    }

    /// cut there, or with holes up to there
    pub fn resize(&mut self, len: usize)
        requires
            len <= u32::MAX,
        ensures
            final(self)@ == Seq::new(len as nat, |k: int| stored(old(self)@, k)),
    {
        let ghost before = *self;
        proof {
            use_type_invariant(&*self);
        }
        if len < self.len as usize {
            self.clear(len, self.len as usize);
        }
        let mut was = Blocks::new();
        core::mem::swap(self, &mut was);
        proof {
            use_type_invariant(&was);
            assert forall|k: nat| k >= len implies #[trigger] was.find(k) == nowhere() by {
                if k < was.len {
                    assert(was@[k as int] == nowhere());
                }
            }
        }
        proof {
            let now = Blocks { len: len as u32, ..was };
            assert forall|k: nat| #[trigger] now.find(k) == was.find(k) by {}
        }
        *self = Blocks { len: len as u32, ..was };
        assert(self@ =~= Seq::new(len as nat, |k: int| stored(before@, k))) by {
            assert forall|k: int| 0 <= k < len implies #[trigger] self@[k] == stored(before@, k) by {
                if k < before@.len() {
                    assert(was@[k] == before@[k]);
                } else {
                    assert(was.find(k as nat) == nowhere());
                }
            }
        }
    }

    /// shared levels not read
    pub fn same(&self, other: &Blocks) -> (eq: bool)
        ensures
            eq ==> forall|i: int| 0 <= i ==> #[trigger] stored(self@, i) == stored(other@, i),
    {
        let none = Blocks::new();
        let eq = self.same_since(&none, other, &none, 0);
        proof {
            if eq {
                assert forall|i: int| 0 <= i implies #[trigger] stored(self@, i) == stored(other@, i) by {}
            }
        }
        eq
    }

    /// or both as before, in the first `limit`. shared levels not read
    pub fn same_since(&self, was: &Blocks, other: &Blocks, their_was: &Blocks, limit: usize) -> (eq: bool)
        ensures
            eq ==> forall|i: int|
                0 <= i ==> #[trigger] stored(self@, i) == stored(other@, i) || {
                    &&& i < limit
                    &&& stored(self@, i) == stored(was@, i)
                    &&& stored(other@, i) == stored(their_was@, i)
                },
    {
        let (a, was_a, b, was_b) = (self.part(), was.part(), other.part(), their_was.part());
        let mut span = a.span;
        if was_a.span > span {
            span = was_a.span;
        }
        if b.span > span {
            span = b.span;
        }
        if was_b.span > span {
            span = was_b.span;
        }
        let eq = agree(a, was_a, b, was_b, span, limit as u64);
        proof {
            tier_up(span as nat);
            if a.span < span {
                tier_above(a.span as nat, span as nat);
            }
            if b.span < span {
                tier_above(b.span as nat, span as nat);
            }
            use_type_invariant(self);
            use_type_invariant(was);
            use_type_invariant(other);
            use_type_invariant(their_was);
            if eq {
                assert forall|i: int| 0 <= i implies #[trigger] stored(self@, i) == stored(other@, i) || {
                    &&& i < limit
                    &&& stored(self@, i) == stored(was@, i)
                    &&& stored(other@, i) == stored(their_was@, i)
                } by {
                    let k = i as nat;
                    assert(self.find(k) == stored(self@, i));
                    assert(other.find(k) == stored(other@, i));
                    assert(was.find(k) == stored(was@, i));
                    assert(their_was.find(k) == stored(their_was@, i));
                    if k < reach(span as nat) {
                        assert(agreed(a, was_a, b, was_b, limit as int, k));
                    } else {
                        if let Some(root) = a.level {
                            beyond(**root, a.span as nat, k);
                        }
                        if let Some(root) = b.level {
                            beyond(**root, b.span as nat, k);
                        }
                    }
                }
            }
        }
        eq
    }
}

#[verifier::external_body]
fn held_in(l: &Level) -> u32 {
    match l {
        Level::Leaf(blocks) => blocks.iter().map(Block::held).sum(),
        Level::Branch(kids) => kids.iter().flatten().map(|kid| held_in(kid)).sum(),
    }
}

} // verus!
impl Blocks {
    /// of the file, on the device
    pub fn held(&self) -> u32 {
        self.held
    }

    /// blocks that are no holes, in order, until `f` breaks
    pub fn each(&self, range: Range<usize>, mut f: impl FnMut(usize, &Block) -> ControlFlow<()>) {
        let range = range.start as u64..range.end as u64;
        if let Some(root) = &self.root {
            let _ = each(root, self.span as u64, 0, &range, &mut f);
        }
    }

    /// blocks unlike `old`'s, where one of the two has a hole too. shared
    /// levels skipped
    pub fn changed(
        &self,
        old: &Blocks,
        range: Range<usize>,
        mut f: impl FnMut(usize, &Block) -> ControlFlow<()>,
    ) {
        let (new, old) = (self.part(), old.part());
        let range = range.start as u64..range.end as u64;
        let _ = changed(new, old, new.span.max(old.span), 0, &range, &mut f);
    }
}

/// slots of a level that a range of blocks is in
fn slots(span: u64, base: u64, range: &Range<u64>) -> Range<usize> {
    let from = range.start.saturating_sub(base) / span;
    let to = range.end.saturating_sub(base).div_ceil(span);
    let to = to.min(reach_of(span) / span);
    from.min(to) as usize..to as usize
}

fn each(
    l: &Level,
    span: u64,
    base: u64,
    range: &Range<u64>,
    f: &mut impl FnMut(usize, &Block) -> ControlFlow<()>,
) -> ControlFlow<()> {
    let slots = slots(span, base, range);
    match l {
        Level::Leaf(blocks) => {
            let there = &blocks[..slots.end.min(blocks.len())];
            for (i, block) in there.iter().enumerate().skip(slots.start) {
                if !block.is_hole() {
                    f(base as usize + i, block)?;
                }
            }
        }
        Level::Branch(kids) => {
            for i in slots.start..slots.end.min(kids.len()) {
                if let Some(kid) = &kids[i] {
                    each(kid, step(span), base + i as u64 * span, range, f)?;
                }
            }
        }
    }
    ControlFlow::Continue(())
}

fn changed(
    new: Part,
    old: Part,
    span: u64,
    base: u64,
    range: &Range<u64>,
    f: &mut impl FnMut(usize, &Block) -> ControlFlow<()>,
) -> ControlFlow<()> {
    if new.is(old) {
        return ControlFlow::Continue(());
    }
    let slots = slots(span, base, range);
    if span == 1 {
        let (new, old) = (new.leaf(), old.leaf());
        for i in slots.start..slots.end.min(new.len().max(old.len())) {
            let block = new.get(i).unwrap_or(&HOLE);
            if !block.same(old.get(i).unwrap_or(&HOLE)) {
                f(base as usize + i, block)?;
            }
        }
        return ControlFlow::Continue(());
    }
    for i in slots {
        let base = base + i as u64 * span;
        let (new, old) = (new.slot(span, i), old.slot(span, i));
        changed(new, old, step(span), base, range, f)?;
    }
    ControlFlow::Continue(())
}

impl<'a> Part<'a> {
    fn leaf(self) -> &'a [Block] {
        match self.level.map(|level| &**level) {
            Some(Level::Leaf(blocks)) => blocks,
            _ => &[],
        }
    }
}

impl Clone for Blocks {
    fn clone(&self) -> Blocks {
        Blocks {
            root: self.root.clone(),
            ..*self
        }
    }
}

impl Clone for Level {
    fn clone(&self) -> Level {
        match self {
            Level::Leaf(blocks) => Level::Leaf(blocks.clone()),
            Level::Branch(kids) => Level::Branch(copied(kids)),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::collections::BTreeMap;

    type Plain = BTreeMap<usize, Block>;

    fn each(blocks: &Blocks, range: Range<usize>) -> Vec<(usize, Block)> {
        let mut all = Vec::new();
        blocks.each(range, |k, block| {
            all.push((k, *block));
            ControlFlow::Continue(())
        });
        all
    }

    fn unlike(new: &Plain, old: &Plain, range: &Range<usize>) -> Vec<(usize, Block)> {
        let keys = new.range(range.clone()).chain(old.range(range.clone()));
        let keys: std::collections::BTreeSet<usize> = keys.map(|(k, _)| *k).collect();
        let at = |of: &Plain, k| *of.get(&k).unwrap_or(&HOLE);
        (keys.into_iter())
            .filter(|k| !at(new, *k).same(&at(old, *k)))
            .map(|k| (k, at(new, k)))
            .collect()
    }

    /// long and mostly holes, beside an ordered map. walks are not proved
    #[test]
    fn walks_find_what_is_there() {
        let mut seed = 7u64;
        let mut below = |n: usize| {
            seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1);
            (seed >> 33) as usize % n
        };
        for long in [40, 5_000, 1 << 28] {
            let (mut blocks, mut plain) = (Blocks::new(), Plain::new());
            let (mut old, mut old_plain) = (blocks.clone(), plain.clone());
            for step in 0..2_000 {
                let from = below(long);
                let to = (from + 1 + below(700)).min(long);
                match below(6) {
                    0..=2 => {
                        let at = Extent {
                            addr: (step + 1) << 32,
                            len: (to - from) as u64 * BLOCK,
                        };
                        let first = from as u64;
                        let sums = &[];
                        let skip = 0;
                        let run = Fill::Run {
                            first,
                            at,
                            sums,
                            skip,
                        };
                        blocks.fill(from, to, &run);
                        plain.extend((from..to).map(|k| (k, run.block(k as u64, HOLE))));
                    }
                    3 => {
                        blocks.fill(from, to, &Fill::Keep);
                        for k in from..to {
                            plain.entry(k).or_insert(KEPT);
                        }
                    }
                    4 if to <= blocks.len() => {
                        blocks.clear(from, to);
                        plain.retain(|k, _| *k < from || *k >= to);
                    }
                    4 => {}
                    _ if below(20) == 0 => {
                        blocks.resize(from);
                        plain.retain(|k, _| *k < from);
                    }
                    _ => (old, old_plain) = (blocks.clone(), plain.clone()),
                }
                assert_eq!(blocks.held() as usize, plain.len());
                let range = from.saturating_sub(below(900))..to + below(900);
                let there: Vec<_> = plain.range(range.clone()).map(|(k, b)| (*k, *b)).collect();
                assert_eq!(each(&blocks, range.clone()), there);
                let mut found = Vec::new();
                blocks.changed(&old, range.clone(), |k, block| {
                    found.push((k, *block));
                    ControlFlow::Continue(())
                });
                assert_eq!(found, unlike(&plain, &old_plain, &range));
                if step % 50 == 0 {
                    let same = unlike(&plain, &old_plain, &(0..long)).is_empty();
                    assert_eq!(blocks.same(&old), same);
                }
            }
        }
    }
}
