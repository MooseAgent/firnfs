use super::layout::Layout;
use crate::arc::{edit, shared};
use crate::disk::Extent;
use crate::model::BLOCK;
use std::sync::Arc;
use vstd::prelude::*;

verus! {

spec fn unset(bits: Seq<bool>) -> nat
    decreases bits.len(),
{
    if bits.len() == 0 {
        0
    } else {
        unset(bits.drop_last()) + if bits.last() { 0nat } else { 1nat }
    }
}

proof fn unset_of_none_set(bits: Seq<bool>)
    requires
        forall|i: int| 0 <= i < bits.len() ==> !bits[i],
    ensures
        unset(bits) == bits.len(),
    decreases bits.len(),
{
    if bits.len() > 0 {
        unset_of_none_set(bits.drop_last());
    }
}

proof fn unset_after_set(bits: Seq<bool>, at: int)
    requires
        0 <= at < bits.len(),
        !bits[at],
    ensures
        unset(bits.update(at, true)) + 1 == unset(bits),
    decreases bits.len(),
{
    let set = bits.update(at, true);
    if at == bits.len() - 1 {
        assert(set.drop_last() =~= bits.drop_last());
    } else {
        unset_after_set(bits.drop_last(), at);
        assert(set.drop_last() =~= bits.drop_last().update(at, true));
    }
}

/// words in one chunk: 32768 blocks, 128 MiB of data
const CHUNK: usize = 512;

/// blocks in one chunk
const SPAN: usize = 0x8000;

/// marked: never handed out. only a checkpoint unmarks. a bit for
/// each block, chunks behind Arc: copy shares, change copies one
pub struct Marks {
    chunks: Vec<Arc<Vec<u64>>>,
    free: u64,
    layout: Layout,
    /// next search starts here
    cursor: usize,
    /// what `chunks` say
    #[allow(dead_code)]
    bits: Ghost<Seq<bool>>,
}

spec fn on(word: u64, b: u64) -> bool {
    word & (1u64 << b) != 0
}

spec fn bit(chunks: Seq<Arc<Vec<u64>>>, k: int) -> bool {
    on(chunks[k / SPAN as int]@[k % SPAN as int / 64], (k % 64) as u64)
}

proof fn setting_sets_one(word: u64, b: u64, other: u64)
    requires
        b < 64,
        other < 64,
    ensures
        on(word | (1u64 << b), other) == (b == other || on(word, other)),
{
    assert((word | (1u64 << b)) & (1u64 << other) != 0 <==> (b == other || word & (1u64 << other) != 0))
        by (bit_vector)
        requires
            b < 64,
            other < 64,
    ;
}

proof fn covered_word(a: u64, b: u64, k: u64)
    requires
        a & !b == 0,
        k < 64,
    ensures
        on(a, k) ==> on(b, k),
{
    assert(a & (1u64 << k) != 0 ==> b & (1u64 << k) != 0) by (bit_vector)
        requires
            a & !b == 0,
            k < 64,
    ;
}

proof fn no_bit_in_zero(b: u64)
    requires
        b < 64,
    ensures
        !on(0, b),
{
    assert(0u64 & (1u64 << b) == 0) by (bit_vector);
}

impl Marks {
    pub closed spec fn layout(&self) -> Layout {
        self.layout
    }

    pub closed spec fn inv(&self) -> bool {
        &&& self.held()
        &&& self.bits@.len() == self.layout.blocks
        &&& self.free == unset(self.bits@)
        &&& self.layout.data_at + self.layout.blocks * BLOCK <= u64::MAX
        &&& self.cursor <= self.bits@.len()
    }

    pub closed spec fn marked(&self, a: int) -> bool {
        self.layout.in_data(a) && self.bits@[(a - self.layout.data_at) / BLOCK as int]
    }

    /// `bits` are what `chunks` say
    spec fn held(&self) -> bool {
        &&& self.bits@.len() <= self.chunks@.len() * SPAN
        &&& self.bits@.len() <= usize::MAX
        &&& forall|c: int| 0 <= c < self.chunks@.len() ==> (#[trigger] self.chunks@[c])@.len() == CHUNK
        &&& forall|k: int| 0 <= k < self.bits@.len() ==> #[trigger] self.bits@[k] == bit(self.chunks@, k)
    }

    fn get(&self, k: usize) -> (marked: bool)
        requires
            self.held(),
            k < self.bits@.len(),
        ensures
            marked == self.bits@[k as int],
    {
        assert(self.bits@[k as int] == bit(self.chunks@, k as int));
        self.chunks[k / SPAN][k % SPAN / 64] & (1u64 << (k % 64) as u64) != 0
    }

    fn set(&mut self, k: usize)
        requires
            old(self).held(),
            k < old(self).bits@.len(),
        ensures
            final(self).held(),
            final(self).bits@ == old(self).bits@.update(k as int, true),
            final(self).layout == old(self).layout,
            final(self).cursor == old(self).cursor,
            final(self).free == old(self).free,
    {
        let (c, w, b) = (k / SPAN, k % SPAN / 64, (k % 64) as u64);
        let chunk = edit(&mut self.chunks[c]);
        let word = chunk[w];
        chunk.set(w, word | (1u64 << b));
        proof {
            self.bits@ = self.bits@.update(k as int, true);
            assert forall|j: int| 0 <= j < self.bits@.len() implies #[trigger] self.bits@[j] == bit(self.chunks@, j) by {
                assert(old(self).bits@[j] == bit(old(self).chunks@, j));
                if j / SPAN as int == c && j % SPAN as int / 64 == w {
                    setting_sets_one(word, b, (j % 64) as u64);
                    assert(j % SPAN as int % 64 == j % 64);
                    assert(k % SPAN % 64 == k % 64);
                }
            }
        }
    }

    pub open spec fn allowed(&self) -> spec_fn(int) -> bool {
        |a: int| self.marked(a)
    }

    pub open spec fn extends(&self, old: &Marks) -> bool {
        &&& self.layout() == old.layout()
        &&& forall|a: int| old.marked(a) ==> #[trigger] self.marked(a)
    }

    pub proof fn marked_is_in_data(&self, a: int)
        requires
            self.marked(a),
        ensures
            self.layout().in_data(a),
    {
    }

    pub fn new(layout: Layout) -> (marks: Marks)
        requires
            layout.data_at + layout.blocks * BLOCK <= u64::MAX,
        ensures
            marks.inv(),
            marks.layout() == layout,
            forall|a: int| !marks.marked(a),
    {
        let count = layout.blocks as usize / SPAN + 1;
        let mut words: Vec<u64> = Vec::new();
        words.resize(CHUNK, 0);
        // one for all, until each is changed
        let none = Arc::new(words);
        let mut chunks: Vec<Arc<Vec<u64>>> = Vec::new();
        while chunks.len() < count
            invariant
                chunks@.len() <= count,
                none@ == Seq::new(CHUNK as nat, |i: int| 0u64),
                forall|c: int| 0 <= c < chunks@.len() ==> (#[trigger] chunks@[c])@ == none@,
            decreases count - chunks@.len(),
        {
            chunks.push(none.clone());
        }
        let ghost bits = Seq::new(layout.blocks as nat, |k: int| false);
        proof {
            unset_of_none_set(bits);
            assert forall|k: int| 0 <= k < bits.len() implies #[trigger] bits[k] == bit(chunks@, k) by {
                no_bit_in_zero((k % 64) as u64);
                assert(chunks@[k / SPAN as int]@ == none@);
            }
        }
        Marks { chunks, free: layout.blocks, layout, cursor: 0, bits: Ghost(bits) }
    }

    /// shares chunks until either changes
    pub fn copy(&self) -> (marks: Marks)
        requires
            self.inv(),
        ensures
            marks.inv(),
            marks.layout() == self.layout(),
            forall|a: int| #[trigger] marks.marked(a) == self.marked(a),
    {
        let mut chunks: Vec<Arc<Vec<u64>>> = Vec::with_capacity(self.chunks.len());
        while chunks.len() < self.chunks.len()
            invariant
                chunks@.len() <= self.chunks@.len(),
                forall|c: int| 0 <= c < chunks@.len() ==> chunks@[c] == self.chunks@[c],
            decreases self.chunks@.len() - chunks@.len(),
        {
            chunks.push(self.chunks[chunks.len()].clone());
        }
        assert(chunks@ =~= self.chunks@);
        Marks { chunks, free: self.free, layout: self.layout, cursor: self.cursor, bits: Ghost(self.bits@) }
    }

    /// marks here are marks there
    pub fn within(&self, other: &Marks) -> (yes: bool)
        requires
            self.inv(),
            other.inv(),
        ensures
            yes ==> forall|a: int| #[trigger] self.marked(a) ==> other.marked(a),
    {
        let same = self.layout.data_at == other.layout.data_at && self.layout.blocks == other.layout.blocks;
        if !same || self.chunks.len() != other.chunks.len() {
            return false;
        }
        let mut c: usize = 0;
        while c < self.chunks.len()
            invariant
                c <= self.chunks@.len() == other.chunks@.len(),
                self.held(),
                other.held(),
                forall|d: int, w: int|
                    0 <= d < c && 0 <= w < CHUNK ==> #[trigger] self.chunks@[d]@[w] & !other.chunks@[d]@[w] == 0,
            decreases self.chunks@.len() - c,
        {
            let (mine, theirs) = (&self.chunks[c], &other.chunks[c]);
            if shared(mine, theirs) {
                assert forall|w: int| 0 <= w < CHUNK implies #[trigger] self.chunks@[c as int]@[w]
                    & !other.chunks@[c as int]@[w] == 0 by {
                    let word = self.chunks@[c as int]@[w];
                    assert(word & !word == 0) by (bit_vector);
                }
            } else {
                let mut w: usize = 0;
                while w < CHUNK
                    invariant
                        w <= CHUNK,
                        mine@.len() == CHUNK,
                        theirs@.len() == CHUNK,
                        forall|v: int| 0 <= v < w ==> #[trigger] mine@[v] & !theirs@[v] == 0,
                    decreases CHUNK - w,
                {
                    if mine[w] & !theirs[w] != 0 {
                        return false;
                    }
                    w += 1;
                }
            }
            c += 1;
        }
        assert forall|a: int| #[trigger] self.marked(a) implies other.marked(a) by {
            let k = (a - self.layout.data_at) / BLOCK as int;
            let (d, w) = (k / SPAN as int, k % SPAN as int / 64);
            assert(self.bits@[k] == bit(self.chunks@, k));
            assert(other.bits@[k] == bit(other.chunks@, k));
            assert(self.chunks@[d]@[w] & !other.chunks@[d]@[w] == 0);
            covered_word(self.chunks@[d]@[w], other.chunks@[d]@[w], (k % 64) as u64);
        }
        true
    }

    /// false: extent outside data region
    pub fn mark(&mut self, at: Extent) -> (ok: bool)
        requires
            old(self).inv(),
        ensures
            final(self).inv(),
            final(self).extends(old(self)),
            ok ==> forall|a: int| at.addr <= a < at.addr + at.len ==> #[trigger] final(self).marked(a),
            at.len > 0 && final(self).layout().in_data(at.addr as int) && final(self).layout().in_data(
                at.addr + at.len - 1,
            ) ==> ok,
    {
        if at.len == 0 {
            return true;
        }
        let end = self.layout.data_at + self.layout.blocks * BLOCK;
        if at.addr < self.layout.data_at || at.addr > end || at.len > end - at.addr {
            return false;
        }
        let first = ((at.addr - self.layout.data_at) / BLOCK) as usize;
        let last = ((at.addr + at.len - 1 - self.layout.data_at) / BLOCK) as usize;
        let mut k = first;
        while k <= last
            invariant
                first <= k <= last + 1,
                last < self.bits@.len() <= usize::MAX,
                self.held(),
                self.layout == old(self).layout,
                self.cursor == old(self).cursor,
                self.bits@.len() == old(self).bits@.len(),
                self.free == unset(self.bits@),
                forall|i: int| 0 <= i < self.bits@.len() && old(self).bits@[i] ==> self.bits@[i],
                forall|i: int| first <= i < k ==> self.bits@[i],
            decreases last + 1 - k,
        {
            if !self.get(k) {
                proof {
                    unset_after_set(self.bits@, k as int);
                }
                self.set(k);
                self.free = self.free - 1;
            }
            k += 1;
        }
        assert forall|a: int| at.addr <= a < at.addr + at.len implies #[trigger] self.marked(a) by {
            let i = (a - self.layout.data_at) / BLOCK as int;
            assert(first <= i <= last);
        }
        true
    }

    fn search(&self, from: usize, to: usize) -> (found: Option<usize>)
        requires
            self.held(),
            from <= to <= self.bits@.len(),
        ensures
            found matches Some(k) ==> from <= k < to && !self.bits@[k as int],
    {
        let mut k = from;
        while k < to
            invariant
                self.held(),
                from <= k <= to <= self.bits@.len(),
            decreases to - k,
        {
            // 64 at a time where all are marked
            if k % 64 == 0 && to - k >= 64 && self.chunks[k / SPAN][k % SPAN / 64] == u64::MAX {
                k += 64;
                continue ;
            }
            if !self.get(k) {
                return Some(k);
            }
            k += 1;
        }
        None
    }

    pub fn take(&mut self, want: u64) -> (run: Option<Extent>)
        requires
            old(self).inv(),
            want > 0,
        ensures
            final(self).inv(),
            final(self).extends(old(self)),
            run matches Some(run) ==> {
                &&& 0 < run.len <= want * BLOCK
                &&& run.len % BLOCK == 0
                &&& final(self).layout().in_data(run.addr as int)
                &&& final(self).layout().in_data(run.addr + run.len - 1)
                &&& forall|a: int|
                    #![trigger final(self).marked(a)]
                    #![trigger old(self).marked(a)]
                    run.addr <= a < run.addr + run.len ==> !old(self).marked(a) && final(self).marked(a)
            },
    {
        if self.free == 0 {
            return None;
        }
        let n = self.layout.blocks as usize;
        let found = match self.search(self.cursor, n) {
            Some(k) => Some(k),
            None => self.search(0, self.cursor),
        };
        let first = found?;
        let mut k = first;
        while k < n && ((k - first) as u64) < want && !self.get(k)
            invariant
                self.held(),
                first <= k <= n == self.bits@.len(),
                (k - first) as u64 <= want,
                self.layout == old(self).layout,
                self.bits@.len() == old(self).bits@.len(),
                forall|i: int| 0 <= i < n && old(self).bits@[i] ==> self.bits@[i],
                forall|i: int| first <= i < k ==> !old(self).bits@[i] && self.bits@[i],
                forall|i: int| k <= i < n ==> self.bits@[i] == old(self).bits@[i],
                !old(self).bits@[first as int],
                self.free == unset(self.bits@),
                self.cursor == old(self).cursor,
            decreases n - k,
        {
            proof {
                unset_after_set(self.bits@, k as int);
            }
            self.set(k);
            self.free = self.free - 1;
            k += 1;
        }
        self.cursor = k;
        let run = Extent {
            addr: self.layout.data_at + first as u64 * BLOCK,
            len: (k - first) as u64 * BLOCK,
        };
        assert forall|a: int|
            #![trigger self.marked(a)]
            #![trigger old(self).marked(a)]
            run.addr <= a < run.addr + run.len implies !old(self).marked(a) && self.marked(a) by {
            let i = (a - self.layout.data_at) / BLOCK as int;
            assert(first <= i < k);
        }
        Some(run)
    }

    pub fn room(&self) -> (room: u64)
        ensures
            room == self.layout().room,
    {
        self.layout.room
    }

    pub fn free(&self) -> u64 {
        self.free
    }
}

} // verus!
