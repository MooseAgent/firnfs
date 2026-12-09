use super::layout::Layout;
use crate::disk::Extent;
use crate::model::BLOCK;
use vstd::prelude::*;

verus! {

/// Which data blocks may hold live bytes. A marked block is never handed
/// out; marks are only dropped by building a fresh set at a checkpoint.
pub struct Marks {
    bits: Vec<bool>,
    layout: Layout,
    /// Where the next search starts.
    cursor: usize,
}

impl Marks {
    pub closed spec fn layout(&self) -> Layout {
        self.layout
    }

    pub closed spec fn inv(&self) -> bool {
        &&& self.bits@.len() == self.layout.blocks
        &&& self.layout.data_at + self.layout.blocks * BLOCK <= u64::MAX
        &&& self.cursor <= self.bits@.len()
    }

    /// Byte address `a` is in a marked block.
    pub closed spec fn marked(&self, a: int) -> bool {
        self.layout.in_data(a) && self.bits@[(a - self.layout.data_at) / BLOCK as int]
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
        let mut bits = Vec::new();
        bits.resize(layout.blocks as usize, false);
        Marks { bits, layout, cursor: 0 }
    }

    /// Marks every block `at` touches. Refuses an extent outside the data
    /// region.
    pub fn mark(&mut self, at: Extent) -> (ok: bool)
        requires
            old(self).inv(),
        ensures
            final(self).inv(),
            final(self).extends(old(self)),
            ok ==> forall|a: int| at.addr <= a < at.addr + at.len ==> #[trigger] final(self).marked(a),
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
                last < self.bits@.len(),
                self.layout == old(self).layout,
                self.cursor == old(self).cursor,
                self.bits@.len() == old(self).bits@.len(),
                forall|i: int| 0 <= i < self.bits@.len() && old(self).bits@[i] ==> self.bits@[i],
                forall|i: int| first <= i < k ==> self.bits@[i],
            decreases last + 1 - k,
        {
            self.bits.set(k, true);
            k += 1;
        }
        assert forall|a: int| at.addr <= a < at.addr + at.len implies #[trigger] self.marked(a) by {
            let i = (a - self.layout.data_at) / BLOCK as int;
            assert(first <= i <= last);
        }
        true
    }

    /// First unmarked block in `[from, to)`.
    fn search(&self, from: usize, to: usize) -> (found: Option<usize>)
        requires
            from <= to <= self.bits@.len(),
        ensures
            found matches Some(k) ==> from <= k < to && !self.bits@[k as int],
    {
        let mut k = from;
        while k < to
            invariant
                from <= k <= to <= self.bits@.len(),
            decreases to - k,
        {
            if !self.bits[k] {
                return Some(k);
            }
            k += 1;
        }
        None
    }

    /// Takes a run of up to `want` unmarked blocks and marks it.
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
        let n = self.bits.len();
        let found = match self.search(self.cursor, n) {
            Some(k) => Some(k),
            None => self.search(0, self.cursor),
        };
        let Some(first) = found else {
            return None;
        };
        let mut k = first;
        while k < n && ((k - first) as u64) < want && !self.bits[k]
            invariant
                first <= k <= n == self.bits@.len(),
                (k - first) as u64 <= want,
                self.layout == old(self).layout,
                self.bits@.len() == old(self).bits@.len(),
                forall|i: int| 0 <= i < n && old(self).bits@[i] ==> self.bits@[i],
                forall|i: int| first <= i < k ==> !old(self).bits@[i] && self.bits@[i],
                forall|i: int| k <= i < n ==> self.bits@[i] == old(self).bits@[i],
                !old(self).bits@[first as int],
            decreases n - k,
        {
            self.bits.set(k, true);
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

    /// Number of unmarked blocks.
    pub fn free(&self) -> u64 {
        let mut free: u64 = 0;
        let mut k = 0;
        while k < self.bits.len()
            invariant
                k <= self.bits@.len(),
                free <= k,
            decreases self.bits@.len() - k,
        {
            if !self.bits[k] {
                free += 1;
            }
            k += 1;
        }
        free
    }
}

} // verus!
