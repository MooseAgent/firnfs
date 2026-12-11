//! Where a file's blocks are, in chunks that copies share.

use super::arc::{edit, shared};
use crate::disk::Extent;
use std::sync::Arc;
use vstd::prelude::*;

verus! {

/// Extents in one chunk: 2 MiB of file.
pub const CHUNK: usize = 512;

/// A file's block map: a vector in chunks behind shared pointers, so a
/// copy shares every chunk and a change copies one.
pub struct Blocks {
    chunks: Vec<Arc<Vec<Extent>>>,
    len: usize,
}

spec fn at(chunks: Seq<Arc<Vec<Extent>>>, k: int) -> Extent {
    let (c, r) = (k / CHUNK as int, k % CHUNK as int);
    if c < chunks.len() && r < chunks[c]@.len() {
        chunks[c]@[r]
    } else {
        Extent { addr: 0, len: 0 }
    }
}

/// Block `i` of a map, or a hole past its end.
pub open spec fn stored(blocks: Seq<Extent>, i: int) -> Extent {
    if i < blocks.len() {
        blocks[i]
    } else {
        Extent { addr: 0, len: 0 }
    }
}

pub open spec fn alike(a: Extent, b: Extent) -> bool {
    a.len == b.len && (a.len > 0 ==> a.addr == b.addr)
}

impl View for Blocks {
    type V = Seq<Extent>;

    closed spec fn view(&self) -> Seq<Extent> {
        Seq::new(self.len as nat, |k: int| at(self.chunks@, k))
    }
}

impl Blocks {
    /// Every chunk is full but the last, which holds the rest.
    pub closed spec fn inv(&self) -> bool {
        &&& self.chunks@.len() * CHUNK >= self.len
        &&& self.len > (self.chunks@.len() - 1) * CHUNK
        &&& forall|c: int|
            0 <= c < self.chunks@.len() ==> (#[trigger] self.chunks@[c])@.len() == if c + 1 < self.chunks@.len() {
                CHUNK as int
            } else {
                self.len - c * CHUNK
            }
    }

    pub fn new() -> (blocks: Blocks)
        ensures
            blocks.inv(),
            blocks@ == Seq::<Extent>::empty(),
    {
        let blocks = Blocks { chunks: Vec::new(), len: 0 };
        assert(blocks@ =~= Seq::empty());
        blocks
    }

    pub fn len(&self) -> (len: usize)
        ensures
            len == self@.len(),
    {
        self.len
    }

    pub fn get(&self, k: usize) -> (block: Extent)
        requires
            k < self@.len(),
        ensures
            block == self@[k as int],
    {
        let (c, r) = (k / CHUNK, k % CHUNK);
        if c < self.chunks.len() && r < self.chunks[c].len() {
            self.chunks[c][r]
        } else {
            Extent { addr: 0, len: 0 }
        }
    }

    pub fn set(&mut self, k: usize, block: Extent)
        requires
            old(self).inv(),
            k < old(self)@.len(),
        ensures
            final(self).inv(),
            final(self)@ == old(self)@.update(k as int, block),
    {
        let (c, r) = (k / CHUNK, k % CHUNK);
        let chunk = edit(&mut self.chunks[c]);
        chunk.set(r, block);
        assert(self@ =~= old(self)@.update(k as int, block)) by {
            assert forall|j: int| 0 <= j < self.len implies at(self.chunks@, j) == old(self)@.update(k as int, block)[j] by {
                if j / CHUNK as int != c as int {
                    assert(self.chunks@[j / CHUNK as int] == old(self).chunks@[j / CHUNK as int]);
                }
            }
        }
    }

    pub fn push(&mut self, block: Extent)
        requires
            old(self).inv(),
            old(self)@.len() < usize::MAX,
        ensures
            final(self).inv(),
            final(self)@ == old(self)@.push(block),
    {
        let c = self.len / CHUNK;
        if c == self.chunks.len() {
            let mut chunk = Vec::new();
            chunk.push(block);
            self.chunks.push(Arc::new(chunk));
        } else {
            let chunk = edit(&mut self.chunks[c]);
            chunk.push(block);
        }
        self.len += 1;
        assert(self@ =~= old(self)@.push(block)) by {
            assert forall|j: int| 0 <= j < self.len implies at(self.chunks@, j) == old(self)@.push(block)[j] by {
                if j / CHUNK as int != c as int {
                    assert(self.chunks@[j / CHUNK as int] == old(self).chunks@[j / CHUNK as int]);
                }
            }
        }
    }

    /// Whether the two map every block alike: the same stored length, and
    /// where that is not zero the same address. A block past the end counts
    /// as a hole. Never a false positive. Chunks the two share are not read.
    pub fn same(&self, other: &Blocks) -> (eq: bool)
        ensures
            eq ==> forall|i: int| 0 <= i ==> alike(#[trigger] stored(self@, i), stored(other@, i)),
    {
        let count = if self.len > other.len {
            self.len
        } else {
            other.len
        };
        let even = self.len == other.len;
        let mut k: usize = 0;
        while k < count
            invariant
                k <= count,
                count >= self.len,
                count >= other.len,
                even == (self.len == other.len),
                forall|i: int| 0 <= i < k ==> alike(#[trigger] stored(self@, i), stored(other@, i)),
            decreases count - k,
        {
            let c = k / CHUNK;
            if even && k % CHUNK == 0 && CHUNK <= count - k && c < self.chunks.len() && c < other.chunks.len() && shared(
                &self.chunks[c],
                &other.chunks[c],
            ) {
                assert forall|i: int| k <= i < k + CHUNK implies alike(#[trigger] stored(self@, i), stored(other@, i)) by {
                    assert(i / CHUNK as int == c);
                    assert(at(self.chunks@, i) == at(other.chunks@, i));
                }
                k += CHUNK;
                continue ;
            }
            let (mine, theirs) = (self.stored(k), other.stored(k));
            if mine.len != theirs.len || (mine.len > 0 && mine.addr != theirs.addr) {
                return false;
            }
            k += 1;
        }
        true
    }

    /// Whether chunk `c` is whole in both and is one allocation. Then the
    /// two agree on every block of it.
    pub fn shares(&self, other: &Blocks, c: usize) -> (yes: bool)
        ensures
            yes ==> (c + 1) * CHUNK <= self@.len() && (c + 1) * CHUNK <= other@.len() && forall|i: int|
                c * CHUNK <= i < (c + 1) * CHUNK ==> #[trigger] self@[i] == other@[i],
    {
        if c >= self.len / CHUNK || c >= other.len / CHUNK || c >= self.chunks.len() || c >= other.chunks.len() {
            return false;
        }
        let yes = shared(&self.chunks[c], &other.chunks[c]);
        if yes {
            assert forall|i: int| c * CHUNK <= i < (c + 1) * CHUNK implies #[trigger] self@[i] == other@[i] by {
                assert(i / CHUNK as int == c);
                assert(at(self.chunks@, i) == at(other.chunks@, i));
            }
        }
        yes
    }

    /// Block `k`, or a hole past the end.
    pub fn stored(&self, k: usize) -> (block: Extent)
        ensures
            block == stored(self@, k as int),
    {
        if k < self.len {
            self.get(k)
        } else {
            Extent { addr: 0, len: 0 }
        }
    }

    /// Keeps the first `len` blocks.
    pub fn truncate(&mut self, len: usize)
        requires
            old(self).inv(),
            len <= old(self)@.len(),
        ensures
            final(self).inv(),
            final(self)@ == old(self)@.take(len as int),
    {
        if len == self.len {
            assert(self@ =~= old(self)@.take(len as int));
            return ;
        }
        let whole = len / CHUNK;
        let rest = len % CHUNK;
        if rest == 0 {
            self.chunks.truncate(whole);
        } else {
            self.chunks.truncate(whole + 1);
            let chunk = edit(&mut self.chunks[whole]);
            chunk.truncate(rest);
        }
        self.len = len;
        assert(self@ =~= old(self)@.take(len as int)) by {
            assert forall|j: int| 0 <= j < len implies at(self.chunks@, j) == old(self)@[j] by {
                if j / CHUNK as int != whole as int {
                    assert(self.chunks@[j / CHUNK as int] == old(self).chunks@[j / CHUNK as int]);
                }
            }
        }
    }
}

} // verus!
impl Blocks {
    /// The blocks from number `first` on.
    pub fn from(&self, first: usize) -> impl Iterator<Item = &Extent> {
        let chunks = self.chunks.get(first / CHUNK..).unwrap_or_default();
        (chunks.iter().flat_map(|chunk| chunk.iter())).skip(first % CHUNK)
    }

    /// The blocks that are not what `old` has at their number, with their
    /// numbers, rising. A block past the end counts as a hole. Chunks the
    /// two share are passed over unread.
    pub fn changed<'a>(&'a self, old: &'a Blocks) -> impl Iterator<Item = (usize, Extent)> + 'a {
        const HOLE: Extent = Extent { addr: 0, len: 0 };
        let chunk = |blocks: &'a Blocks, c: usize| blocks.chunks.get(c);
        let block = |chunk: Option<&Arc<Vec<Extent>>>, r: usize| {
            chunk
                .and_then(|chunk| chunk.get(r))
                .copied()
                .unwrap_or(HOLE)
        };
        let same = |a: Extent, b: Extent| a.len == b.len && (a.len == 0 || a.addr == b.addr);
        (0..self.chunks.len().max(old.chunks.len()))
            .map(move |c| (c, chunk(self, c), chunk(old, c)))
            .filter(|(_, new, old)| match (new, old) {
                (Some(new), Some(old)) => !Arc::ptr_eq(new, old),
                _ => true,
            })
            .flat_map(move |(c, new, old)| {
                (0..CHUNK).map(move |r| (c * CHUNK + r, block(new, r), block(old, r)))
            })
            .filter(move |(_, new, old)| !same(*new, *old))
            .map(|(k, new, _)| (k, new))
    }
}

impl Clone for Blocks {
    fn clone(&self) -> Blocks {
        Blocks {
            chunks: self.chunks.clone(),
            len: self.len,
        }
    }
}
