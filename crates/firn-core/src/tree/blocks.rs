use crate::arc::{edit, shared};
use crate::disk::{Extent, Sum};
use std::sync::Arc;
use vstd::prelude::*;

verus! {

/// 2 MiB of file
pub const CHUNK: usize = 512;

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

impl Block {
    pub open spec fn extent(self) -> Extent {
        Extent { addr: self.addr, len: self.len as u64 }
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
            yes ==> alike(self.extent(), other.extent()),
    {
        self.len == other.len && self.of == other.of && (self.len == 0 || (self.addr == other.addr && self.crc == other.crc))
    }
}

/// chunks behind Arc: copy shares, change copies one
pub struct Blocks {
    chunks: Vec<Arc<Vec<Block>>>,
    len: u32,
    /// not holes. nothing proved rests on it
    held: u32,
}

spec fn at(chunks: Seq<Arc<Vec<Block>>>, k: int) -> Extent {
    let (c, r) = (k / CHUNK as int, k % CHUNK as int);
    if c < chunks.len() && r < chunks[c]@.len() {
        chunks[c]@[r].extent()
    } else {
        Extent { addr: 0, len: 0 }
    }
}

/// hole past end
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
    /// all chunks full but the last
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
        let blocks = Blocks { chunks: Vec::new(), len: 0, held: 0 };
        assert(blocks@ =~= Seq::empty());
        blocks
    }

    pub fn len(&self) -> (len: usize)
        ensures
            len == self@.len(),
    {
        self.len as usize
    }

    pub fn get(&self, k: usize) -> (block: Block)
        requires
            k < self@.len(),
        ensures
            block.extent() == self@[k as int],
    {
        let (c, r) = (k / CHUNK, k % CHUNK);
        if c < self.chunks.len() && r < self.chunks[c].len() {
            self.chunks[c][r]
        } else {
            HOLE
        }
    }

    pub fn set(&mut self, k: usize, block: Block)
        requires
            old(self).inv(),
            k < old(self)@.len(),
        ensures
            final(self).inv(),
            final(self)@ == old(self)@.update(k as int, block.extent()),
    {
        let (c, r) = (k / CHUNK, k % CHUNK);
        let chunk = edit(&mut self.chunks[c]);
        self.held = self.held.wrapping_sub(chunk[r].held()).wrapping_add(block.held());
        chunk.set(r, block);
        assert(self@ =~= old(self)@.update(k as int, block.extent())) by {
            assert forall|j: int| 0 <= j < self.len implies at(self.chunks@, j) == old(self)@.update(k as int, block.extent())[j] by {
                if j / CHUNK as int != c as int {
                    assert(self.chunks@[j / CHUNK as int] == old(self).chunks@[j / CHUNK as int]);
                }
            }
        }
    }

    pub fn push(&mut self, block: Block)
        requires
            old(self).inv(),
            old(self)@.len() < u32::MAX,
        ensures
            final(self).inv(),
            final(self)@ == old(self)@.push(block.extent()),
    {
        let c = self.len as usize / CHUNK;
        self.held = self.held.wrapping_add(block.held());
        if c == self.chunks.len() {
            let mut chunk = Vec::new();
            chunk.push(block);
            self.chunks.push(Arc::new(chunk));
        } else {
            let chunk = edit(&mut self.chunks[c]);
            chunk.push(block);
        }
        self.len += 1;
        assert(self@ =~= old(self)@.push(block.extent())) by {
            assert forall|j: int| 0 <= j < self.len implies at(self.chunks@, j) == old(self)@.push(block.extent())[j] by {
                if j / CHUNK as int != c as int {
                    assert(self.chunks@[j / CHUNK as int] == old(self).chunks@[j / CHUNK as int]);
                }
            }
        }
    }

    /// shared chunks not read
    pub fn same(&self, other: &Blocks) -> (eq: bool)
        ensures
            eq ==> forall|i: int| 0 <= i ==> alike(#[trigger] stored(self@, i), stored(other@, i)),
    {
        let count = if self.len > other.len {
            self.len as usize
        } else {
            other.len as usize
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
            if !self.stored(k).same(&other.stored(k)) {
                return false;
            }
            k += 1;
        }
        true
    }

    #[verifier::external_body]
    fn held_from(&self, first: usize) -> u32 {
        self.from(first).map(Block::held).sum()
    }

    /// chunk whole in both, one allocation
    pub fn shares(&self, other: &Blocks, c: usize) -> (yes: bool)
        ensures
            yes ==> (c + 1) * CHUNK <= self@.len() && (c + 1) * CHUNK <= other@.len() && forall|i: int|
                c * CHUNK <= i < (c + 1) * CHUNK ==> #[trigger] self@[i] == other@[i],
    {
        if c >= self.len as usize / CHUNK || c >= other.len as usize / CHUNK || c >= self.chunks.len() || c >= other.chunks.len() {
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

    /// hole past end
    pub fn stored(&self, k: usize) -> (block: Block)
        ensures
            block.extent() == stored(self@, k as int),
    {
        if k < self.len as usize {
            self.get(k)
        } else {
            HOLE
        }
    }

    pub fn truncate(&mut self, len: usize)
        requires
            old(self).inv(),
            len <= old(self)@.len(),
        ensures
            final(self).inv(),
            final(self)@ == old(self)@.take(len as int),
    {
        if len == self.len as usize {
            assert(self@ =~= old(self)@.take(len as int));
            return ;
        }
        self.held = self.held.wrapping_sub(self.held_from(len));
        let whole = len / CHUNK;
        let rest = len % CHUNK;
        if rest == 0 {
            self.chunks.truncate(whole);
        } else {
            self.chunks.truncate(whole + 1);
            let chunk = edit(&mut self.chunks[whole]);
            chunk.truncate(rest);
        }
        self.len = len as u32;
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
    /// of the file, on the device
    pub fn held(&self) -> u32 {
        self.held
    }

    pub fn from(&self, first: usize) -> impl Iterator<Item = &Block> {
        let chunks = self.chunks.get(first / CHUNK..).unwrap_or_default();
        (chunks.iter().flat_map(|chunk| chunk.iter())).skip(first % CHUNK)
    }

    /// from the chunk of block `first` on. shared chunks skipped. past
    /// end counts as hole
    pub fn changed<'a>(
        &'a self,
        old: &'a Blocks,
        first: usize,
    ) -> impl Iterator<Item = (usize, Block)> + 'a {
        let chunk = |blocks: &'a Blocks, c: usize| blocks.chunks.get(c);
        let block = |chunk: Option<&Arc<Vec<Block>>>, r: usize| {
            chunk
                .and_then(|chunk| chunk.get(r))
                .copied()
                .unwrap_or(HOLE)
        };
        (first / CHUNK..self.chunks.len().max(old.chunks.len()))
            .map(move |c| (c, chunk(self, c), chunk(old, c)))
            .filter(|(_, new, old)| match (new, old) {
                (Some(new), Some(old)) => !Arc::ptr_eq(new, old),
                _ => true,
            })
            .flat_map(move |(c, new, old)| {
                let len = |chunk: Option<&Arc<Vec<Block>>>| chunk.map_or(0, |chunk| chunk.len());
                (0..len(new).max(len(old)))
                    .map(move |r| (c * CHUNK + r, block(new, r), block(old, r)))
            })
            .filter(|(_, new, old)| !new.same(old))
            .map(|(k, new, _)| (k, new))
    }
}

impl Clone for Blocks {
    fn clone(&self) -> Blocks {
        Blocks {
            chunks: self.chunks.clone(),
            len: self.len,
            held: self.held,
        }
    }
}
