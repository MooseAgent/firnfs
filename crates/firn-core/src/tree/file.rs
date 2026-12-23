#[cfg(verus_keep_ghost)]
use super::blocks::{nowhere, piece, stored};
use super::blocks::{Block, Blocks, Cursor, Fill};
#[cfg(verus_keep_ghost)]
use crate::disk::below;
#[cfg(verus_keep_ghost)]
use crate::disk::{drawn_from, fits, gathered, gathered_push};
use crate::disk::{Extent, Found, Piece, Sum};
use crate::model::BLOCK;
#[cfg(verus_keep_ghost)]
use crate::model::FILE_MAX;
#[cfg(verus_keep_ghost)]
use crate::model::{block_aligned, punched, resized, spliced, spliced_in_pieces, stretched};
#[cfg(verus_keep_ghost)]
use crate::stored::{joined, joined_len, shaped, total, total_grows};
use std::ops::{ControlFlow, Range};
use vstd::prelude::*;

verus! {

/// block.len: bytes stored. rest reads zero. 0 is a hole
pub struct File {
    size: u64,
    blocks: Blocks,
}

spec fn byte(blocks: Seq<Extent>, body: Seq<u8>, j: int) -> u8 {
    let (k, r) = (j / BLOCK as int, j % BLOCK as int);
    if k < blocks.len() && r < blocks[k].len {
        body[blocks[k].addr + r]
    } else {
        0
    }
}

spec fn content(size: nat, blocks: Seq<Extent>, body: Seq<u8>) -> Seq<u8> {
    Seq::new(size, |j: int| byte(blocks, body, j))
}

/// no block past file end or block size
spec fn tidy(size: nat, blocks: Seq<Extent>) -> bool {
    forall|k: int|
        0 <= k < blocks.len() ==> (#[trigger] blocks[k]).len <= BLOCK && k * BLOCK + blocks[k].len <= size
}

spec fn fenced(blocks: Seq<Extent>, allowed: spec_fn(int) -> bool) -> bool {
    forall|k: int, r: int|
        0 <= k < blocks.len() && 0 <= r < (#[trigger] blocks[k]).len ==> allowed(
            #[trigger] (blocks[k].addr + r),
        )
}

spec fn pieces(len: int) -> int {
    (len + BLOCK - 1) / BLOCK as int
}

/// run laid over blocks from `first`
spec fn laid(blocks: Seq<Extent>, first: int, at: Extent, n: int) -> Seq<Extent> {
    Seq::new(
        if blocks.len() > first + n {
            blocks.len()
        } else {
            (first + n) as nat
        },
        |k: int|
            if first <= k < first + n {
                piece(at, k - first)
            } else {
                blocks[k]
            },
    )
}

/// `before` plus holes up to `first`
spec fn pads(before: Seq<Extent>, padded: Seq<Extent>, first: int) -> bool {
    &&& padded.len() >= before.len()
    &&& padded.len() >= first
    &&& padded.len() == before.len() || padded.len() == first
    &&& forall|k: int| 0 <= k < before.len() ==> padded[k] == before[k]
    &&& forall|k: int| before.len() <= k < padded.len() ==> (#[trigger] padded[k]).len == 0
}

spec fn grown(size: nat, off: nat, len: nat) -> nat {
    if off + len > size {
        off + len
    } else {
        size
    }
}

proof fn laying_splices(size: nat, before: Seq<Extent>, padded: Seq<Extent>, off: nat, at: Extent, body: Seq<u8>)
    requires
        tidy(size, before),
        block_aligned(size, off, at.len as nat),
        at.addr + at.len <= body.len() <= u64::MAX,
        pads(before, padded, off as int / BLOCK as int),
    ensures
        content(
            grown(size, off, at.len as nat),
            laid(padded, off as int / BLOCK as int, at, pieces(at.len as int)),
            body,
        ) == spliced(content(size, before, body), off, at.of(body)),
{
    let (first, count) = (off as int / BLOCK as int, pieces(at.len as int));
    let (new_size, blocks) = (grown(size, off, at.len as nat), laid(padded, first, at, count));
    let (old_bytes, src) = (content(size, before, body), at.of(body));
    let want = spliced(old_bytes, off, src);
    let head = resized(old_bytes, off);
    assert forall|j: int| 0 <= j < new_size implies byte(blocks, body, j) == want[j] by {
        let (k, r) = (j / BLOCK as int, j % BLOCK as int);
        if j < off {
            assert(want[j] == head[j]);
            if j < size {
                assert(head[j] == old_bytes[j]);
            } else if k < before.len() {
                assert(k * BLOCK + before[k].len <= size);
            }
        } else if j < off + at.len {
            assert(j - off == (k - first) * BLOCK + r);
            assert(want[j] == src[j - off]);
        } else {
            assert(want[j] == old_bytes[j]);
        }
    }
    assert(content(new_size, blocks, body) =~= want);
}

proof fn laying_keeps_tidy(size: nat, before: Seq<Extent>, padded: Seq<Extent>, off: nat, at: Extent)
    requires
        tidy(size, before),
        off % BLOCK as nat == 0,
        pads(before, padded, off as int / BLOCK as int),
    ensures
        tidy(grown(size, off, at.len as nat), laid(padded, off as int / BLOCK as int, at, pieces(at.len as int))),
{
    let (first, count) = (off as int / BLOCK as int, pieces(at.len as int));
    let blocks = laid(padded, first, at, count);
    assert forall|k: int| 0 <= k < blocks.len() implies (#[trigger] blocks[k]).len <= BLOCK && k * BLOCK
        + blocks[k].len <= grown(size, off, at.len as nat) by {
        if !(first <= k < first + count) && k < before.len() {
            assert(before[k].len <= BLOCK);
        }
    }
}

proof fn laying_keeps_fence(
    before: Seq<Extent>,
    padded: Seq<Extent>,
    first: int,
    at: Extent,
    allowed: spec_fn(int) -> bool,
)
    requires
        fenced(before, allowed),
        forall|i: int| at.addr <= i < at.addr + at.len ==> #[trigger] allowed(i),
        pads(before, padded, first),
        at.addr + at.len <= u64::MAX,
    ensures
        fenced(laid(padded, first, at, pieces(at.len as int)), allowed),
{
    let blocks = laid(padded, first, at, pieces(at.len as int));
    assert forall|k: int, r: int|
        0 <= k < blocks.len() && 0 <= r < (#[trigger] blocks[k]).len implies allowed(
        #[trigger] (blocks[k].addr + r),
    ) by {
        if first <= k < first + pieces(at.len as int) {
            assert(allowed(at.addr + ((k - first) * BLOCK + r)));
        } else if k < before.len() {
            assert(allowed(before[k].addr + r));
        }
    }
}

/// block `k` without what is at or past `off`
spec fn cut(block: Extent, k: int, off: int) -> Extent {
    let stays = if k == off / BLOCK as int {
        off % BLOCK as int
    } else {
        0
    };
    if stays == 0 {
        nowhere()
    } else if stays >= block.len {
        block
    } else {
        Extent { len: stays as u64, ..block }
    }
}

proof fn punching_zeroes(size: nat, before: Seq<Extent>, now: Seq<Extent>, off: int, len: int, stop: int, body: Seq<u8>)
    requires
        tidy(size, before),
        0 <= off <= off + len,
        (off + len) % BLOCK as int == 0 || off + len >= size,
        now.len() == before.len(),
        stop == if off + len >= size || (off + len) / BLOCK as int >= before.len() {
            before.len() as int
        } else {
            (off + len) / BLOCK as int
        },
        forall|i: int|
            0 <= i < before.len() ==> if off / BLOCK as int <= i < stop {
                #[trigger] now[i] == cut(before[i], i, off)
            } else {
                now[i] == before[i]
            },
    ensures
        tidy(size, now),
        content(size, now, body) == punched(content(size, before, body), off as nat, len as nat),
{
    let want = punched(content(size, before, body), off as nat, len as nat);
    assert forall|k: int| 0 <= k < now.len() implies (#[trigger] now[k]).len <= BLOCK && k * BLOCK + now[k].len <= size by {
        assert(before[k].len <= BLOCK);
    }
    assert forall|j: int| 0 <= j < size implies byte(now, body, j) == want[j] by {
        let (k, r) = (j / BLOCK as int, j % BLOCK as int);
        assert(content(size, before, body)[j] == byte(before, body, j));
        if k < before.len() {
            assert(now[k].len <= before[k].len && (now[k].len > 0 ==> now[k].addr == before[k].addr));
        }
    }
    assert(content(size, now, body) =~= want);
}

impl File {
    pub closed spec fn size(&self) -> nat {
        self.size as nat
    }

    pub closed spec fn bytes(&self, body: Seq<u8>) -> Seq<u8> {
        content(self.size as nat, self.blocks@, body)
    }

    pub closed spec fn inv(&self) -> bool {
        self.size <= FILE_MAX && tidy(self.size as nat, self.blocks@)
    }

    pub closed spec fn confined(&self, allowed: spec_fn(int) -> bool) -> bool {
        fenced(self.blocks@, allowed)
    }

    pub proof fn bytes_depend_on_confined(&self, allowed: spec_fn(int) -> bool, a: Seq<u8>, b: Seq<u8>)
        requires
            self.confined(allowed),
            forall|i: int| allowed(i) ==> a[i] == b[i],
        ensures
            self.bytes(a) == self.bytes(b),
    {
        assert forall|j: int| 0 <= j < self.size implies byte(self.blocks@, a, j) == byte(
            self.blocks@,
            b,
            j,
        ) by {
            let (k, r) = (j / BLOCK as int, j % BLOCK as int);
            if k < self.blocks@.len() && r < self.blocks@[k].len {
                assert(allowed(self.blocks@[k].addr + r));
            }
        }
        assert(self.bytes(a) =~= self.bytes(b));
    }

    pub proof fn confined_weakens(&self, a: spec_fn(int) -> bool, b: spec_fn(int) -> bool)
        requires
            self.confined(a),
            forall|i: int| #![trigger a(i)] a(i) ==> b(i),
        ensures
            self.confined(b),
    {
        assert forall|k: int, r: int|
            0 <= k < self.blocks@.len() && 0 <= r < (#[trigger] self.blocks@[k]).len implies b(
            #[trigger] (self.blocks@[k].addr + r),
        ) by {
            assert(a(self.blocks@[k].addr + r));
        }
    }

    pub fn new() -> (file: File)
        ensures
            file.inv(),
            file.size() == 0,
            forall|body: Seq<u8>| #[trigger] file.bytes(body) == Seq::<u8>::empty(),
            forall|allowed: spec_fn(int) -> bool| #[trigger] file.confined(allowed),
    {
        let file = File { size: 0, blocks: Blocks::new() };
        assert forall|body: Seq<u8>| #[trigger] file.bytes(body) == Seq::<u8>::empty() by {
            assert(file.bytes(body) =~= Seq::<u8>::empty());
        }
        file
    }

    pub proof fn size_is_len(&self, body: Seq<u8>)
        ensures
            self.bytes(body).len() == self.size(),
    {
    }

    /// trailing holes do not count
    pub fn same(&self, other: &File) -> (eq: bool)
        ensures
            eq ==> forall|body: Seq<u8>| #[trigger] self.bytes(body) == other.bytes(body),
    {
        if self.size != other.size {
            return false;
        }
        if !self.blocks.same(&other.blocks) {
            return false;
        }
        assert forall|body: Seq<u8>| #[trigger] self.bytes(body) == other.bytes(body) by {
            assert forall|j: int| 0 <= j < self.size implies byte(self.blocks@, body, j) == byte(
                other.blocks@,
                body,
                j,
            ) by {
                let i = j / BLOCK as int;
                assert(stored(self.blocks@, i) == stored(other.blocks@, i));
            }
            assert(self.bytes(body) =~= other.bytes(body));
        }
        true
    }

    /// since-fork compare: what is still shared with `was` is not read
    pub fn same_since(&self, was: &File, other: &File, their_was: &File, Ghost(body): Ghost<Seq<u8>>) -> (eq: bool)
        requires
            was.bytes(body) == their_was.bytes(body),
        ensures
            eq ==> self.bytes(body) == other.bytes(body),
    {
        if self.size != other.size {
            return false;
        }
        // whole blocks of `was`
        let inside = (was.size / BLOCK) as usize;
        if !self.blocks.same_since(&was.blocks, &other.blocks, &their_was.blocks, inside) {
            return false;
        }
        assert forall|j: int| 0 <= j < self.size implies byte(self.blocks@, body, j) == byte(other.blocks@, body, j) by {
            let i = j / BLOCK as int;
            if stored(self.blocks@, i) != stored(other.blocks@, i) {
                assert(stored(self.blocks@, i) == stored(was.blocks@, i));
                assert(j < was.size);
                assert(was.bytes(body).len() == was.size && their_was.bytes(body).len() == their_was.size);
                assert(was.bytes(body)[j] == byte(was.blocks@, body, j));
                assert(their_was.bytes(body)[j] == byte(their_was.blocks@, body, j));
                assert(byte(self.blocks@, body, j) == byte(was.blocks@, body, j));
                assert(byte(other.blocks@, body, j) == byte(their_was.blocks@, body, j));
            }
        }
        assert(self.bytes(body) =~= other.bytes(body));
        true
    }

    pub fn len(&self) -> (size: u64)
        ensures
            size == self.size(),
    {
        self.size
    }

    /// runs end to end from `off`. `sums`: of their blocks, in order
    pub fn write(&mut self, off: u64, runs: &[Extent], sums: &[u32], Ghost(body): Ghost<Seq<u8>>)
        requires
            old(self).inv(),
            forall|r: int| 0 <= r < runs@.len() ==> (#[trigger] runs@[r]).within(body.len()),
            shaped(runs@),
            body.len() <= u64::MAX,
            off + total(runs@) <= FILE_MAX,
            block_aligned(old(self).size(), off as nat, total(runs@)),
        ensures
            final(self).inv(),
            final(self).bytes(body) == spliced(old(self).bytes(body), off as nat, joined(runs@, body)),
            forall|allowed: spec_fn(int) -> bool|
                old(self).confined(allowed) && (forall|r: int, a: int|
                    #![trigger runs@[r], allowed(a)]
                    0 <= r < runs@.len() && runs@[r].holds(a) ==> allowed(a)) ==> #[trigger] final(self).confined(
                    allowed,
                ),
    {
        let ghost was = self.bytes(body);
        let ghost size = self.size();
        let none = Extent { addr: 0, len: 0 };
        proof {
            self.size_is_len(body);
            total_grows(runs@, 0);
            assert(runs@.take(0) =~= Seq::<Extent>::empty());
            assert(none.of(body) =~= Seq::<u8>::empty());
        }
        // a write of nothing still reaches `off`
        self.lay(off, none, sums, off, Ghost(body));
        let (mut k, mut at): (usize, u64) = (0, off);
        while k < runs.len()
            invariant
                self.inv(),
                k <= runs@.len(),
                at == off + total(runs@.take(k as int)),
                k < runs@.len() ==> at % BLOCK == 0,
                was.len() == size,
                off % BLOCK == 0,
                off + total(runs@) <= FILE_MAX,
                (off + total(runs@)) % BLOCK as int == 0 || off + total(runs@) >= size,
                shaped(runs@),
                body.len() <= u64::MAX,
                forall|r: int| 0 <= r < runs@.len() ==> (#[trigger] runs@[r]).within(body.len()),
                self.bytes(body) == spliced(was, off as nat, joined(runs@.take(k as int), body)),
                forall|allowed: spec_fn(int) -> bool|
                    old(self).confined(allowed) && (forall|r: int, a: int|
                        #![trigger runs@[r], allowed(a)]
                        0 <= r < runs@.len() && runs@[r].holds(a) ==> allowed(a)) ==> #[trigger] self.confined(allowed),
            decreases runs@.len() - k,
        {
            let run = runs[k];
            let ghost head = runs@.take(k as int);
            let ghost mid = *self;
            proof {
                total_grows(runs@, k as int);
                total_grows(runs@, k + 1);
                assert(runs@.take(k + 1).drop_last() =~= head);
                assert forall|r: int| 0 <= r < head.len() implies (#[trigger] head[r]).within(body.len()) by {
                    assert(head[r] == runs@[r]);
                }
                joined_len(head, body);
                self.size_is_len(body);
                if k + 1 < runs@.len() {
                    assert(runs@[k as int].len % BLOCK == 0);
                    assert((at + run.len) % BLOCK as int == 0) by (nonlinear_arith)
                        requires
                            at % BLOCK == 0,
                            run.len % BLOCK == 0,
                    ;
                } else {
                    assert(runs@.take(k + 1) =~= runs@);
                }
            }
            self.lay(at, run, sums, off, Ghost(body));
            proof {
                spliced_in_pieces(was, off as nat, joined(head, body), run.of(body));
                assert forall|allowed: spec_fn(int) -> bool|
                    old(self).confined(allowed) && (forall|r: int, a: int|
                        #![trigger runs@[r], allowed(a)]
                        0 <= r < runs@.len() && runs@[r].holds(a) ==> allowed(a)) implies #[trigger] self.confined(
                    allowed,
                ) by {
                    assert(mid.confined(allowed));
                    assert forall|i: int| run.addr <= i < run.addr + run.len implies #[trigger] allowed(i) by {
                        assert(runs@[k as int].holds(i));
                    }
                }
            }
            at += run.len;
            k += 1;
        }
        assert(runs@.take(k as int) =~= runs@);
    }

    /// one run of the write from `start`
    #[verifier::loop_isolation(false)]
    fn lay(&mut self, off: u64, at: Extent, sums: &[u32], start: u64, Ghost(body): Ghost<Seq<u8>>)
        requires
            old(self).inv(),
            start <= off,
            at.within(body.len()),
            body.len() <= u64::MAX,
            off + at.len <= FILE_MAX,
            block_aligned(old(self).size(), off as nat, at.len as nat),
        ensures
            final(self).inv(),
            final(self).bytes(body) == spliced(old(self).bytes(body), off as nat, at.of(body)),
            forall|allowed: spec_fn(int) -> bool|
                old(self).confined(allowed) && (forall|i: int|
                    at.addr <= i < at.addr + at.len ==> #[trigger] allowed(i)) ==> #[trigger] final(self).confined(
                    allowed,
                ),
    {
        let first = (off / BLOCK) as usize;
        let ghost before = self.blocks@;
        if self.blocks.len() < first {
            self.blocks.resize(first);
        }
        let ghost padded = self.blocks@;
        let count = at.len / BLOCK + if at.len % BLOCK != 0 {
            1
        } else {
            0
        };
        if count > 0 {
            let skip = first as u64 - start / BLOCK;
            self.blocks.fill(
                first,
                first + count as usize,
                &Fill::Run { first: first as u64, at, sums, skip },
            );
        }
        assert(self.blocks@ =~= laid(padded, first as int, at, pieces(at.len as int)));
        if off + at.len > self.size {
            self.size = off + at.len;
        }
        proof {
            laying_splices(old(self).size as nat, before, padded, off as nat, at, body);
            laying_keeps_tidy(old(self).size as nat, before, padded, off as nat, at);
            assert forall|allowed: spec_fn(int) -> bool|
                old(self).confined(allowed) && (forall|i: int|
                    at.addr <= i < at.addr + at.len ==> #[trigger] allowed(i)) implies #[trigger] self.confined(
                allowed,
            ) by {
                laying_keeps_fence(before, padded, first as int, at, allowed);
            }
        }
    }

    /// shrink shortens the last block's stored length: no data moves
    pub fn resize(&mut self, len: u64, Ghost(body): Ghost<Seq<u8>>)
        requires
            old(self).inv(),
            len <= FILE_MAX,
        ensures
            final(self).inv(),
            final(self).bytes(body) == resized(old(self).bytes(body), len as nat),
            forall|allowed: spec_fn(int) -> bool|
                old(self).confined(allowed) ==> #[trigger] final(self).confined(allowed),
    {
        let (keep, rest) = ((len / BLOCK) as usize, len % BLOCK);
        let ghost before = self.blocks@;
        if len < self.size && keep < self.blocks.len() {
            if rest == 0 {
                self.blocks.resize(keep);
            } else {
                self.blocks.resize(keep + 1);
                let last = self.blocks.get(keep);
                if last.len as u64 > rest {
                    self.blocks.fill(keep, keep + 1, &Fill::One(Block { len: rest as u16, ..last }));
                }
            }
        }
        self.size = len;
        proof {
            let now = self.blocks@;
            assert forall|k: int| 0 <= k < now.len() implies {
                &&& now[k].addr == before[k].addr
                &&& now[k].len <= before[k].len
                &&& (k != keep || len >= old(self).size) ==> now[k] == before[k]
                &&& len < old(self).size ==> k * BLOCK + (#[trigger] now[k]).len <= len
            } by {
                if len < old(self).size {
                    assert(k < keep ==> k * BLOCK + BLOCK <= keep * BLOCK) by (nonlinear_arith);
                    assert(keep * BLOCK + rest == len) by (nonlinear_arith)
                        requires
                            keep == len / BLOCK,
                            rest == len % BLOCK,
                    ;
                }
            }
            let want = resized(old(self).bytes(body), len as nat);
            assert forall|j: int| 0 <= j < len implies byte(now, body, j) == want[j] by {
                let (k, r) = (j / BLOCK as int, j % BLOCK as int);
                if j < old(self).size {
                    assert(old(self).bytes(body)[j] == byte(before, body, j));
                    assert(k == keep ==> r < rest) by (nonlinear_arith)
                        requires
                            j < len,
                            k == j / BLOCK as int,
                            r == j % BLOCK as int,
                            keep == len / BLOCK,
                            rest == len % BLOCK,
                    ;
                    assert(k <= keep) by (nonlinear_arith)
                        requires
                            0 <= j < len,
                            k == j / BLOCK as int,
                            keep == len / BLOCK,
                    ;
                }
            }
            assert(self.bytes(body) =~= want);
            assert forall|allowed: spec_fn(int) -> bool| old(self).confined(allowed) implies #[trigger] self.confined(
                allowed,
            ) by {
                assert forall|k: int, r: int| 0 <= k < now.len() && 0 <= r < (#[trigger] now[k]).len implies allowed(
                    #[trigger] (now[k].addr + r),
                ) by {
                    assert(allowed(before[k].addr + r));
                }
            }
        }
    }

    /// blocks become holes. first one keeps what is before `off`
    pub fn punch(&mut self, off: u64, len: u64, Ghost(body): Ghost<Seq<u8>>)
        requires
            old(self).inv(),
            off + len <= FILE_MAX,
            (off + len) % BLOCK as int == 0 || off + len >= old(self).size(),
        ensures
            final(self).inv(),
            final(self).bytes(body) == punched(old(self).bytes(body), off as nat, len as nat),
            forall|allowed: spec_fn(int) -> bool|
                old(self).confined(allowed) ==> #[trigger] final(self).confined(allowed),
    {
        let ghost before = self.blocks@;
        let (first, keep) = ((off / BLOCK) as usize, off % BLOCK);
        let to = (off + len) / BLOCK;
        let stop = if off + len >= self.size || to >= self.blocks.len() as u64 {
            self.blocks.len()
        } else {
            to as usize
        };
        if first < stop {
            let whole = if keep == 0 {
                first
            } else {
                let block = self.blocks.get(first);
                if keep < block.len as u64 {
                    self.blocks.fill(first, first + 1, &Fill::One(Block { len: keep as u16, ..block }));
                }
                first + 1
            };
            self.blocks.clear(whole, stop);
        }
        proof {
            punching_zeroes(old(self).size as nat, before, self.blocks@, off as int, len as int, stop as int, body);
            assert forall|allowed: spec_fn(int) -> bool| old(self).confined(allowed) implies #[trigger] self.confined(
                allowed,
            ) by {
                let now = self.blocks@;
                assert forall|k: int, r: int| 0 <= k < now.len() && 0 <= r < (#[trigger] now[k]).len implies allowed(
                    #[trigger] (now[k].addr + r),
                ) by {
                    assert(allowed(before[k].addr + r));
                }
            }
        }
    }

    /// holes in the range become kept ones. it ends in the file
    pub fn reserve(&mut self, off: u64, len: u64, Ghost(body): Ghost<Seq<u8>>)
        requires
            old(self).inv(),
            off + len <= FILE_MAX,
        ensures
            final(self).inv(),
            final(self).bytes(body) == stretched(old(self).bytes(body), (off + len) as nat),
            forall|allowed: spec_fn(int) -> bool|
                old(self).confined(allowed) ==> #[trigger] final(self).confined(allowed),
    {
        let ghost before = self.blocks@;
        let end = off + len;
        let first = (off / BLOCK) as usize;
        let stop = (end / BLOCK) as usize + if end % BLOCK != 0 {
            1
        } else {
            0
        };
        if first < stop {
            self.blocks.fill(first, stop, &Fill::Keep);
        } else if self.blocks.len() < stop {
            self.blocks.resize(stop);
        }
        if self.size < end {
            self.size = end;
        }
        proof {
            let now = self.blocks@;
            let (was, size) = (old(self).size as nat, self.size as nat);
            assert forall|k: int| 0 <= k < now.len() implies (#[trigger] now[k]).len <= BLOCK && k * BLOCK + now[k].len <= size by {
                if k < before.len() {
                    assert(before[k].len <= BLOCK && k * BLOCK + before[k].len <= was);
                }
            }
            let want = stretched(old(self).bytes(body), end as nat);
            assert forall|j: int| 0 <= j < size implies byte(now, body, j) == want[j] by {
                let k = j / BLOCK as int;
                if j < was {
                    assert(old(self).bytes(body)[j] == byte(before, body, j));
                } else if k < before.len() {
                    assert(k * BLOCK + before[k].len <= was);
                }
            }
            assert(self.bytes(body) =~= want);
            assert forall|allowed: spec_fn(int) -> bool| old(self).confined(allowed) implies #[trigger] self.confined(
                allowed,
            ) by {
                assert forall|k: int, r: int| 0 <= k < now.len() && 0 <= r < (#[trigger] now[k]).len implies allowed(
                    #[trigger] (now[k].addr + r),
                ) by {
                    assert(allowed(before[k].addr + r));
                }
            }
        }
    }

    /// one piece per run of blocks adjacent on the device
    pub fn locate(
        &self,
        off: u64,
        len: usize,
        Ghost(body): Ghost<Seq<u8>>,
        Ghost(allowed): Ghost<spec_fn(int) -> bool>,
    ) -> (found: Found)
        requires
            self.inv(),
            self.confined(allowed),
            body.len() <= u64::MAX,
            forall|a: int| #[trigger] allowed(a) ==> 0 <= a < body.len(),
        ensures
            fits(found.pieces@, body.len()),
            drawn_from(found.pieces@, allowed),
            gathered(found.pieces@, body).len() <= len,
            ({
                let all = self.bytes(body);
                let start = if off < all.len() {
                    off as int
                } else {
                    all.len() as int
                };
                let end = if start + len < all.len() {
                    start + len
                } else {
                    all.len() as int
                };
                gathered(found.pieces@, body) == all.subrange(start, end)
            }),
    {
        let ghost all = self.bytes(body);
        proof {
            assert forall|k: int, r: int| 0 <= k < self.blocks@.len() && 0 <= r < (#[trigger] self.blocks@[k]).len implies below(
                body.len(),
            )(#[trigger] (self.blocks@[k].addr + r)) by {
                assert(allowed(self.blocks@[k].addr + r));
            }
        }
        let start = if off < self.size {
            off
        } else {
            self.size
        };
        let end = if (len as u64) < self.size - start {
            start + len as u64
        } else {
            self.size
        };
        let mut out: Vec<Piece> = Vec::new();
        let mut sums: Vec<Sum> = Vec::new();
        let mut blocks = Cursor::new(&self.blocks);
        let mut at = start;
        proof {
            assert(gathered(out@, body) =~= all.subrange(start as int, at as int));
        }
        while at < end
            invariant
                start <= at <= end <= self.size,
                self.inv(),
                self.confined(allowed),
                self.confined(below(body.len())),
                body.len() <= u64::MAX,
                all == self.bytes(body),
                fits(out@, body.len()),
                drawn_from(out@, allowed),
                gathered(out@, body) == all.subrange(start as int, at as int),
                blocks.wf(),
                blocks.all() == self.blocks@,
            decreases end - at,
        {
            let k = (at / BLOCK) as usize;
            let r = at % BLOCK;
            let ghost before = out@;
            let first = blocks.get(k);
            if r < first.len as u64 {
                sums.push(first.sum());
                let mut run = if end - at < first.len as u64 - r {
                    end - at
                } else {
                    first.len as u64 - r
                };
                let mut next = k + 1;
                proof {
                    assert(first.extent() == self.blocks@[k as int]);
                    assert(below(body.len())(self.blocks@[k as int].addr + r));
                    assert(below(body.len())(first.addr + r));
                    assert(below(body.len())(self.blocks@[k as int].addr + (r + run - 1)));
                    assert(below(body.len())(first.addr + (r + run - 1)));
                }
                let mut block = blocks.get(next);
                while at + run < end && (at + run) % BLOCK == 0 && block.len > 0 && block.addr == first.addr + r + run
                    invariant
                        blocks.wf(),
                        blocks.all() == self.blocks@,
                        block.extent() == stored(self.blocks@, next as int),
                        self.inv(),
                        self.confined(below(body.len())),
                        body.len() <= u64::MAX,
                        k == at / BLOCK,
                        r == at % BLOCK,
                        first.extent() == self.blocks@[k as int],
                        k < next <= self.blocks@.len(),
                        0 < run <= end - at,
                        at <= end <= self.size <= FILE_MAX,
                        first.addr + r + run <= body.len(),
                        (next - 1) * BLOCK < at + run <= next * BLOCK,
                        forall|p: int|
                            at <= p < at + run ==> {
                                let b = #[trigger] self.blocks@[p / BLOCK as int];
                                &&& (p / BLOCK as int) < next
                                &&& (p % BLOCK as int) < b.len
                                &&& b.addr + p % BLOCK as int == first.addr + r + (p - at)
                            },
                    decreases end - at - run,
                {
                    sums.push(block.sum());
                    let more = if end - at - run < block.len as u64 {
                        end - at - run
                    } else {
                        block.len as u64
                    };
                    proof {
                        assert(block.extent() == self.blocks@[next as int]);
                        assert(below(body.len())(self.blocks@[next as int].addr + 0));
                        assert(below(body.len())(self.blocks@[next as int].addr + (more - 1)));
                        assert(below(body.len())(block.addr + 0));
                        assert(below(body.len())(block.addr + (more - 1)));
                        assert(at + run == next * BLOCK) by (nonlinear_arith)
                            requires
                                (next - 1) * BLOCK < at + run <= next * BLOCK,
                                (at + run) % BLOCK as int == 0,
                        ;
                        assert forall|p: int| at + run <= p < at + run + more implies {
                            let b = #[trigger] self.blocks@[p / BLOCK as int];
                            &&& (p / BLOCK as int) < next + 1
                            &&& (p % BLOCK as int) < b.len
                            &&& b.addr + p % BLOCK as int == first.addr + r + (p - at)
                        } by {
                            assert(p / BLOCK as int == next && p % BLOCK as int == p - next * BLOCK);
                        }
                    }
                    run += more;
                    next += 1;
                    block = blocks.get(next);
                }
                let piece = Piece { at: Some(first.addr + r), len: run };
                out.push(piece);
                proof {
                    gathered_push(before, piece, body);
                    let want = all.subrange(start as int, at + run);
                    let got = gathered(before, body) + piece.of(body);
                    assert forall|j: int| 0 <= j < got.len() implies got[j] == want[j] by {
                        let p = start + j;
                        if p >= at {
                            assert(all[p] == byte(self.blocks@, body, p));
                            let b = self.blocks@[p / BLOCK as int];
                            assert(b.addr + p % BLOCK as int == first.addr + r + (p - at));
                        }
                    }
                    assert(got =~= want);
                    assert forall|i: int, a: int| 0 <= i < out@.len() && #[trigger] out@[i].holds(a) implies allowed(
                        a,
                    ) by {
                        if i < before.len() {
                            assert(before[i].holds(a));
                        } else {
                            let p = at + (a - first.addr - r);
                            let b = self.blocks@[p / BLOCK as int];
                            assert(allowed(b.addr + p % BLOCK as int));
                        }
                    }
                    assert forall|i: int| 0 <= i < out@.len() implies (#[trigger] out@[i]).within(body.len()) by {
                        if i < before.len() {
                            assert(before[i].within(body.len()));
                        }
                    }
                }
                at += run;
            } else {
                // hole or short block: zeros to its end
                let stop = if end - at < BLOCK - r {
                    end
                } else {
                    at - r + BLOCK
                };
                let piece = Piece { at: None, len: stop - at };
                out.push(piece);
                proof {
                    gathered_push(before, piece, body);
                    let want = all.subrange(start as int, stop as int);
                    let got = gathered(before, body) + piece.of(body);
                    assert forall|j: int| 0 <= j < got.len() implies got[j] == want[j] by {
                        let p = start + j;
                        if p >= at {
                            assert(all[p] == byte(self.blocks@, body, p));
                            assert(p / BLOCK as int == k);
                        }
                    }
                    assert(got =~= want);
                    assert forall|i: int, a: int| 0 <= i < out@.len() && #[trigger] out@[i].holds(a) implies allowed(
                        a,
                    ) by {
                        assert(before[i].holds(a));
                    }
                    assert forall|i: int| 0 <= i < out@.len() implies (#[trigger] out@[i]).within(body.len()) by {
                        if i < before.len() {
                            assert(before[i].within(body.len()));
                        }
                    }
                }
                at = stop;
            }
        }
        Found { pieces: out, sums }
    }
}

} // verus!
impl File {
    /// blocks it has on the device
    pub fn held(&self) -> u32 {
        self.blocks.held()
    }

    /// those that are no holes, in order
    pub fn each(&self, range: Range<usize>, f: impl FnMut(usize, &Block) -> ControlFlow<()>) {
        self.blocks.each(range, f)
    }

    pub fn block(&self, k: usize) -> Block {
        self.blocks.get(k)
    }

    /// those unlike `old`'s, where one of the two has a hole too
    pub fn changed(
        &self,
        old: &File,
        range: Range<usize>,
        f: impl FnMut(usize, &Block) -> ControlFlow<()>,
    ) {
        self.blocks.changed(&old.blocks, range, f)
    }
}

impl Clone for File {
    fn clone(&self) -> File {
        File {
            size: self.size,
            blocks: self.blocks.clone(),
        }
    }
}
