//! Writes and truncations at any offset, in terms of the block-aligned
//! ones the tree applies. A change that starts or ends inside a block is
//! the aligned change of a wider range that repeats the bytes around it.

#[cfg(verus_keep_ghost)]
use super::edit::*;
#[cfg(verus_keep_ghost)]
use super::space::*;
#[cfg(verus_keep_ghost)]
use super::state::*;
use vstd::prelude::*;

verus! {

/// What `pwrite` does to a tree: `write` without the alignment rule.
pub open spec fn pwrite(t: Tree, by: Vol, ino: Ino, off: u64, data: Seq<u8>, mtime: u64) -> Result<Tree, Error> {
    if let Err(e) = file_at(t, ino) {
        Err(e)
    } else if off + data.len() > FILE_MAX {
        Err(Error::TooBig)
    } else {
        Ok(t.insert(ino, with_data(t[ino], spliced(t[ino].data(), off as nat, data), mtime, by)))
    }
}

/// What `ftruncate` does to a tree: `truncate` without the alignment rule.
pub open spec fn ptruncate(t: Tree, by: Vol, ino: Ino, len: u64, mtime: u64) -> Result<Tree, Error> {
    if let Err(e) = file_at(t, ino) {
        Err(e)
    } else if len > FILE_MAX {
        Err(Error::TooBig)
    } else {
        Ok(t.insert(ino, with_data(t[ino], resized(t[ino].data(), len as nat), mtime, by)))
    }
}

/// `pwrite` on a file of volume `vol`.
pub open spec fn pwrite_in(s: Space, vol: Vol, ino: Ino, off: u64, data: Seq<u8>, mtime: u64) -> Result<
    Space,
    Error,
> {
    if let Err(e) = open_at(s, vol) {
        Err(e)
    } else {
        match pwrite(s[vol].tree, vol, ino, off, data, mtime) {
            Ok(tree) => Ok(with_tree(s, vol, tree)),
            Err(e) => Err(e),
        }
    }
}

/// `ftruncate` on a file of volume `vol`.
pub open spec fn ptruncate_in(s: Space, vol: Vol, ino: Ino, len: u64, mtime: u64) -> Result<Space, Error> {
    if let Err(e) = open_at(s, vol) {
        Err(e)
    } else {
        match ptruncate(s[vol].tree, vol, ino, len, mtime) {
            Ok(tree) => Ok(with_tree(s, vol, tree)),
            Err(e) => Err(e),
        }
    }
}

pub open spec fn block_floor(n: nat) -> nat {
    (n / BLOCK as nat * BLOCK as nat) as nat
}

/// Where a change that ends at `end` stops once widened, in a file of
/// `size` bytes: the next block edge, or the end of the file if that comes
/// first, or `end` itself if it is at or past the end of the file.
pub open spec fn wide_stop(size: nat, end: nat) -> nat {
    let edge = block_floor((end + BLOCK - 1) as nat);
    if end >= size {
        end
    } else if edge < size {
        edge
    } else {
        size
    }
}

/// The bytes a write of `src` at `off` puts at `block_floor(off)` once
/// widened: what was before it in its first block, `src`, and what was
/// after it in its last.
pub open spec fn widened(data: Seq<u8>, off: nat, src: Seq<u8>) -> Seq<u8> {
    let end = off + src.len();
    let stop = wide_stop(data.len(), end);
    resized(data, off).subrange(block_floor(off) as int, off as int) + src + resized(data, stop).subrange(
        end as int,
        stop as int,
    )
}

/// The widened write is aligned and changes the file as the write does.
pub proof fn widened_is_aligned_and_same(data: Seq<u8>, off: nat, src: Seq<u8>)
    ensures
        block_aligned(data.len(), block_floor(off), widened(data, off, src).len()),
        spliced(data, block_floor(off), widened(data, off, src)) == spliced(data, off, src),
        block_floor(off) <= off,
        block_floor(off) + widened(data, off, src).len() == wide_stop(data.len(), off + src.len()),
{
    let start = block_floor(off);
    let end = off + src.len();
    let stop = wide_stop(data.len(), end);
    let edge = block_floor((end + BLOCK - 1) as nat);
    assert(start % BLOCK as nat == 0 && start <= off < start + BLOCK) by (nonlinear_arith)
        requires
            start == off / BLOCK as nat * BLOCK as nat,
    ;
    assert(edge % BLOCK as nat == 0 && end <= edge) by (nonlinear_arith)
        requires
            edge == (end + BLOCK - 1) as nat / BLOCK as nat * BLOCK as nat,
    ;
    assert(spliced(data, start, widened(data, off, src)) =~= spliced(data, off, src));
}

/// Splicing a run in pieces, each after the last, is splicing it whole.
pub proof fn spliced_in_pieces(data: Seq<u8>, at: nat, a: Seq<u8>, b: Seq<u8>)
    ensures
        spliced(spliced(data, at, a), at + a.len(), b) == spliced(data, at, a + b),
{
    assert(spliced(spliced(data, at, a), at + a.len(), b) =~= spliced(data, at, a + b));
}

/// Cutting a file inside a block is cutting it at the block's start and
/// writing the kept part of the block back.
pub proof fn cut_is_aligned_cut_and_write(data: Seq<u8>, len: nat)
    requires
        len < data.len(),
    ensures
        block_floor(len) <= len,
        spliced(resized(data, block_floor(len)), block_floor(len), data.subrange(block_floor(len) as int, len as int))
            == resized(data, len),
{
    let floor = block_floor(len);
    assert(floor <= len) by (nonlinear_arith)
        requires
            floor == len / BLOCK as nat * BLOCK as nat,
    ;
    assert(spliced(resized(data, floor), floor, data.subrange(floor as int, len as int)) =~= resized(data, len));
}

} // verus!
