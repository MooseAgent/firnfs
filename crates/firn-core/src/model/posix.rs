//! any-offset write as aligned write of wider range

#[cfg(verus_keep_ghost)]
use super::edit::*;
#[cfg(verus_keep_ghost)]
use super::space::*;
#[cfg(verus_keep_ghost)]
use super::state::*;
use vstd::prelude::*;

verus! {

/// `write` without alignment rule
pub open spec fn pwrite(t: Tree, by: Vol, ino: Ino, off: u64, data: Seq<u8>, time: u64) -> Result<Tree, Error> {
    if let Err(e) = file_at(t, ino) {
        Err(e)
    } else if off + data.len() > FILE_MAX {
        Err(Error::TooBig)
    } else {
        Ok(t.insert(ino, with_data(t[ino], spliced(t[ino].data(), off as nat, data), time, by)))
    }
}

pub open spec fn pwrite_in(s: Space, vol: Vol, ino: Ino, off: u64, data: Seq<u8>, time: u64) -> Result<
    Space,
    Error,
> {
    if let Err(e) = open_at(s, vol) {
        Err(e)
    } else {
        match pwrite(s[vol].tree, vol, ino, off, data, time) {
            Ok(tree) => Ok(with_tree(s, vol, tree)),
            Err(e) => Err(e),
        }
    }
}

pub open spec fn block_floor(n: nat) -> nat {
    (n / BLOCK as nat * BLOCK as nat) as nat
}

/// next block edge, capped at file end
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

/// old head of block, src, old tail of block
pub open spec fn widened(data: Seq<u8>, off: nat, src: Seq<u8>) -> Seq<u8> {
    let end = off + src.len();
    let stop = wide_stop(data.len(), end);
    resized(data, off).subrange(block_floor(off) as int, off as int) + src + resized(data, stop).subrange(
        end as int,
        stop as int,
    )
}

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

pub proof fn spliced_in_pieces(data: Seq<u8>, at: nat, a: Seq<u8>, b: Seq<u8>)
    ensures
        spliced(spliced(data, at, a), at + a.len(), b) == spliced(data, at, a + b),
{
    assert(spliced(spliced(data, at, a), at + a.len(), b) =~= spliced(data, at, a + b));
}

} // verus!
