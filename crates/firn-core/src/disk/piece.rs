//! where a read's bytes are, apart from reading them

#[cfg(verus_keep_ghost)]
use super::put_in;
use super::{Disk, IoError};
#[cfg(verus_keep_ghost)]
use crate::model::zeros;
use crate::model::BLOCK;
use vstd::prelude::*;
use vstd::slice::slice_subrange;

verus! {

/// `at` None: zeros
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Piece {
    pub at: Option<u64>,
    pub len: u64,
}

impl Piece {
    pub open spec fn of(self, body: Seq<u8>) -> Seq<u8> {
        match self.at {
            Some(at) => body.subrange(at as int, at + self.len),
            None => zeros(self.len as nat),
        }
    }

    pub open spec fn holds(self, a: int) -> bool {
        self.at matches Some(at) && at <= a < at + self.len
    }

    pub open spec fn within(self, size: nat) -> bool {
        self.at matches Some(at) ==> at + self.len <= size
    }
}

/// where a read's bytes are
pub struct Found {
    pub pieces: Vec<Piece>,
    /// of each device block the pieces touch, in order
    pub sums: Vec<u32>,
}

/// why a read has no bytes
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Fault {
    Device,
    /// the block at this address is not what was written there
    Damaged(u64),
}

pub open spec fn gathered(pieces: Seq<Piece>, body: Seq<u8>) -> Seq<u8>
    decreases pieces.len(),
{
    if pieces.len() == 0 {
        Seq::empty()
    } else {
        gathered(pieces.drop_last(), body) + pieces.last().of(body)
    }
}

pub open spec fn fits(pieces: Seq<Piece>, size: nat) -> bool {
    forall|i: int| 0 <= i < pieces.len() ==> (#[trigger] pieces[i]).within(size)
}

/// pieces name device bytes in `allowed` only
pub open spec fn drawn_from(pieces: Seq<Piece>, allowed: spec_fn(int) -> bool) -> bool {
    forall|i: int, a: int| 0 <= i < pieces.len() && #[trigger] pieces[i].holds(a) ==> allowed(a)
}

pub proof fn gathered_push(pieces: Seq<Piece>, piece: Piece, body: Seq<u8>)
    ensures
        gathered(pieces.push(piece), body) == gathered(pieces, body) + piece.of(body),
{
    assert(pieces.push(piece).drop_last() =~= pieces);
}

/// bytes outside `allowed` do not matter
pub proof fn gathered_reads_drawn(pieces: Seq<Piece>, allowed: spec_fn(int) -> bool, a: Seq<u8>, b: Seq<u8>)
    requires
        drawn_from(pieces, allowed),
        fits(pieces, a.len()),
        a.len() == b.len(),
        forall|i: int| 0 <= i < a.len() && allowed(i) ==> a[i] == b[i],
    ensures
        gathered(pieces, a) == gathered(pieces, b),
    decreases pieces.len(),
{
    if pieces.len() > 0 {
        let (rest, last) = (pieces.drop_last(), pieces.last());
        assert forall|i: int, x: int| 0 <= i < rest.len() && #[trigger] rest[i].holds(x) implies allowed(x) by {
            assert(pieces[i].holds(x));
        }
        assert forall|i: int| 0 <= i < rest.len() implies (#[trigger] rest[i]).within(a.len()) by {
            assert(pieces[i].within(a.len()));
        }
        gathered_reads_drawn(rest, allowed, a, b);
        assert(last == pieces[pieces.len() - 1]);
        assert(last.within(a.len()));
        if let Some(at) = last.at {
            assert forall|j: int| 0 <= j < last.len implies #[trigger] last.of(a)[j] == last.of(b)[j] by {
                assert(pieces[pieces.len() - 1].holds(at + j));
            }
            assert(last.of(a) =~= last.of(b));
        }
    }
}

proof fn gathered_grows(pieces: Seq<Piece>, body: Seq<u8>, i: int)
    requires
        0 <= i <= pieces.len(),
    ensures
        gathered(pieces.subrange(0, i), body).len() <= gathered(pieces, body).len(),
    decreases pieces.len(),
{
    if i == pieces.len() {
        assert(pieces.subrange(0, i) =~= pieces);
    } else {
        gathered_grows(pieces.drop_last(), body, i);
        assert(pieces.drop_last().subrange(0, i) =~= pieces.subrange(0, i));
    }
}

/// `len` bytes of `out` from `at` become zeros
#[verifier::external_body]
fn blank(out: &mut [u8], at: usize, len: usize)
    requires
        at + len <= old(out)@.len(),
    ensures
        final(out)@.len() == old(out)@.len(),
        final(out)@ == put_in(old(out)@, at as int, zeros(len as nat)),
{
    out[at..at + len].fill(0);
}

/// bytes the pieces hold together
pub fn span(pieces: &[Piece], Ghost(body): Ghost<Seq<u8>>) -> (len: usize)
    requires
        fits(pieces@, body.len()),
        gathered(pieces@, body).len() <= usize::MAX,
    ensures
        len == gathered(pieces@, body).len(),
{
    let mut len: usize = 0;
    let mut i = 0;
    assert(pieces@.subrange(0, 0) =~= Seq::<Piece>::empty());
    while i < pieces.len()
        invariant
            i <= pieces@.len(),
            fits(pieces@, body.len()),
            gathered(pieces@, body).len() <= usize::MAX,
            len == gathered(pieces@.subrange(0, i as int), body).len(),
        decreases pieces@.len() - i,
    {
        proof {
            let (done, more) = (pieces@.subrange(0, i as int), pieces@.subrange(0, i + 1));
            assert(more =~= done.push(pieces@[i as int]));
            gathered_push(done, pieces@[i as int], body);
            gathered_grows(pieces@, body, i + 1);
            assert(pieces@[i as int].within(body.len()));
        }
        len += pieces[i].len as usize;
        i += 1;
    }
    assert(pieces@.subrange(0, i as int) =~= pieces@);
    len
}

/// `data` over `out` from `at`
#[verifier::external_body]
fn put(out: &mut [u8], at: usize, data: &[u8])
    requires
        at + data@.len() <= old(out)@.len(),
    ensures
        final(out)@.len() == old(out)@.len(),
        final(out)@ == put_in(old(out)@, at as int, data@),
{
    out[at..at + data.len()].copy_from_slice(data);
}

/// Some(k): the k-th block from `at` differs from its sum. a wrong
/// answer refuses a read, or lets damage by. it changes no byte
#[verifier::external_body]
fn damaged(blocks: &[u8], at: usize, len: usize, sums: &[u32], first: usize) -> (which: Option<usize>)
    requires
        at + len <= blocks@.len(),
{
    let expected = sums.get(first..).unwrap_or_default().iter().copied();
    let expected = expected.map(Some).chain(std::iter::repeat(None));
    super::sum::sums(&blocks[at..at + len]).zip(expected).position(|(sum, expected)| Some(sum) != expected)
}

fn checked(blocks: &[u8], at: usize, len: usize, from: u64, sums: &[u32], first: usize) -> (done: Result<(), Fault>)
    requires
        at + len <= blocks@.len(),
{
    match damaged(blocks, at, len, sums, first) {
        None => Ok(()),
        Some(k) => Err(Fault::Damaged(from.wrapping_add((k as u64).wrapping_mul(BLOCK)))),
    }
}

/// into the start of `out`, one device read per piece. how many bytes.
/// a block is read and checked whole, `out` past the end may change
pub fn fetch<D: Disk>(disk: &D, found: &Found, out: &mut [u8]) -> (len: Result<usize, Fault>)
    requires
        fits(found.pieces@, disk.model().body.len()),
        gathered(found.pieces@, disk.model().body).len() <= old(out)@.len() <= usize::MAX,
    ensures
        final(out)@.len() == old(out)@.len(),
        len matches Ok(len) ==> {
            let data = gathered(found.pieces@, disk.model().body);
            len == data.len() && final(out)@.take(len as int) == data
        },
{
    let ghost body = disk.model().body;
    let cap = disk.capacity();
    let (pieces, sums) = (found.pieces.as_slice(), found.sums.as_slice());
    let mut at: usize = 0;
    // sums used
    let mut seen: usize = 0;
    let mut i = 0;
    assert(out@.take(0) =~= gathered(pieces@.subrange(0, 0), body));
    while i < pieces.len()
        invariant
            i <= pieces@.len(),
            body == disk.model().body,
            cap == body.len(),
            fits(pieces@, body.len()),
            gathered(pieces@, body).len() <= out@.len() <= usize::MAX,
            out@.len() == old(out)@.len(),
            at <= out@.len(),
            out@.take(at as int) == gathered(pieces@.subrange(0, i as int), body),
        decreases pieces@.len() - i,
    {
        let piece = pieces[i];
        let ghost before = out@;
        proof {
            let (done, more) = (pieces@.subrange(0, i as int), pieces@.subrange(0, i + 1));
            assert(more =~= done.push(piece));
            gathered_push(done, piece, body);
            gathered_grows(pieces@, body, i + 1);
            assert(pieces@[i as int].within(body.len()));
            assert(piece.of(body).len() == piece.len);
        }
        let len = piece.len as usize;
        match piece.at {
            Some(addr) => {
                let lead = addr % BLOCK;
                let from = addr - lead;
                let count = (lead + piece.len) / BLOCK + if (lead + piece.len) % BLOCK == 0 {
                    0
                } else {
                    1
                };
                // data blocks are whole: this never refuses one
                if count > (cap - from) / BLOCK {
                    return Err(Fault::Device);
                }
                let whole = (count * BLOCK) as usize;
                if lead == 0 && whole <= out.len() - at {
                    if disk.read(from, whole, out, at).is_err() {
                        return Err(Fault::Device);
                    }
                    checked(out, at, whole, from, sums, seen)?;
                } else {
                    let Ok(blocks) = read_vec(disk, from, whole) else {
                        return Err(Fault::Device);
                    };
                    checked(blocks.as_slice(), 0, whole, from, sums, seen)?;
                    let part = slice_subrange(blocks.as_slice(), lead as usize, lead as usize + len);
                    assert(part@ =~= piece.of(body));
                    put(out, at, part);
                }
                seen = seen.saturating_add(count as usize);
            },
            None => blank(out, at, len),
        }
        assert(out@.take(at + len) =~= before.take(at as int) + piece.of(body));
        at += len;
        i += 1;
    }
    assert(pieces@.subrange(0, i as int) =~= pieces@);
    Ok(at)
}

pub fn read_vec<D: Disk>(disk: &D, off: u64, len: usize) -> (data: Result<Vec<u8>, IoError>)
    requires
        off + len <= disk.model().body.len(),
    ensures
        data matches Ok(data) ==> data@ == disk.model().body.subrange(off as int, off + len),
{
    let mut data: Vec<u8> = vec![0; len];
    disk.read(off, len, data.as_mut_slice(), 0)?;
    assert(data@ =~= disk.model().body.subrange(off as int, off + len));
    Ok(data)
}

} // verus!
