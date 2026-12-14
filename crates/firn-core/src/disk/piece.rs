//! where a read's bytes are, apart from reading them

use super::{Disk, IoError};
#[cfg(verus_keep_ghost)]
use crate::model::zeros;
use vstd::prelude::*;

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

/// one device read per piece
pub fn fetch<D: Disk>(disk: &D, pieces: &[Piece]) -> (data: Result<Vec<u8>, IoError>)
    requires
        fits(pieces@, disk.model().body.len()),
        gathered(pieces@, disk.model().body).len() <= usize::MAX,
    ensures
        data matches Ok(data) ==> data@ == gathered(pieces@, disk.model().body),
{
    let ghost body = disk.model().body;
    let mut out: Vec<u8> = Vec::new();
    let mut i = 0;
    while i < pieces.len()
        invariant
            i <= pieces@.len(),
            body == disk.model().body,
            fits(pieces@, body.len()),
            gathered(pieces@, body).len() <= usize::MAX,
            out@ == gathered(pieces@.subrange(0, i as int), body),
        decreases pieces@.len() - i,
    {
        let piece = pieces[i];
        proof {
            let (done, more) = (pieces@.subrange(0, i as int), pieces@.subrange(0, i + 1));
            assert(more =~= done.push(piece));
            gathered_push(done, piece, body);
            gathered_grows(pieces@, body, i + 1);
            assert(pieces@[i as int].within(body.len()));
        }
        let ghost before = out@;
        match piece.at {
            Some(at) => {
                let mut got = disk.read(at, piece.len as usize)?;
                out.append(&mut got);
            },
            None => {
                out.resize(out.len() + piece.len as usize, 0);
                assert(out@ =~= before + zeros(piece.len as nat));
            },
        }
        i += 1;
    }
    assert(pieces@.subrange(0, i as int) =~= pieces@);
    Ok(out)
}

} // verus!
