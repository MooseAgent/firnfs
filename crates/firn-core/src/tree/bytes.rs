#[cfg(verus_keep_ghost)]
use crate::model::{resized, spliced};
use vstd::prelude::*;
use vstd::slice::slice_subrange;

verus! {

pub fn resize(data: &mut Vec<u8>, len: usize)
    ensures
        final(data)@ == resized(old(data)@, len as nat),
{
    let ghost before = data@;
    data.resize(len, 0);
    assert(data@ =~= resized(before, len as nat));
}

pub fn splice(data: &mut Vec<u8>, off: usize, src: &[u8])
    requires
        off + src.len() <= usize::MAX,
    ensures
        final(data)@ == spliced(old(data)@, off as nat, src@),
{
    let ghost before = data@;
    if off > data.len() {
        resize(data, off);
    }
    let ghost padded = data@;
    let overlap = if src.len() < data.len() - off {
        src.len()
    } else {
        data.len() - off
    };
    let mut i = 0;
    while i < overlap
        invariant
            i <= overlap <= src.len(),
            off + overlap <= data.len() == padded.len(),
            forall|j: int|
                #![trigger data@[j]]
                0 <= j < off || off + i <= j < data.len() ==> data@[j] == padded[j],
            forall|j: int| 0 <= j < i ==> data@[off + j] == src@[j],
        decreases overlap - i,
    {
        data.set(off + i, src[i]);
        i += 1;
    }
    data.extend_from_slice(slice_subrange(src, overlap, src.len()));
    assert(data@ =~= spliced(before, off as nat, src@));
}

} // verus!
