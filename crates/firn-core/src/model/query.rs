//! What can be asked of a tree without changing it.

#[cfg(verus_keep_ghost)]
use super::{edit::*, state::*};
use vstd::prelude::*;

verus! {

pub open spec fn lookup(t: Tree, at: Entry) -> Result<Ino, Error> {
    if let Err(e) = dir_at(t, at.dir) {
        Err(e)
    } else if !has_entry(t, at) {
        Err(Error::NotFound)
    } else {
        Ok(target(t, at))
    }
}

/// Up to `len` bytes at `off`, fewer at the end of the file.
pub open spec fn read(t: Tree, ino: Ino, off: nat, len: nat) -> Result<Seq<u8>, Error> {
    if let Err(e) = file_at(t, ino) {
        Err(e)
    } else {
        let data = t[ino].data();
        let start = if off < data.len() {
            off
        } else {
            data.len()
        };
        let end = if start + len < data.len() {
            start + len
        } else {
            data.len()
        };
        Ok(data.subrange(start as int, end as int))
    }
}

} // verus!
