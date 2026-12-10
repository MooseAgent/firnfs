//! Many trees on one device. A volume is a tree; a fork is a new volume
//! that starts as a copy of a sealed one.

use super::edit::Edit;
#[cfg(verus_keep_ghost)]
use super::edit::{edit, Error};
#[cfg(verus_keep_ghost)]
use super::state::{bare, SCRATCH};
use super::state::{Tree, Vol};
use vstd::prelude::*;

verus! {

pub ghost struct Volume {
    pub tree: Tree,
    /// A sealed volume never changes again. Only a sealed volume can be
    /// forked.
    pub sealed: bool,
    /// The volume this one was forked from.
    pub parent: Vol,
}

pub type Space = Map<Vol, Volume>;

#[derive(Clone, PartialEq, Eq, Debug)]
pub enum Op<N, D> {
    Edit { vol: Vol, edit: Edit<N, D> },
    Fork { from: Vol, to: Vol },
    Seal { vol: Vol },
    Drop { vol: Vol },
}

pub type SpecOp = Op<Seq<u8>, Seq<u8>>;

pub open spec fn init() -> Space {
    Map::empty().insert(SCRATCH, Volume { tree: bare(), sealed: true, parent: SCRATCH })
}

/// The tree of a volume that exists.
pub open spec fn tree_of(s: Space, vol: Vol) -> Result<Tree, Error> {
    if s.contains_key(vol) {
        Ok(s[vol].tree)
    } else {
        Err(Error::NotFound)
    }
}

/// `s` with the tree of `vol` replaced.
pub open spec fn with_tree(s: Space, vol: Vol, tree: Tree) -> Space {
    s.insert(vol, Volume { tree, ..s[vol] })
}

/// A volume that exists and is not sealed, or why it cannot change.
pub open spec fn open_at(s: Space, vol: Vol) -> Result<(), Error> {
    if !s.contains_key(vol) {
        Err(Error::NotFound)
    } else if s[vol].sealed {
        Err(Error::ReadOnly)
    } else {
        Ok(())
    }
}

pub open spec fn has_fork(s: Space, vol: Vol) -> bool {
    exists|kid: Vol| #[trigger] s.contains_key(kid) && kid != vol && s[kid].parent == vol
}

pub open spec fn edit_in(s: Space, vol: Vol, e: super::edit::SpecEdit) -> Result<Space, Error> {
    if let Err(e) = open_at(s, vol) {
        Err(e)
    } else {
        match edit(s[vol].tree, vol, e) {
            Ok(tree) => Ok(with_tree(s, vol, tree)),
            Err(e) => Err(e),
        }
    }
}

/// A new volume takes a name above its parent's, so every line of
/// descent runs down to `SCRATCH`.
pub open spec fn fork(s: Space, from: Vol, to: Vol) -> Result<Space, Error> {
    if !s.contains_key(from) {
        Err(Error::NotFound)
    } else if !s[from].sealed || to <= from {
        Err(Error::Invalid)
    } else if s.contains_key(to) {
        Err(Error::Exists)
    } else {
        Ok(s.insert(to, Volume { tree: s[from].tree, sealed: false, parent: from }))
    }
}

pub open spec fn seal(s: Space, vol: Vol) -> Result<Space, Error> {
    if !s.contains_key(vol) {
        Err(Error::NotFound)
    } else {
        Ok(s.insert(vol, Volume { sealed: true, ..s[vol] }))
    }
}

/// A volume goes only after its forks, so what a fork inherited always
/// has its owner to read from.
pub open spec fn drop(s: Space, vol: Vol) -> Result<Space, Error> {
    if !s.contains_key(vol) {
        Err(Error::NotFound)
    } else if vol == SCRATCH {
        Err(Error::Invalid)
    } else if has_fork(s, vol) {
        Err(Error::Busy)
    } else {
        Ok(s.remove(vol))
    }
}

pub open spec fn apply(s: Space, op: SpecOp) -> Result<Space, Error> {
    match op {
        Op::Edit { vol, edit } => edit_in(s, vol, edit),
        Op::Fork { from, to } => fork(s, from, to),
        Op::Seal { vol } => seal(s, vol),
        Op::Drop { vol } => drop(s, vol),
    }
}

} // verus!
