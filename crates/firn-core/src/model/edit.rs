//! The edits: every way one tree changes, and what each does or why it
//! fails.

#[cfg(verus_keep_ghost)]
use super::privilege::*;
use super::state::*;
use vstd::prelude::*;

verus! {

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Error {
    NotFound,
    Exists,
    NotDir,
    IsDir,
    NotEmpty,
    Invalid,
    TooBig,
    ReadOnly,
    Busy,
    NoXattr,
    /// The file lends an identity the caller may not keep.
    Privileged,
}

/// A change to one tree. `N` is how names are held and `D` how written data is: bytes in the
/// model, a device extent once stored.
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum Edit<N, D> {
    Create { at: Link<N>, ino: Ino, dir: bool, meta: Meta },
    Unlink { at: Link<N>, time: u64 },
    Rename { from: Link<N>, to: Link<N>, time: u64 },
    /// Gives the file `ino` one more name.
    Link { ino: Ino, at: Link<N>, time: u64 },
    Write { ino: Ino, off: u64, data: D, time: u64 },
    Truncate { ino: Ino, len: u64, time: u64 },
    SetMeta { ino: Ino, meta: Meta },
    /// Sets the extended attribute `name` of `ino`, or removes it.
    SetXattr { ino: Ino, name: N, value: Option<N>, time: u64 },
    Reap { ino: Ino },
}

pub type SpecEdit = Edit<Seq<u8>, Seq<u8>>;

pub open spec fn valid_name(name: Seq<u8>) -> bool {
    0 < name.len() <= NAME_MAX
}

pub open spec fn dir_at(t: Tree, d: Ino) -> Result<(), Error> {
    if !t.contains_key(d) {
        Err(Error::NotFound)
    } else if !(t[d].body is Dir) {
        Err(Error::NotDir)
    } else {
        Ok(())
    }
}

/// A directory that may take new entries: the root, or one that still has a
/// name.
pub open spec fn linked_dir_at(t: Tree, d: Ino) -> Result<(), Error> {
    match dir_at(t, d) {
        Err(e) => Err(e),
        Ok(()) => if d != ROOT && t[d].orphan() {
            Err(Error::NotFound)
        } else {
            Ok(())
        },
    }
}

pub open spec fn file_at(t: Tree, i: Ino) -> Result<(), Error> {
    if !t.contains_key(i) {
        Err(Error::NotFound)
    } else if !(t[i].body is File) {
        Err(Error::IsDir)
    } else {
        Ok(())
    }
}

/// A change to `[off, off + len)` of a file of `size` bytes replaces whole
/// blocks: it starts on a block boundary and ends on one or at or past the
/// end of the file. So no stored block is ever partly overwritten, and the
/// tree never needs old data to apply a change. Callers align by reading
/// the edges first.
pub open spec fn block_aligned(size: nat, off: nat, len: nat) -> bool {
    off % BLOCK as nat == 0 && ((off + len) % BLOCK as nat == 0 || off + len >= size)
}

pub open spec fn zeros(n: nat) -> Seq<u8> {
    Seq::new(n, |i: int| 0u8)
}

pub open spec fn resized(data: Seq<u8>, len: nat) -> Seq<u8> {
    if len <= data.len() {
        data.subrange(0, len as int)
    } else {
        data + zeros((len - data.len()) as nat)
    }
}

pub open spec fn spliced(data: Seq<u8>, off: nat, src: Seq<u8>) -> Seq<u8> {
    let end = off + src.len();
    let tail = if end < data.len() {
        data.subrange(end as int, data.len() as int)
    } else {
        Seq::empty()
    };
    resized(data, off) + src + tail
}

/// The node as a change at `time` leaves it. Its content is as it was.
pub open spec fn changed(n: Node, time: u64, by: Vol) -> Node {
    Node { meta: Meta { ctime: time, ..n.meta }, owner: by, ..n }
}

/// The node as a change to its content at `time` leaves it.
pub open spec fn modified(n: Node, time: u64, by: Vol) -> Node {
    Node { meta: Meta { mtime: time, ctime: time, ..n.meta }, owner: by, ..n }
}

pub open spec fn with_names(n: Node, names: Map<Seq<u8>, Ino>, time: u64, by: Vol) -> Node {
    Node { body: Body::Dir(names), ..modified(n, time, by) }
}

pub open spec fn linked(n: Node, at: Entry, time: u64, by: Vol) -> Node {
    Node { links: n.links.insert(at), ..changed(n, time, by) }
}

pub open spec fn unlinked(n: Node, at: Entry, time: u64, by: Vol) -> Node {
    Node { links: n.links.remove(at), ..changed(n, time, by) }
}

pub open spec fn with_data(n: Node, data: Seq<u8>, time: u64, by: Vol) -> Node {
    Node { body: Body::File(data), ..modified(n, time, by) }
}

pub open spec fn fresh(at: Entry, dir: bool, meta: Meta, by: Vol) -> Node {
    Node {
        meta: born(meta, dir),
        owner: by,
        links: set![at],
        xattrs: Map::empty(),
        body: if dir {
            Body::Dir(Map::empty())
        } else {
            Body::File(Seq::empty())
        },
    }
}

pub open spec fn create(t: Tree, by: Vol, at: Entry, ino: Ino, dir: bool, meta: Meta) -> Result<
    Tree,
    Error,
> {
    if !valid_name(at.name) {
        Err(Error::Invalid)
    } else if let Err(e) = linked_dir_at(t, at.dir) {
        Err(e)
    } else if has_entry(t, at) {
        Err(Error::Exists)
    } else if t.contains_key(ino) {
        Err(Error::Invalid)
    } else {
        let parent = with_names(t[at.dir], t[at.dir].names().insert(at.name, ino), meta.ctime, by);
        Ok(t.insert(at.dir, parent).insert(ino, fresh(at, dir, meta, by)))
    }
}

/// Removes the name only. A node left with no name stays as an orphan
/// until `reap`, so open handles keep working.
pub open spec fn unlink(t: Tree, by: Vol, at: Entry, time: u64) -> Result<Tree, Error> {
    if let Err(e) = dir_at(t, at.dir) {
        Err(e)
    } else if !has_entry(t, at) {
        Err(Error::NotFound)
    } else {
        let child = target(t, at);
        if !t[child].names().dom().is_empty() {
            Err(Error::NotEmpty)
        } else {
            let parent = with_names(t[at.dir], t[at.dir].names().remove(at.name), time, by);
            let t = t.insert(at.dir, parent);
            Ok(t.insert(child, unlinked(t[child], at, time, by)))
        }
    }
}

/// Whether `ino` is `top` or lies below it, climbing at most `fuel` links.
pub open spec fn under(t: Tree, top: Ino, ino: Ino, fuel: nat) -> bool
    decreases fuel,
{
    ino == top || (fuel > 0 && parent(t, ino) is Some && under(t, top, parent(t, ino).unwrap(), (fuel - 1) as nat))
}

/// Whether `ino` is `top` or lies anywhere below it.
pub open spec fn descends(t: Tree, top: Ino, ino: Ino) -> bool {
    exists|fuel: nat| under(t, top, ino, fuel)
}

/// A directory cannot move into itself or anything below it. A file may
/// replace a file and a directory an empty directory; the replaced node
/// loses that name. Two names of one file are left as they are.
pub open spec fn rename(t: Tree, by: Vol, from: Entry, to: Entry, time: u64) -> Result<Tree, Error> {
    if !valid_name(to.name) {
        Err(Error::Invalid)
    } else if let Err(e) = dir_at(t, from.dir) {
        Err(e)
    } else if !has_entry(t, from) {
        Err(Error::NotFound)
    } else if let Err(e) = linked_dir_at(t, to.dir) {
        Err(e)
    } else if from == to || (has_entry(t, to) && target(t, to) == target(t, from)) {
        Ok(t)
    } else {
        let moved = target(t, from);
        if t[moved].body is Dir && descends(t, moved, to.dir) {
            Err(Error::Invalid)
        } else if has_entry(t, to) && t[target(t, to)].body is Dir != t[moved].body is Dir {
            Err(
                if t[moved].body is Dir {
                    Error::NotDir
                } else {
                    Error::IsDir
                },
            )
        } else if has_entry(t, to) && !t[target(t, to)].names().dom().is_empty() {
            Err(Error::NotEmpty)
        } else {
            let t = if has_entry(t, to) {
                t.insert(target(t, to), unlinked(t[target(t, to)], to, time, by))
            } else {
                t
            };
            let t = t.insert(from.dir, with_names(t[from.dir], t[from.dir].names().remove(from.name), time, by));
            let t = t.insert(to.dir, with_names(t[to.dir], t[to.dir].names().insert(to.name, moved), time, by));
            Ok(t.insert(moved, linked(unlinked(t[moved], from, time, by), to, time, by)))
        }
    }
}

/// One more name for a file that has one. A directory keeps to one name,
/// and an orphan stays one.
pub open spec fn link(t: Tree, by: Vol, ino: Ino, at: Entry, time: u64) -> Result<Tree, Error> {
    if !valid_name(at.name) {
        Err(Error::Invalid)
    } else if let Err(e) = linked_dir_at(t, at.dir) {
        Err(e)
    } else if has_entry(t, at) {
        Err(Error::Exists)
    } else if !t.contains_key(ino) || t[ino].orphan() {
        Err(Error::NotFound)
    } else if t[ino].body is Dir {
        Err(Error::IsDir)
    } else {
        let parent = with_names(t[at.dir], t[at.dir].names().insert(at.name, ino), time, by);
        Ok(t.insert(at.dir, parent).insert(ino, linked(t[ino], at, time, by)))
    }
}

pub open spec fn write(t: Tree, by: Vol, ino: Ino, off: u64, data: Seq<u8>, time: u64) -> Result<
    Tree,
    Error,
> {
    if let Err(e) = file_at(t, ino) {
        Err(e)
    } else if off + data.len() > FILE_MAX {
        Err(Error::TooBig)
    } else if !block_aligned(t[ino].data().len(), off as nat, data.len()) {
        Err(Error::Invalid)
    } else {
        Ok(t.insert(ino, with_data(t[ino], spliced(t[ino].data(), off as nat, data), time, by)))
    }
}

pub open spec fn truncate(t: Tree, by: Vol, ino: Ino, len: u64, time: u64) -> Result<Tree, Error> {
    if let Err(e) = file_at(t, ino) {
        Err(e)
    } else if len > FILE_MAX {
        Err(Error::TooBig)
    } else if len % BLOCK != 0 && len < t[ino].data().len() {
        Err(Error::Invalid)
    } else {
        Ok(t.insert(ino, with_data(t[ino], resized(t[ino].data(), len as nat), time, by)))
    }
}

pub open spec fn set_meta(t: Tree, by: Vol, ino: Ino, meta: Meta) -> Result<Tree, Error> {
    if !t.contains_key(ino) {
        Err(Error::NotFound)
    } else {
        Ok(t.insert(ino, Node { meta: reset(t[ino].meta, meta), owner: by, ..t[ino] }))
    }
}

pub open spec fn set_xattr(t: Tree, by: Vol, ino: Ino, name: Seq<u8>, value: Option<Seq<u8>>, time: u64) -> Result<
    Tree,
    Error,
> {
    if !t.contains_key(ino) {
        Err(Error::NotFound)
    } else if !valid_name(name) {
        Err(Error::Invalid)
    } else {
        match value {
            Some(value) => if value.len() > XATTR_MAX {
                Err(Error::TooBig)
            } else {
                Ok(t.insert(ino, Node { xattrs: t[ino].xattrs.insert(name, value), ..changed(t[ino], time, by) }))
            },
            None => if !t[ino].xattrs.contains_key(name) {
                Err(Error::NoXattr)
            } else {
                Ok(t.insert(ino, Node { xattrs: t[ino].xattrs.remove(name), ..changed(t[ino], time, by) }))
            },
        }
    }
}

pub open spec fn reap(t: Tree, ino: Ino) -> Result<Tree, Error> {
    if !t.contains_key(ino) {
        Err(Error::NotFound)
    } else if ino == ROOT || !t[ino].orphan() {
        Err(Error::Invalid)
    } else if !t[ino].names().dom().is_empty() {
        Err(Error::NotEmpty)
    } else {
        Ok(t.remove(ino))
    }
}

/// What `e` does to a tree, made by volume `by`. Every node it touches
/// becomes `by`'s.
pub open spec fn edit(t: Tree, by: Vol, e: SpecEdit) -> Result<Tree, Error> {
    match e {
        Edit::Create { at, ino, dir, meta } => create(t, by, at, ino, dir, meta),
        Edit::Unlink { at, time } => unlink(t, by, at, time),
        Edit::Rename { from, to, time } => rename(t, by, from, to, time),
        Edit::Link { ino, at, time } => link(t, by, ino, at, time),
        Edit::Write { ino, off, data, time } => write(t, by, ino, off, data, time),
        Edit::Truncate { ino, len, time } => truncate(t, by, ino, len, time),
        Edit::SetMeta { ino, meta } => set_meta(t, by, ino, meta),
        Edit::SetXattr { ino, name, value, time } => set_xattr(t, by, ino, name, value, time),
        Edit::Reap { ino } => reap(t, ino),
    }
}

} // verus!
