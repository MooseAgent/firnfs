//! The identity a file lends to whoever runs it, and what may change
//! under it.
//!
//! A set-id file runs with its owner's or its group's identity. That is a
//! statement by the owner about these bytes, so it must not outlive a
//! change to either that the owner did not make. The rules:
//!
//! - Only `SetMeta` changes a node's mode, owner or group.
//! - A new owner or group takes the set-id bits away.
//! - A new file has none, whatever mode it was created with: it has no
//!   bytes yet to vouch for.
//! - A caller who may not keep set-id bits cannot change the bytes of a
//!   file that has them. The change is refused, not followed by a quiet
//!   loss of the bits.
//!
//! The last rule is why the mode a file was last reported with stays
//! true: no write changes it behind the back of whoever asked.
#[cfg(verus_keep_ghost)]
use super::edit::*;
#[cfg(verus_keep_ghost)]
use super::posix::*;
#[cfg(verus_keep_ghost)]
use super::space::*;
use super::state::*;
use vstd::prelude::*;

verus! {

pub const S_IFMT: u32 = 0o170000;

pub const S_IFDIR: u32 = 0o040000;

pub const S_IFREG: u32 = 0o100000;

pub const S_ISUID: u32 = 0o4000;

pub const S_ISGID: u32 = 0o2000;

pub const S_IXGRP: u32 = 0o010;

/// `mode` without the bits that lend an identity. The group bit lends one
/// only to a file the group may run.
pub closed spec fn plain_spec(mode: u32) -> u32 {
    if mode & S_IXGRP != 0 {
        mode & !(S_ISUID | S_ISGID)
    } else {
        mode & !S_ISUID
    }
}

#[verifier::when_used_as_spec(plain_spec)]
pub fn plain(mode: u32) -> (bare: u32)
    ensures
        bare == plain_spec(mode),
{
    if mode & S_IXGRP != 0 {
        mode & !(S_ISUID | S_ISGID)
    } else {
        mode & !S_ISUID
    }
}

/// Whether a node with `meta` lends an identity to whoever runs it.
pub closed spec fn set_id_spec(meta: Meta) -> bool {
    meta.mode & S_IFMT == S_IFREG && plain(meta.mode) != meta.mode
}

#[verifier::when_used_as_spec(set_id_spec)]
pub fn set_id(meta: Meta) -> (yes: bool)
    ensures
        yes == set_id_spec(meta),
{
    meta.mode & S_IFMT == S_IFREG && plain(meta.mode) != meta.mode
}

/// The metadata a node created with `meta` starts with.
pub closed spec fn born_spec(meta: Meta, dir: bool) -> Meta {
    if dir {
        meta
    } else {
        Meta { mode: plain(meta.mode), ..meta }
    }
}

#[verifier::when_used_as_spec(born_spec)]
pub fn born(meta: Meta, dir: bool) -> (starts: Meta)
    ensures
        starts == born_spec(meta, dir),
{
    if dir {
        meta
    } else {
        Meta { mode: plain(meta.mode), ..meta }
    }
}

/// The metadata a node with `was` has once it is set to `to`.
pub closed spec fn reset_spec(was: Meta, to: Meta) -> Meta {
    if to.mode & S_IFMT != S_IFDIR && (to.uid != was.uid || to.gid != was.gid) {
        Meta { mode: plain(to.mode), ..to }
    } else {
        to
    }
}

#[verifier::when_used_as_spec(reset_spec)]
pub fn reset(was: Meta, to: Meta) -> (now: Meta)
    ensures
        now == reset_spec(was, to),
{
    if to.mode & S_IFMT != S_IFDIR && (to.uid != was.uid || to.gid != was.gid) {
        Meta { mode: plain(to.mode), ..to }
    } else {
        to
    }
}

/// Whether `ino` of volume `vol` is a file that lends an identity.
pub open spec fn lends(s: Space, vol: Vol, ino: Ino) -> bool {
    s.contains_key(vol) && s[vol].tree.contains_key(ino) && set_id(s[vol].tree[ino].meta)
}

/// `pwrite` as asked for by a caller who may keep set-id bits (`fsetid`)
/// or may not.
pub open spec fn pwrite_by(s: Space, vol: Vol, ino: Ino, off: u64, data: Seq<u8>, mtime: u64, fsetid: bool) -> Result<
    Space,
    Error,
> {
    if !fsetid && lends(s, vol, ino) {
        Err(Error::Privileged)
    } else {
        pwrite_in(s, vol, ino, off, data, mtime)
    }
}

/// `ftruncate` as asked for by such a caller.
pub open spec fn ptruncate_by(s: Space, vol: Vol, ino: Ino, len: u64, mtime: u64, fsetid: bool) -> Result<Space, Error> {
    if !fsetid && lends(s, vol, ino) {
        Err(Error::Privileged)
    } else {
        ptruncate_in(s, vol, ino, len, mtime)
    }
}

pub proof fn plain_is_plain(mode: u32)
    ensures
        plain(plain(mode)) == plain(mode),
{
    assert((mode & !(0o4000u32 | 0o2000u32)) & 0o010u32 == mode & 0o010u32) by (bit_vector);
    assert((mode & !0o4000u32) & 0o010u32 == mode & 0o010u32) by (bit_vector);
    assert((mode & !(0o4000u32 | 0o2000u32)) & !(0o4000u32 | 0o2000u32) == mode & !(0o4000u32 | 0o2000u32))
        by (bit_vector);
    assert((mode & !0o4000u32) & !0o4000u32 == mode & !0o4000u32) by (bit_vector);
}

/// Only `SetMeta` changes a node's mode, owner or group.
pub proof fn only_set_meta_resets(t: Tree, by: Vol, e: SpecEdit, i: Ino)
    requires
        edit(t, by, e) matches Ok(u) && t.contains_key(i) && u.contains_key(i) && {
            let (was, now) = (t[i].meta, u[i].meta);
            was.mode != now.mode || was.uid != now.uid || was.gid != now.gid
        },
    ensures
        e matches Edit::SetMeta { ino, .. } && ino == i,
{
}

/// Only `Write` and `Truncate` change a file's bytes.
pub proof fn only_writes_rewrite(t: Tree, by: Vol, e: SpecEdit, i: Ino)
    requires
        edit(t, by, e) matches Ok(u) && t.contains_key(i) && u.contains_key(i) && t[i].body is File && u[i].data()
            != t[i].data(),
    ensures
        match e {
            Edit::Write { ino, .. } => ino == i,
            Edit::Truncate { ino, .. } => ino == i,
            _ => false,
        },
{
}

/// A new owner or group leaves a file with no identity to lend.
pub proof fn new_owner_is_plain(t: Tree, by: Vol, ino: Ino, meta: Meta)
    requires
        set_meta(t, by, ino, meta) matches Ok(u) && (meta.uid != t[ino].meta.uid || meta.gid != t[ino].meta.gid),
    ensures
        !set_id(set_meta(t, by, ino, meta).unwrap()[ino].meta),
{
    plain_is_plain(meta.mode);
    assert(S_IFDIR != S_IFREG);
}

/// A new file has no identity to lend.
pub proof fn born_plain(meta: Meta)
    ensures
        !set_id(born(meta, false)),
{
    plain_is_plain(meta.mode);
}

/// A caller who may not keep set-id bits changes no byte under them.
pub proof fn set_id_bytes_are_kept(s: Space, vol: Vol, ino: Ino, off: u64, data: Seq<u8>, len: u64, mtime: u64)
    requires
        lends(s, vol, ino),
    ensures
        pwrite_by(s, vol, ino, off, data, mtime, false) is Err,
        ptruncate_by(s, vol, ino, len, mtime, false) is Err,
{
}

} // verus!
