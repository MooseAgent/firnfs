//! set-id rules: when mode changes, who may write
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

/// group bit lends only if group may run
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

pub open spec fn lends(s: Space, vol: Vol, ino: Ino) -> bool {
    s.contains_key(vol) && s[vol].tree.contains_key(ino) && set_id(s[vol].tree[ino].meta)
}

/// fsetid: caller may keep set-id bits
pub open spec fn pwrite_by(s: Space, vol: Vol, ino: Ino, off: u64, data: Seq<u8>, time: u64, fsetid: bool) -> Result<
    Space,
    Error,
> {
    if !fsetid && lends(s, vol, ino) {
        Err(Error::Privileged)
    } else {
        pwrite_in(s, vol, ino, off, data, time)
    }
}

pub open spec fn truncate_by(s: Space, vol: Vol, ino: Ino, len: u64, time: u64, fsetid: bool) -> Result<Space, Error> {
    if !fsetid && lends(s, vol, ino) {
        Err(Error::Privileged)
    } else {
        apply(s, Op::Edit { vol, edit: Edit::Truncate { ino, len, time } })
    }
}

pub open spec fn punch_by(s: Space, vol: Vol, ino: Ino, off: u64, len: u64, time: u64, fsetid: bool) -> Result<Space, Error> {
    if !fsetid && lends(s, vol, ino) {
        Err(Error::Privileged)
    } else {
        apply(s, Op::Edit { vol, edit: Edit::Punch { ino, off, len, time } })
    }
}

pub open spec fn reserve_by(s: Space, vol: Vol, ino: Ino, off: u64, len: u64, time: u64, fsetid: bool) -> Result<Space, Error> {
    if !fsetid && lends(s, vol, ino) {
        Err(Error::Privileged)
    } else {
        apply(s, Op::Edit { vol, edit: Edit::Reserve { ino, off, len, time } })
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

pub proof fn only_writes_rewrite(t: Tree, by: Vol, e: SpecEdit, i: Ino)
    requires
        edit(t, by, e) matches Ok(u) && t.contains_key(i) && u.contains_key(i) && t[i].body is File && u[i].data()
            != t[i].data(),
    ensures
        match e {
            Edit::Write { ino, .. } => ino == i,
            Edit::Truncate { ino, .. } => ino == i,
            Edit::Punch { ino, .. } => ino == i,
            Edit::Reserve { ino, .. } => ino == i,
            _ => false,
        },
{
}

pub proof fn new_owner_is_plain(t: Tree, by: Vol, ino: Ino, meta: Meta)
    requires
        set_meta(t, by, ino, meta) matches Ok(u) && (meta.uid != t[ino].meta.uid || meta.gid != t[ino].meta.gid),
    ensures
        !set_id(set_meta(t, by, ino, meta).unwrap()[ino].meta),
{
    plain_is_plain(meta.mode);
    assert(S_IFDIR != S_IFREG);
}

pub proof fn born_plain(meta: Meta)
    ensures
        !set_id(born(meta, false)),
{
    plain_is_plain(meta.mode);
}

pub proof fn set_id_bytes_are_kept(s: Space, vol: Vol, ino: Ino, off: u64, data: Seq<u8>, len: u64, time: u64)
    requires
        lends(s, vol, ino),
    ensures
        pwrite_by(s, vol, ino, off, data, time, false) is Err,
        truncate_by(s, vol, ino, len, time, false) is Err,
        punch_by(s, vol, ino, off, len, time, false) is Err,
        reserve_by(s, vol, ino, off, len, time, false) is Err,
{
}

} // verus!
