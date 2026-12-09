use super::frame::*;
#[cfg(verus_keep_ghost)]
use crate::model::SpecOp;
use crate::model::{Link, Meta, Op};
use vstd::prelude::*;

verus! {

pub const CREATE_FILE: u8 = 1;

pub const CREATE_DIR: u8 = 2;

pub const UNLINK: u8 = 3;

pub const RENAME: u8 = 4;

pub const WRITE: u8 = 5;

pub const TRUNCATE: u8 = 6;

pub const SET_META: u8 = 7;

pub const REAP: u8 = 8;

pub open spec fn stamp(mtime: u64) -> Meta {
    Meta { mode: 0, uid: 0, gid: 0, mtime }
}

pub open spec fn to_frame(op: SpecOp) -> SpecFrame {
    let none = Seq::<u8>::empty();
    match op {
        Op::Create { at, ino, dir, meta } => Frame {
            tag: if dir {
                CREATE_DIR
            } else {
                CREATE_FILE
            },
            a: at.dir,
            b: ino,
            meta,
            s: at.name,
            t: none,
        },
        Op::Unlink { at } => Frame { tag: UNLINK, a: at.dir, b: 0, meta: stamp(0), s: at.name, t: none },
        Op::Rename { from, to } => Frame {
            tag: RENAME,
            a: from.dir,
            b: to.dir,
            meta: stamp(0),
            s: from.name,
            t: to.name,
        },
        Op::Write { ino, off, data, mtime } => Frame {
            tag: WRITE,
            a: ino,
            b: off,
            meta: stamp(mtime),
            s: data,
            t: none,
        },
        Op::Truncate { ino, len, mtime } => Frame {
            tag: TRUNCATE,
            a: ino,
            b: len,
            meta: stamp(mtime),
            s: none,
            t: none,
        },
        Op::SetMeta { ino, meta } => Frame { tag: SET_META, a: ino, b: 0, meta, s: none, t: none },
        Op::Reap { ino } => Frame { tag: REAP, a: ino, b: 0, meta: stamp(0), s: none, t: none },
    }
}

pub open spec fn of_frame(f: SpecFrame) -> Option<SpecOp> {
    let at = Link { dir: f.a, name: f.s };
    if f.tag == CREATE_FILE || f.tag == CREATE_DIR {
        Some(Op::Create { at, ino: f.b, dir: f.tag == CREATE_DIR, meta: f.meta })
    } else if f.tag == UNLINK {
        Some(Op::Unlink { at })
    } else if f.tag == RENAME {
        Some(Op::Rename { from: at, to: Link { dir: f.b, name: f.t } })
    } else if f.tag == WRITE {
        Some(Op::Write { ino: f.a, off: f.b, data: f.s, mtime: f.meta.mtime })
    } else if f.tag == TRUNCATE {
        Some(Op::Truncate { ino: f.a, len: f.b, mtime: f.meta.mtime })
    } else if f.tag == SET_META {
        Some(Op::SetMeta { ino: f.a, meta: f.meta })
    } else if f.tag == REAP {
        Some(Op::Reap { ino: f.a })
    } else {
        None
    }
}

pub open spec fn enc_op(op: SpecOp) -> Seq<u8> {
    enc_frame(to_frame(op))
}

/// The operation at the front of `b` and its encoded length.
pub open spec fn dec_op(b: Seq<u8>) -> Option<(SpecOp, int)> {
    match dec_frame(b) {
        Some((f, len)) => match of_frame(f) {
            Some(op) => Some((op, len)),
            None => None,
        },
        None => None,
    }
}

pub open spec fn encodable(op: SpecOp) -> bool {
    fits(to_frame(op))
}

pub proof fn dec_inverts_enc_op(op: SpecOp, rest: Seq<u8>)
    requires
        encodable(op),
    ensures
        dec_op(enc_op(op) + rest) == Some((op, enc_op(op).len() as int)),
        enc_op(op).len() >= FIXED,
{
    dec_inverts_enc(to_frame(op), rest);
    assert(of_frame(to_frame(op)) == Some(op));
}

pub fn put_op(out: &mut Vec<u8>, op: &Op<Vec<u8>>)
    ensures
        final(out)@ == old(out)@ + enc_op(op@),
{
    let none: &[u8] = &[];
    assert(none@ =~= Seq::<u8>::empty());
    let zero = Meta { mode: 0, uid: 0, gid: 0, mtime: 0 };
    let f = match op {
        Op::Create { at, ino, dir, meta } => Frame {
            tag: if *dir {
                CREATE_DIR
            } else {
                CREATE_FILE
            },
            a: at.dir,
            b: *ino,
            meta: *meta,
            s: at.name.as_slice(),
            t: none,
        },
        Op::Unlink { at } => Frame { tag: UNLINK, a: at.dir, b: 0, meta: zero, s: at.name.as_slice(), t: none },
        Op::Rename { from, to } => Frame {
            tag: RENAME,
            a: from.dir,
            b: to.dir,
            meta: zero,
            s: from.name.as_slice(),
            t: to.name.as_slice(),
        },
        Op::Write { ino, off, data, mtime } => Frame {
            tag: WRITE,
            a: *ino,
            b: *off,
            meta: Meta { mtime: *mtime, ..zero },
            s: data.as_slice(),
            t: none,
        },
        Op::Truncate { ino, len, mtime } => Frame {
            tag: TRUNCATE,
            a: *ino,
            b: *len,
            meta: Meta { mtime: *mtime, ..zero },
            s: none,
            t: none,
        },
        Op::SetMeta { ino, meta } => Frame { tag: SET_META, a: *ino, b: 0, meta: *meta, s: none, t: none },
        Op::Reap { ino } => Frame { tag: REAP, a: *ino, b: 0, meta: zero, s: none, t: none },
    };
    assert(f@ =~= to_frame(op@));
    put_frame(out, &f)
}

/// Encoded size, or `None` if it does not fit in `usize`.
pub fn op_len(op: &Op<Vec<u8>>) -> (len: Option<usize>)
    ensures
        len matches Some(len) ==> len == enc_op(op@).len(),
{
    let (s, t) = match op {
        Op::Create { at, .. } => (at.name.len(), 0),
        Op::Unlink { at } => (at.name.len(), 0),
        Op::Rename { from, to } => (from.name.len(), to.name.len()),
        Op::Write { data, .. } => (data.len(), 0),
        Op::Truncate { .. } => (0, 0),
        Op::SetMeta { .. } => (0, 0),
        Op::Reap { .. } => (0, 0),
    };
    proof {
        dec_inverts_enc(to_frame(op@), Seq::empty());
    }
    FIXED.checked_add(s)?.checked_add(t)
}

fn op_of(f: Frame<Vec<u8>>) -> (op: Option<Op<Vec<u8>>>)
    ensures
        match op {
            Some(op) => of_frame(f@) == Some(op@),
            None => of_frame(f@) is None,
        },
{
    let tag = f.tag;
    if tag == CREATE_FILE || tag == CREATE_DIR {
        Some(Op::Create { at: Link { dir: f.a, name: f.s }, ino: f.b, dir: tag == CREATE_DIR, meta: f.meta })
    } else if tag == UNLINK {
        Some(Op::Unlink { at: Link { dir: f.a, name: f.s } })
    } else if tag == RENAME {
        Some(Op::Rename { from: Link { dir: f.a, name: f.s }, to: Link { dir: f.b, name: f.t } })
    } else if tag == WRITE {
        Some(Op::Write { ino: f.a, off: f.b, data: f.s, mtime: f.meta.mtime })
    } else if tag == TRUNCATE {
        Some(Op::Truncate { ino: f.a, len: f.b, mtime: f.meta.mtime })
    } else if tag == SET_META {
        Some(Op::SetMeta { ino: f.a, meta: f.meta })
    } else if tag == REAP {
        Some(Op::Reap { ino: f.a })
    } else {
        None
    }
}

pub fn get_op(buf: &[u8], pos: usize) -> (got: Option<(Op<Vec<u8>>, usize)>)
    requires
        pos <= buf.len(),
    ensures
        match got {
            Some((op, next)) => pos < next <= buf.len() && dec_op(buf@.skip(pos as int)) == Some(
                (op@, next - pos),
            ),
            None => dec_op(buf@.skip(pos as int)) is None,
        },
{
    let (f, next) = get_frame(buf, pos)?;
    Some((op_of(f)?, next))
}

} // verus!
