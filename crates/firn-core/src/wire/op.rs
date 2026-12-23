use super::frame::*;
use super::int::*;
use crate::disk::Extent;
#[cfg(verus_keep_ghost)]
use crate::model::Vol;
use crate::model::{Edit, Link, Meta, Op};
use crate::stored::{Placed, StoredOp};
#[cfg(verus_keep_ghost)]
use crate::stored::{SpecPlaced, SpecStoredEdit, SpecStoredOp};
use vstd::prelude::*;

verus! {

// up to 3: a whole `Meta` follows, see `whole`
pub const CREATE_FILE: u8 = 1;

pub const CREATE_DIR: u8 = 2;

pub const SET_META: u8 = 3;

pub const UNLINK: u8 = 4;

pub const RENAME: u8 = 5;

pub const WRITE: u8 = 6;

pub const TRUNCATE: u8 = 7;

pub const REAP: u8 = 8;

pub const FORK: u8 = 9;

pub const SEAL: u8 = 10;

pub const DROP: u8 = 11;

pub const LINK: u8 = 12;

pub const SET_XATTR: u8 = 13;

pub const DROP_XATTR: u8 = 14;

pub const PUNCH: u8 = 15;

pub const RESERVE: u8 = 16;

pub open spec fn enc_extent(at: Extent) -> Seq<u8> {
    le64(at.addr) + le64(at.len)
}

pub open spec fn dec_extent(b: Seq<u8>) -> Option<Extent> {
    if b.len() == 16 {
        Some(Extent { addr: u64_at(b, 0), len: u64_at(b, 8) })
    } else {
        None
    }
}

pub open spec fn enc_runs(runs: Seq<Extent>) -> Seq<u8>
    decreases runs.len(),
{
    if runs.len() == 0 {
        Seq::empty()
    } else {
        enc_runs(runs.drop_last()) + enc_extent(runs.last())
    }
}

pub open spec fn run_at(b: Seq<u8>, k: int) -> Extent {
    Extent { addr: u64_at(b, 16 * k), len: u64_at(b, 16 * k + 8) }
}

pub open spec fn dec_runs(b: Seq<u8>) -> Option<Seq<Extent>> {
    if b.len() % 16 == 0 {
        Some(Seq::new(b.len() / 16, |k: int| run_at(b, k)))
    } else {
        None
    }
}

proof fn dec_runs_inverts_enc(runs: Seq<Extent>)
    ensures
        dec_runs(enc_runs(runs)) == Some(runs),
        enc_runs(runs).len() == 16 * runs.len(),
    decreases runs.len(),
{
    if runs.len() > 0 {
        let (front, last) = (runs.drop_last(), runs.last());
        dec_runs_inverts_enc(front);
        dec_extent_inverts_enc(last);
        let (x, e) = (enc_runs(front), enc_extent(last));
        let b = enc_runs(runs);
        let got = dec_runs(b).unwrap();
        assert forall|k: int| 0 <= k < runs.len() implies got[k] == runs[k] by {
            if k < front.len() {
                assert(b.subrange(16 * k, 16 * k + 8) =~= x.subrange(16 * k, 16 * k + 8));
                assert(b.subrange(16 * k + 8, 16 * k + 16) =~= x.subrange(16 * k + 8, 16 * k + 16));
                assert(dec_runs(x).unwrap()[k] == front[k]);
            } else {
                assert(b.subrange(16 * k, 16 * k + 8) =~= e.subrange(0, 8));
                assert(b.subrange(16 * k + 8, 16 * k + 16) =~= e.subrange(8, 16));
            }
        }
        assert(got =~= runs);
    } else {
        assert(dec_runs(enc_runs(runs)).unwrap() =~= runs);
    }
}

pub open spec fn enc_sums(sums: Seq<u32>) -> Seq<u8>
    decreases sums.len(),
{
    if sums.len() == 0 {
        Seq::empty()
    } else {
        enc_sums(sums.drop_last()) + le32(sums.last())
    }
}

pub open spec fn dec_sums(b: Seq<u8>) -> Option<Seq<u32>> {
    if b.len() % 4 == 0 {
        Some(Seq::new(b.len() / 4, |k: int| u32_at(b, 4 * k)))
    } else {
        None
    }
}

proof fn dec_sums_inverts_enc(sums: Seq<u32>)
    ensures
        dec_sums(enc_sums(sums)) == Some(sums),
        enc_sums(sums).len() == 4 * sums.len(),
    decreases sums.len(),
{
    le32_inverts();
    if sums.len() > 0 {
        let (front, last) = (sums.drop_last(), sums.last());
        dec_sums_inverts_enc(front);
        let x = enc_sums(front);
        let b = enc_sums(sums);
        let got = dec_sums(b).unwrap();
        assert forall|k: int| 0 <= k < sums.len() implies got[k] == sums[k] by {
            if k < front.len() {
                assert(b.subrange(4 * k, 4 * k + 4) =~= x.subrange(4 * k, 4 * k + 4));
                assert(dec_sums(x).unwrap()[k] == front[k]);
            } else {
                assert(b.subrange(4 * k, 4 * k + 4) =~= le32(last));
            }
        }
        assert(got =~= sums);
    } else {
        assert(dec_sums(enc_sums(sums)).unwrap() =~= sums);
    }
}

proof fn dec_extent_inverts_enc(at: Extent)
    ensures
        dec_extent(enc_extent(at)) == Some(at),
        enc_extent(at).len() == 16,
{
    le_inverts();
    let b = enc_extent(at);
    assert(b.subrange(0, 8) =~= le64(at.addr));
    assert(b.subrange(8, 16) =~= le64(at.len));
}

pub open spec fn edit_frame(vol: Vol, e: SpecStoredEdit) -> SpecFrame {
    let none = Seq::<u8>::empty();
    match e {
        Edit::Create { at, ino, dir, meta } => Frame {
            tag: if dir {
                CREATE_DIR
            } else {
                CREATE_FILE
            },
            vol,
            a: at.dir,
            b: ino,
            meta,
            s: at.name,
            t: none,
        },
        Edit::Unlink { at, time } => Frame { tag: UNLINK, vol, a: at.dir, b: 0, meta: stamp(time), s: at.name, t: none },
        Edit::Rename { from, to, time } => Frame {
            tag: RENAME,
            vol,
            a: from.dir,
            b: to.dir,
            meta: stamp(time),
            s: from.name,
            t: to.name,
        },
        Edit::Link { ino, at, time } => Frame { tag: LINK, vol, a: at.dir, b: ino, meta: stamp(time), s: at.name, t: none },
        Edit::Write { ino, off, data, time } => Frame {
            tag: WRITE,
            vol,
            a: ino,
            b: off,
            meta: stamp(time),
            s: enc_runs(data.runs),
            t: enc_sums(data.sums),
        },
        Edit::Truncate { ino, len, time } => Frame {
            tag: TRUNCATE,
            vol,
            a: ino,
            b: len,
            meta: stamp(time),
            s: none,
            t: none,
        },
        Edit::Punch { ino, off, len, time } => Frame {
            tag: PUNCH,
            vol,
            a: ino,
            b: off,
            meta: stamp(time),
            s: le64(len),
            t: none,
        },
        Edit::Reserve { ino, off, len, time } => Frame {
            tag: RESERVE,
            vol,
            a: ino,
            b: off,
            meta: stamp(time),
            s: le64(len),
            t: none,
        },
        Edit::SetMeta { ino, meta } => Frame { tag: SET_META, vol, a: ino, b: 0, meta, s: none, t: none },
        Edit::SetXattr { ino, name, value, time } => match value {
            Some(value) => Frame { tag: SET_XATTR, vol, a: ino, b: 0, meta: stamp(time), s: name, t: value },
            None => Frame { tag: DROP_XATTR, vol, a: ino, b: 0, meta: stamp(time), s: name, t: none },
        },
        Edit::Reap { ino } => Frame { tag: REAP, vol, a: ino, b: 0, meta: stamp(0), s: none, t: none },
    }
}

/// vol: volume acted on, or made by fork
pub open spec fn to_frame(op: SpecStoredOp) -> SpecFrame {
    let none = Seq::<u8>::empty();
    match op {
        Op::Edit { vol, edit } => edit_frame(vol, edit),
        Op::Fork { from, to } => Frame { tag: FORK, vol: to, a: from, b: 0, meta: stamp(0), s: none, t: none },
        Op::Seal { vol } => Frame { tag: SEAL, vol, a: 0, b: 0, meta: stamp(0), s: none, t: none },
        Op::Drop { vol } => Frame { tag: DROP, vol, a: 0, b: 0, meta: stamp(0), s: none, t: none },
    }
}

pub open spec fn edit_of(f: SpecFrame) -> Option<SpecStoredEdit> {
    let at = Link { dir: f.a, name: f.s };
    if f.tag == CREATE_FILE || f.tag == CREATE_DIR {
        Some(Edit::Create { at, ino: f.b, dir: f.tag == CREATE_DIR, meta: f.meta })
    } else if f.tag == UNLINK {
        Some(Edit::Unlink { at, time: f.meta.mtime })
    } else if f.tag == RENAME {
        Some(Edit::Rename { from: at, to: Link { dir: f.b, name: f.t }, time: f.meta.mtime })
    } else if f.tag == LINK {
        Some(Edit::Link { ino: f.b, at, time: f.meta.mtime })
    } else if f.tag == WRITE {
        match (dec_runs(f.s), dec_sums(f.t)) {
            (Some(runs), Some(sums)) => Some(
                Edit::Write { ino: f.a, off: f.b, data: SpecPlaced { runs, sums }, time: f.meta.mtime },
            ),
            _ => None,
        }
    } else if f.tag == TRUNCATE {
        Some(Edit::Truncate { ino: f.a, len: f.b, time: f.meta.mtime })
    } else if f.tag == PUNCH || f.tag == RESERVE {
        let (ino, off, len, time) = (f.a, f.b, u64_at(f.s, 0), f.meta.mtime);
        if f.s.len() != 8 {
            None
        } else if f.tag == PUNCH {
            Some(Edit::Punch { ino, off, len, time })
        } else {
            Some(Edit::Reserve { ino, off, len, time })
        }
    } else if f.tag == SET_META {
        Some(Edit::SetMeta { ino: f.a, meta: f.meta })
    } else if f.tag == SET_XATTR {
        Some(Edit::SetXattr { ino: f.a, name: f.s, value: Some(f.t), time: f.meta.mtime })
    } else if f.tag == DROP_XATTR {
        Some(Edit::SetXattr { ino: f.a, name: f.s, value: None, time: f.meta.mtime })
    } else if f.tag == REAP {
        Some(Edit::Reap { ino: f.a })
    } else {
        None
    }
}

pub open spec fn of_frame(f: SpecFrame) -> Option<SpecStoredOp> {
    if f.tag == FORK {
        Some(Op::Fork { from: f.a, to: f.vol })
    } else if f.tag == SEAL {
        Some(Op::Seal { vol: f.vol })
    } else if f.tag == DROP {
        Some(Op::Drop { vol: f.vol })
    } else {
        match edit_of(f) {
            Some(edit) => Some(Op::Edit { vol: f.vol, edit }),
            None => None,
        }
    }
}

pub open spec fn enc_op(op: SpecStoredOp) -> Seq<u8> {
    enc_frame(to_frame(op))
}

pub open spec fn dec_op(b: Seq<u8>) -> Option<(SpecStoredOp, int)> {
    match dec_frame(b) {
        Some((f, len)) => match of_frame(f) {
            Some(op) => Some((op, len)),
            None => None,
        },
        None => None,
    }
}

pub open spec fn encodable(op: SpecStoredOp) -> bool {
    fits(to_frame(op))
}

pub proof fn dec_inverts_enc_op(op: SpecStoredOp, rest: Seq<u8>)
    requires
        encodable(op),
    ensures
        dec_op(enc_op(op) + rest) == Some((op, enc_op(op).len() as int)),
        enc_op(op).len() >= SHORT,
{
    dec_inverts_enc(to_frame(op), rest);
    if let Op::Edit { edit: Edit::Write { data, .. }, .. } = op {
        dec_runs_inverts_enc(data.runs);
        dec_sums_inverts_enc(data.sums);
    }
    if let Op::Edit { edit: Edit::Punch { len, .. } | Edit::Reserve { len, .. }, .. } = op {
        le_inverts();
        assert(le64(len).subrange(0, 8) =~= le64(len));
    }
    assert(of_frame(to_frame(op)) == Some(op));
}

/// a write of one block
pub const WRITE_LEN: usize = 61;

pub fn put_op(out: &mut Vec<u8>, op: &StoredOp)
    requires
        encodable(op@),
    ensures
        final(out)@ == old(out)@ + enc_op(op@),
{
    let none: &[u8] = &[];
    assert(none@ =~= Seq::<u8>::empty());
    let mut named: Vec<u8> = Vec::new();
    let mut summed: Vec<u8> = Vec::new();
    if let Op::Edit { edit: Edit::Write { data, .. }, .. } = op {
        let (runs, sums) = (&data.runs, &data.sums);
        let mut k: usize = 0;
        while k < runs.len()
            invariant
                k <= runs@.len(),
                named@ == enc_runs(runs@.take(k as int)),
            decreases runs@.len() - k,
        {
            put_u64(&mut named, runs[k].addr);
            put_u64(&mut named, runs[k].len);
            proof {
                assert(runs@.take(k + 1).drop_last() =~= runs@.take(k as int));
                assert(named@ =~= enc_runs(runs@.take(k as int)) + enc_extent(runs@[k as int]));
            }
            k += 1;
        }
        assert(runs@.take(k as int) =~= runs@);
        k = 0;
        while k < sums.len()
            invariant
                k <= sums@.len(),
                summed@ == enc_sums(sums@.take(k as int)),
            decreases sums@.len() - k,
        {
            put_u32(&mut summed, sums[k]);
            assert(sums@.take(k + 1).drop_last() =~= sums@.take(k as int));
            k += 1;
        }
        assert(sums@.take(k as int) =~= sums@);
    }
    if let Op::Edit { edit: Edit::Punch { len, .. } | Edit::Reserve { len, .. }, .. } = op {
        put_u64(&mut named, *len);
        assert(named@ =~= le64(*len));
    }
    let zero = Meta { mode: 0, rdev: 0, uid: 0, gid: 0, mtime: 0, ctime: 0, atime: 0 };
    let f = match op {
        Op::Fork { from, to } => Frame { tag: FORK, vol: *to, a: *from, b: 0, meta: zero, s: none, t: none },
        Op::Seal { vol } => Frame { tag: SEAL, vol: *vol, a: 0, b: 0, meta: zero, s: none, t: none },
        Op::Drop { vol } => Frame { tag: DROP, vol: *vol, a: 0, b: 0, meta: zero, s: none, t: none },
        Op::Edit { vol, edit } => {
            let vol = *vol;
            match edit {
                Edit::Create { at, ino, dir, meta } => Frame {
                    tag: if *dir {
                        CREATE_DIR
                    } else {
                        CREATE_FILE
                    },
                    vol,
                    a: at.dir,
                    b: *ino,
                    meta: *meta,
                    s: at.name.as_slice(),
                    t: none,
                },
                Edit::Unlink { at, time } => Frame {
                    tag: UNLINK,
                    vol,
                    a: at.dir,
                    b: 0,
                    meta: Meta { mtime: *time, ..zero },
                    s: at.name.as_slice(),
                    t: none,
                },
                Edit::Rename { from, to, time } => Frame {
                    tag: RENAME,
                    vol,
                    a: from.dir,
                    b: to.dir,
                    meta: Meta { mtime: *time, ..zero },
                    s: from.name.as_slice(),
                    t: to.name.as_slice(),
                },
                Edit::Link { ino, at, time } => Frame {
                    tag: LINK,
                    vol,
                    a: at.dir,
                    b: *ino,
                    meta: Meta { mtime: *time, ..zero },
                    s: at.name.as_slice(),
                    t: none,
                },
                Edit::Write { ino, off, time, .. } => Frame {
                    tag: WRITE,
                    vol,
                    a: *ino,
                    b: *off,
                    meta: Meta { mtime: *time, ..zero },
                    s: named.as_slice(),
                    t: summed.as_slice(),
                },
                Edit::Truncate { ino, len, time } => Frame {
                    tag: TRUNCATE,
                    vol,
                    a: *ino,
                    b: *len,
                    meta: Meta { mtime: *time, ..zero },
                    s: none,
                    t: none,
                },
                Edit::Punch { ino, off, time, .. } => Frame {
                    tag: PUNCH,
                    vol,
                    a: *ino,
                    b: *off,
                    meta: Meta { mtime: *time, ..zero },
                    s: named.as_slice(),
                    t: none,
                },
                Edit::Reserve { ino, off, time, .. } => Frame {
                    tag: RESERVE,
                    vol,
                    a: *ino,
                    b: *off,
                    meta: Meta { mtime: *time, ..zero },
                    s: named.as_slice(),
                    t: none,
                },
                Edit::SetMeta { ino, meta } => Frame { tag: SET_META, vol, a: *ino, b: 0, meta: *meta, s: none, t: none },
                Edit::SetXattr { ino, name, value, time } => match value {
                    Some(value) => Frame {
                        tag: SET_XATTR,
                        vol,
                        a: *ino,
                        b: 0,
                        meta: Meta { mtime: *time, ..zero },
                        s: name.as_slice(),
                        t: value.as_slice(),
                    },
                    None => Frame {
                        tag: DROP_XATTR,
                        vol,
                        a: *ino,
                        b: 0,
                        meta: Meta { mtime: *time, ..zero },
                        s: name.as_slice(),
                        t: none,
                    },
                },
                Edit::Reap { ino } => Frame { tag: REAP, vol, a: *ino, b: 0, meta: zero, s: none, t: none },
            }
        },
    };
    assert(f@ =~= to_frame(op@));
    put_frame(out, &f)
}

/// None: longer than a record can be
pub fn op_len(op: &StoredOp) -> (len: Option<usize>)
    ensures
        len matches Some(len) ==> len == enc_op(op@).len() && encodable(op@),
{
    let (head, s, t) = match op {
        Op::Edit { edit: Edit::Create { at, .. }, .. } => (LONG, at.name.len(), 0),
        Op::Edit { edit: Edit::SetMeta { .. }, .. } => (LONG, 0, 0),
        Op::Edit { edit: Edit::Unlink { at, .. }, .. } => (SHORT, at.name.len(), 0),
        Op::Edit { edit: Edit::Link { at, .. }, .. } => (SHORT, at.name.len(), 0),
        Op::Edit { edit: Edit::Rename { from, to, .. }, .. } => (SHORT, from.name.len(), to.name.len()),
        Op::Edit { edit: Edit::Write { data, .. }, .. } => (
            SHORT,
            data.runs.len().checked_mul(16)?,
            data.sums.len().checked_mul(4)?,
        ),
        Op::Edit { edit: Edit::SetXattr { name, value, .. }, .. } => (
            SHORT,
            name.len(),
            match value {
                Some(value) => value.len(),
                None => 0,
            },
        ),
        Op::Edit { edit: Edit::Punch { .. } | Edit::Reserve { .. }, .. } => (SHORT, 8, 0),
        _ => (SHORT, 0, 0),
    };
    if s > u32::MAX as usize || t > u32::MAX as usize {
        return None;
    }
    proof {
        if let Op::Edit { edit: Edit::Write { data, .. }, .. } = op@ {
            dec_runs_inverts_enc(data.runs);
            dec_sums_inverts_enc(data.sums);
        }
        le_inverts();
        dec_inverts_enc(to_frame(op@), Seq::empty());
    }
    head.checked_add(s)?.checked_add(t)
}

fn op_of(f: Frame<Vec<u8>>) -> (op: Option<StoredOp>)
    ensures
        match op {
            Some(op) => of_frame(f@) == Some(op@),
            None => of_frame(f@) is None,
        },
{
    let (tag, vol) = (f.tag, f.vol);
    if tag == FORK {
        return Some(Op::Fork { from: f.a, to: vol });
    }
    if tag == SEAL {
        return Some(Op::Seal { vol });
    }
    if tag == DROP {
        return Some(Op::Drop { vol });
    }
    let edit = if tag == CREATE_FILE || tag == CREATE_DIR {
        Edit::Create { at: Link { dir: f.a, name: f.s }, ino: f.b, dir: tag == CREATE_DIR, meta: f.meta }
    } else if tag == UNLINK {
        Edit::Unlink { at: Link { dir: f.a, name: f.s }, time: f.meta.mtime }
    } else if tag == RENAME {
        Edit::Rename { from: Link { dir: f.a, name: f.s }, to: Link { dir: f.b, name: f.t }, time: f.meta.mtime }
    } else if tag == LINK {
        Edit::Link { ino: f.b, at: Link { dir: f.a, name: f.s }, time: f.meta.mtime }
    } else if tag == WRITE {
        if f.s.len() % 16 != 0 {
            return None;
        }
        assert(f.s@.skip(0) =~= f.s@);
        let count = f.s.len() / 16;
        let mut runs: Vec<Extent> = Vec::new();
        while runs.len() < count
            invariant
                count == f.s@.len() / 16,
                f.s@.len() % 16 == 0,
                f.s@.skip(0) == f.s@,
                runs@.len() <= count,
                16 * count == f.s@.len() <= usize::MAX,
                forall|k: int| 0 <= k < runs@.len() ==> runs@[k] == run_at(f.s@, k),
            decreases count - runs@.len(),
        {
            let at = 16 * runs.len();
            runs.push(Extent { addr: get_u64(f.s.as_slice(), 0, at), len: get_u64(f.s.as_slice(), 0, at + 8) });
        }
        assert(runs@ =~= dec_runs(f.s@).unwrap());
        if f.t.len() % 4 != 0 {
            return None;
        }
        let count = f.t.len() / 4;
        let mut sums: Vec<u32> = Vec::new();
        while sums.len() < count
            invariant
                count == f.t@.len() / 4,
                f.t@.len() % 4 == 0,
                sums@.len() <= count,
                4 * count == f.t@.len() <= usize::MAX,
                forall|k: int| 0 <= k < sums@.len() ==> sums@[k] == u32_at(f.t@, 4 * k),
            decreases count - sums@.len(),
        {
            sums.push(get_u32(f.t.as_slice(), 4 * sums.len()));
        }
        assert(sums@ =~= dec_sums(f.t@).unwrap());
        Edit::Write { ino: f.a, off: f.b, data: Placed { runs, sums }, time: f.meta.mtime }
    } else if tag == TRUNCATE {
        Edit::Truncate { ino: f.a, len: f.b, time: f.meta.mtime }
    } else if tag == PUNCH || tag == RESERVE {
        if f.s.len() != 8 {
            return None;
        }
        assert(f.s@.skip(0) =~= f.s@);
        let (ino, off, len, time) = (f.a, f.b, get_u64(f.s.as_slice(), 0, 0), f.meta.mtime);
        if tag == PUNCH {
            Edit::Punch { ino, off, len, time }
        } else {
            Edit::Reserve { ino, off, len, time }
        }
    } else if tag == SET_META {
        Edit::SetMeta { ino: f.a, meta: f.meta }
    } else if tag == SET_XATTR {
        Edit::SetXattr { ino: f.a, name: f.s, value: Some(f.t), time: f.meta.mtime }
    } else if tag == DROP_XATTR {
        Edit::SetXattr { ino: f.a, name: f.s, value: None, time: f.meta.mtime }
    } else if tag == REAP {
        Edit::Reap { ino: f.a }
    } else {
        return None;
    };
    Some(Op::Edit { vol, edit })
}

pub fn get_op(buf: &[u8], pos: usize) -> (got: Option<(StoredOp, usize)>)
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
