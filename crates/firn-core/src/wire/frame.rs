use super::int::*;
use crate::model::Meta;
use vstd::prelude::*;
use vstd::slice::{slice_subrange, slice_to_vec};

verus! {

/// fixed part first: every field at known offset
pub struct Frame<B> {
    pub tag: u8,
    pub vol: u64,
    pub a: u64,
    pub b: u64,
    pub meta: Meta,
    pub s: B,
    pub t: B,
}

pub type SpecFrame = Frame<Seq<u8>>;

impl View for Frame<Vec<u8>> {
    type V = SpecFrame;

    open spec fn view(&self) -> SpecFrame {
        Frame { tag: self.tag, vol: self.vol, a: self.a, b: self.b, meta: self.meta, s: self.s@, t: self.t@ }
    }
}

impl<'a> View for Frame<&'a [u8]> {
    type V = SpecFrame;

    open spec fn view(&self) -> SpecFrame {
        Frame { tag: self.tag, vol: self.vol, a: self.a, b: self.b, meta: self.meta, s: self.s@, t: self.t@ }
    }
}

/// bytes before `s`: one time, or a whole `Meta`
pub const SHORT: usize = 41;

pub const LONG: usize = 73;

/// records that carry a node's whole `Meta`. the others carry a time
pub open spec fn whole(tag: u8) -> bool {
    tag <= 3
}

pub open spec fn head_len(tag: u8) -> int {
    if whole(tag) {
        LONG as int
    } else {
        SHORT as int
    }
}

pub open spec fn stamp(time: u64) -> Meta {
    Meta { mode: 0, rdev: 0, uid: 0, gid: 0, mtime: time, ctime: 0, atime: 0 }
}

pub open spec fn enc_meta(m: Meta) -> Seq<u8> {
    le64(m.mtime) + le64(m.ctime) + le64(m.atime) + le64(pair(m.mode, m.rdev)) + le64(pair(m.uid, m.gid))
}

pub open spec fn fixed(f: SpecFrame) -> Seq<u8> {
    seq![f.tag] + le64(f.vol) + le64(f.a) + le64(f.b) + le64(pair(f.s.len() as u32, f.t.len() as u32)) + if whole(
        f.tag,
    ) {
        enc_meta(f.meta)
    } else {
        le64(f.meta.mtime)
    }
}

pub open spec fn enc_frame(f: SpecFrame) -> Seq<u8> {
    fixed(f) + f.s + f.t
}

pub open spec fn fits(f: SpecFrame) -> bool {
    &&& f.s.len() <= u32::MAX
    &&& f.t.len() <= u32::MAX
    &&& whole(f.tag) || f.meta == stamp(f.meta.mtime)
}

pub open spec fn dec_meta(b: Seq<u8>) -> Meta {
    let (kind, ids) = (u64_at(b, 57), u64_at(b, 65));
    Meta {
        mode: lo(kind),
        rdev: hi(kind),
        uid: lo(ids),
        gid: hi(ids),
        mtime: u64_at(b, 33),
        ctime: u64_at(b, 41),
        atime: u64_at(b, 49),
    }
}

pub open spec fn dec_frame(b: Seq<u8>) -> Option<(SpecFrame, int)> {
    if b.len() < SHORT || b.len() < head_len(b[0]) {
        None
    } else {
        let at = head_len(b[0]);
        let lens = u64_at(b, 25);
        let s_end = at + lo(lens);
        let end = s_end + hi(lens);
        if end > b.len() {
            None
        } else {
            Some(
                (
                    Frame {
                        tag: b[0],
                        vol: u64_at(b, 1),
                        a: u64_at(b, 9),
                        b: u64_at(b, 17),
                        meta: if whole(b[0]) {
                            dec_meta(b)
                        } else {
                            stamp(u64_at(b, 33))
                        },
                        s: b.subrange(at, s_end),
                        t: b.subrange(s_end, end),
                    },
                    end,
                ),
            )
        }
    }
}

pub proof fn dec_inverts_enc(f: SpecFrame, rest: Seq<u8>)
    requires
        fits(f),
    ensures
        dec_frame(enc_frame(f) + rest) == Some((f, enc_frame(f).len() as int)),
        enc_frame(f).len() == head_len(f.tag) + f.s.len() + f.t.len(),
{
    le_inverts();
    pair_inverts();
    let b = enc_frame(f) + rest;
    let at = head_len(f.tag);
    let lens = pair(f.s.len() as u32, f.t.len() as u32);
    assert(b.subrange(1, 9) =~= le64(f.vol));
    assert(b.subrange(9, 17) =~= le64(f.a));
    assert(b.subrange(17, 25) =~= le64(f.b));
    assert(b.subrange(25, 33) =~= le64(lens));
    assert(b.subrange(33, 41) =~= le64(f.meta.mtime));
    if whole(f.tag) {
        assert(b.subrange(41, 49) =~= le64(f.meta.ctime));
        assert(b.subrange(49, 57) =~= le64(f.meta.atime));
        assert(b.subrange(57, 65) =~= le64(pair(f.meta.mode, f.meta.rdev)));
        assert(b.subrange(65, 73) =~= le64(pair(f.meta.uid, f.meta.gid)));
    }
    assert(b.subrange(at, at + f.s.len()) =~= f.s);
    assert(b.subrange(at + f.s.len(), at + f.s.len() + f.t.len()) =~= f.t);
}

pub proof fn dec_ignores_rest(b: Seq<u8>, rest: Seq<u8>)
    requires
        dec_frame(b) is Some,
    ensures
        dec_frame(b + rest) == dec_frame(b),
{
    let c = b + rest;
    let (f, end) = dec_frame(b).unwrap();
    let at = head_len(b[0]);
    assert(c.subrange(1, 9) =~= b.subrange(1, 9));
    assert(c.subrange(9, 17) =~= b.subrange(9, 17));
    assert(c.subrange(17, 25) =~= b.subrange(17, 25));
    assert(c.subrange(25, 33) =~= b.subrange(25, 33));
    assert(c.subrange(33, 41) =~= b.subrange(33, 41));
    if whole(b[0]) {
        assert(c.subrange(41, 49) =~= b.subrange(41, 49));
        assert(c.subrange(49, 57) =~= b.subrange(49, 57));
        assert(c.subrange(57, 65) =~= b.subrange(57, 65));
        assert(c.subrange(65, 73) =~= b.subrange(65, 73));
    }
    assert(c.subrange(at, at + f.s.len()) =~= f.s);
    assert(c.subrange(at + f.s.len(), end) =~= f.t);
}

pub fn put_frame(out: &mut Vec<u8>, f: &Frame<&[u8]>)
    requires
        fits(f@),
    ensures
        final(out)@ == old(out)@ + enc_frame(f@),
{
    out.push(f.tag);
    put_u64(out, f.vol);
    put_u64(out, f.a);
    put_u64(out, f.b);
    put_u64(out, paired(f.s.len() as u32, f.t.len() as u32));
    put_u64(out, f.meta.mtime);
    if f.tag <= 3 {
        put_u64(out, f.meta.ctime);
        put_u64(out, f.meta.atime);
        put_u64(out, paired(f.meta.mode, f.meta.rdev));
        put_u64(out, paired(f.meta.uid, f.meta.gid));
    }
    out.extend_from_slice(f.s);
    out.extend_from_slice(f.t);
    assert(out@ =~= old(out)@ + enc_frame(f@));
}

pub fn get_frame(buf: &[u8], pos: usize) -> (got: Option<(Frame<Vec<u8>>, usize)>)
    requires
        pos <= buf.len(),
    ensures
        match got {
            Some((f, next)) => pos < next <= buf.len() && dec_frame(buf@.skip(pos as int)) == Some(
                (f@, next - pos),
            ),
            None => dec_frame(buf@.skip(pos as int)) is None,
        },
{
    let left = buf.len() - pos;
    if left < SHORT {
        return None;
    }
    let ghost b = buf@.skip(pos as int);
    let tag = buf[pos];
    assert(b[0] == tag);
    let head = if tag <= 3 {
        LONG
    } else {
        SHORT
    };
    if left < head {
        return None;
    }
    let (s_len, t_len) = halves(get_u64(buf, pos, 25));
    let room = left - head;
    if s_len as usize > room || t_len as usize > room - s_len as usize {
        return None;
    }
    let s_at = pos + head;
    let t_at = s_at + s_len as usize;
    let next = t_at + t_len as usize;
    assert(b.subrange(head as int, head + s_len) =~= buf@.subrange(s_at as int, t_at as int));
    assert(b.subrange(head + s_len, head + s_len + t_len) =~= buf@.subrange(t_at as int, next as int));
    let mtime = get_u64(buf, pos, 33);
    let meta = if tag <= 3 {
        let (mode, rdev) = halves(get_u64(buf, pos, 57));
        let (uid, gid) = halves(get_u64(buf, pos, 65));
        Meta { mode, rdev, uid, gid, mtime, ctime: get_u64(buf, pos, 41), atime: get_u64(buf, pos, 49) }
    } else {
        Meta { mode: 0, rdev: 0, uid: 0, gid: 0, mtime, ctime: 0, atime: 0 }
    };
    let f = Frame {
        tag,
        vol: get_u64(buf, pos, 1),
        a: get_u64(buf, pos, 9),
        b: get_u64(buf, pos, 17),
        meta,
        s: slice_to_vec(slice_subrange(buf, s_at, t_at)),
        t: slice_to_vec(slice_subrange(buf, t_at, next)),
    };
    Some((f, next))
}

} // verus!
