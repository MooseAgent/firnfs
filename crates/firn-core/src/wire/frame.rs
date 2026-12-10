use super::int::*;
use crate::model::Meta;
use vstd::prelude::*;
use vstd::slice::{slice_subrange, slice_to_vec};

verus! {

/// One log record. Fixed part first, then the two strings, so every field
/// sits at a known offset.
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

pub const FIXED: usize = 73;

pub open spec fn fixed(f: SpecFrame) -> Seq<u8> {
    seq![f.tag] + le64(f.vol) + le64(f.a) + le64(f.b) + le64(f.meta.mode as u64) + le64(f.meta.uid as u64) + le64(
        f.meta.gid as u64,
    ) + le64(f.meta.mtime) + le64(f.s.len() as u64) + le64(f.t.len() as u64)
}

pub open spec fn enc_frame(f: SpecFrame) -> Seq<u8> {
    fixed(f) + f.s + f.t
}

pub open spec fn fits(f: SpecFrame) -> bool {
    f.s.len() <= u64::MAX && f.t.len() <= u64::MAX
}

/// The frame at the front of `b` and its length.
pub open spec fn dec_frame(b: Seq<u8>) -> Option<(SpecFrame, int)> {
    if b.len() < FIXED {
        None
    } else {
        let (mode, uid, gid) = (u64_at(b, 25), u64_at(b, 33), u64_at(b, 41));
        let s_len = u64_at(b, 57) as int;
        let t_len = u64_at(b, 65) as int;
        let end = FIXED + s_len + t_len;
        if end > b.len() || mode > u32::MAX || uid > u32::MAX || gid > u32::MAX {
            None
        } else {
            Some(
                (
                    Frame {
                        tag: b[0],
                        vol: u64_at(b, 1),
                        a: u64_at(b, 9),
                        b: u64_at(b, 17),
                        meta: Meta {
                            mode: mode as u32,
                            uid: uid as u32,
                            gid: gid as u32,
                            mtime: u64_at(b, 49),
                        },
                        s: b.subrange(FIXED as int, FIXED + s_len),
                        t: b.subrange(FIXED + s_len, end),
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
        enc_frame(f).len() == FIXED + f.s.len() + f.t.len(),
{
    le_inverts();
    let b = enc_frame(f) + rest;
    assert(b.subrange(1, 9) =~= le64(f.vol));
    assert(b.subrange(9, 17) =~= le64(f.a));
    assert(b.subrange(17, 25) =~= le64(f.b));
    assert(b.subrange(25, 33) =~= le64(f.meta.mode as u64));
    assert(b.subrange(33, 41) =~= le64(f.meta.uid as u64));
    assert(b.subrange(41, 49) =~= le64(f.meta.gid as u64));
    assert(b.subrange(49, 57) =~= le64(f.meta.mtime));
    assert(b.subrange(57, 65) =~= le64(f.s.len() as u64));
    assert(b.subrange(65, 73) =~= le64(f.t.len() as u64));
    assert(b.subrange(FIXED as int, FIXED + f.s.len()) =~= f.s);
    assert(b.subrange(FIXED + f.s.len(), FIXED + f.s.len() + f.t.len()) =~= f.t);
}

/// Decoding reads only the frame's own bytes.
pub proof fn dec_ignores_rest(b: Seq<u8>, rest: Seq<u8>)
    requires
        dec_frame(b) is Some,
    ensures
        dec_frame(b + rest) == dec_frame(b),
{
    let c = b + rest;
    let (f, end) = dec_frame(b).unwrap();
    assert(c.subrange(1, 9) =~= b.subrange(1, 9));
    assert(c.subrange(9, 17) =~= b.subrange(9, 17));
    assert(c.subrange(17, 25) =~= b.subrange(17, 25));
    assert(c.subrange(25, 33) =~= b.subrange(25, 33));
    assert(c.subrange(33, 41) =~= b.subrange(33, 41));
    assert(c.subrange(41, 49) =~= b.subrange(41, 49));
    assert(c.subrange(49, 57) =~= b.subrange(49, 57));
    assert(c.subrange(57, 65) =~= b.subrange(57, 65));
    assert(c.subrange(65, 73) =~= b.subrange(65, 73));
    assert(c.subrange(FIXED as int, FIXED + f.s.len()) =~= f.s);
    assert(c.subrange(FIXED + f.s.len(), end) =~= f.t);
}

pub fn put_frame(out: &mut Vec<u8>, f: &Frame<&[u8]>)
    ensures
        final(out)@ == old(out)@ + enc_frame(f@),
{
    out.push(f.tag);
    put_u64(out, f.vol);
    put_u64(out, f.a);
    put_u64(out, f.b);
    put_u64(out, f.meta.mode as u64);
    put_u64(out, f.meta.uid as u64);
    put_u64(out, f.meta.gid as u64);
    put_u64(out, f.meta.mtime);
    put_u64(out, f.s.len() as u64);
    put_u64(out, f.t.len() as u64);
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
    if left < FIXED {
        return None;
    }
    let (mode, uid, gid) = (get_u64(buf, pos, 25), get_u64(buf, pos, 33), get_u64(buf, pos, 41));
    let s_len = get_u64(buf, pos, 57);
    let t_len = get_u64(buf, pos, 65);
    let room = (left - FIXED) as u64;
    if s_len > room || t_len > room - s_len {
        return None;
    }
    if mode > u32::MAX as u64 || uid > u32::MAX as u64 || gid > u32::MAX as u64 {
        return None;
    }
    let s_at = pos + FIXED;
    let t_at = s_at + s_len as usize;
    let next = t_at + t_len as usize;
    let ghost b = buf@.skip(pos as int);
    assert(b.subrange(FIXED as int, FIXED + s_len) =~= buf@.subrange(s_at as int, t_at as int));
    assert(b.subrange(FIXED + s_len, FIXED + s_len + t_len) =~= buf@.subrange(t_at as int, next as int));
    let f = Frame {
        tag: buf[pos],
        vol: get_u64(buf, pos, 1),
        a: get_u64(buf, pos, 9),
        b: get_u64(buf, pos, 17),
        meta: Meta {
            mode: mode as u32,
            uid: uid as u32,
            gid: gid as u32,
            mtime: get_u64(buf, pos, 49),
        },
        s: slice_to_vec(slice_subrange(buf, s_at, t_at)),
        t: slice_to_vec(slice_subrange(buf, t_at, next)),
    };
    Some((f, next))
}

} // verus!
