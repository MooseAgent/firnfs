use super::bytes;
use super::names::Names;
use crate::model::{self, Ino, Link, Meta};
#[cfg(verus_keep_ghost)]
use crate::model::{with_data, with_names};
use vstd::prelude::*;
use vstd::slice::slice_to_vec;

verus! {

pub enum Body {
    File(Vec<u8>),
    Dir(Names),
}

pub struct Node {
    pub meta: Meta,
    pub link: Option<Link<Vec<u8>>>,
    pub body: Body,
}

impl View for Node {
    type V = model::Node;

    open spec fn view(&self) -> model::Node {
        model::Node {
            meta: self.meta,
            link: match self.link {
                Some(link) => Some(link@),
                None => None,
            },
            body: match self.body {
                Body::File(data) => model::Body::File(data@),
                Body::Dir(names) => model::Body::Dir(names@),
            },
        }
    }
}

pub fn same(a: &Link<Vec<u8>>, b: &Link<Vec<u8>>) -> (eq: bool)
    ensures
        eq == (a@ == b@),
{
    let eq = a.dir == b.dir && a.name == b.name;
    assert(eq ==> a@.name =~= b@.name);
    eq
}

pub fn copy(link: &Link<Vec<u8>>) -> (out: Link<Vec<u8>>)
    ensures
        out@ == link@,
{
    Link { dir: link.dir, name: slice_to_vec(link.name.as_slice()) }
}

impl Node {
    pub open spec fn inv(&self) -> bool {
        match self.body {
            Body::Dir(names) => names.inv(),
            Body::File(_) => true,
        }
    }

    pub fn is_dir(&self) -> (dir: bool)
        ensures
            dir == self@.body is Dir,
    {
        match &self.body {
            Body::Dir(_) => true,
            Body::File(_) => false,
        }
    }

    /// Directory contents are not compared: in a well-formed tree the
    /// links determine them.
    pub fn same_but_names(&self, other: &Node) -> (eq: bool)
        ensures
            eq ==> model::same_but_names(self@, other@),
    {
        let meta = self.meta.mode == other.meta.mode && self.meta.uid == other.meta.uid
            && self.meta.gid == other.meta.gid && self.meta.mtime == other.meta.mtime;
        let link = match (&self.link, &other.link) {
            (Some(a), Some(b)) => same(a, b),
            (None, None) => true,
            _ => false,
        };
        let body = match (&self.body, &other.body) {
            (Body::File(a), Body::File(b)) => {
                let eq = a == b;
                assert(eq ==> a@ =~= b@);
                eq
            },
            (Body::Dir(_), Body::Dir(_)) => true,
            _ => false,
        };
        meta && link && body
    }

    pub fn has_no_names(&self) -> (none: bool)
        requires
            self.inv(),
        ensures
            none == self@.names().dom().is_empty(),
    {
        match &self.body {
            Body::Dir(names) => names.is_empty(),
            Body::File(_) => {
                assert(self@.names().dom() =~= Set::empty());
                true
            },
        }
    }

    pub fn insert_name(&mut self, name: Vec<u8>, ino: Ino)
        requires
            old(self).inv(),
            old(self)@.body is Dir,
        ensures
            final(self).inv(),
            final(self)@ == with_names(old(self)@, old(self)@.names().insert(name@, ino)),
    {
        match &mut self.body {
            Body::Dir(names) => names.insert(name, ino),
            Body::File(_) => {},
        }
    }

    pub fn remove_name(&mut self, name: &[u8])
        requires
            old(self).inv(),
            old(self)@.body is Dir,
        ensures
            final(self).inv(),
            final(self)@ == with_names(old(self)@, old(self)@.names().remove(name@)),
    {
        match &mut self.body {
            Body::Dir(names) => names.remove(name),
            Body::File(_) => {},
        }
    }

    pub fn splice(&mut self, off: usize, src: &[u8], mtime: u64)
        requires
            old(self).inv(),
            old(self)@.body is File,
            off + src.len() <= usize::MAX,
        ensures
            final(self).inv(),
            final(self)@ == with_data(old(self)@, model::spliced(old(self)@.data(), off as nat, src@), mtime),
    {
        match &mut self.body {
            Body::File(data) => bytes::splice(data, off, src),
            Body::Dir(_) => {},
        }
        self.meta.mtime = mtime;
    }

    pub fn resize(&mut self, len: usize, mtime: u64)
        requires
            old(self).inv(),
            old(self)@.body is File,
        ensures
            final(self).inv(),
            final(self)@ == with_data(old(self)@, model::resized(old(self)@.data(), len as nat), mtime),
    {
        match &mut self.body {
            Body::File(data) => bytes::resize(data, len),
            Body::Dir(_) => {},
        }
        self.meta.mtime = mtime;
    }
}

} // verus!
