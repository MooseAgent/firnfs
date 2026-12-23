use super::file::File;
use super::names::Names;
use super::xattrs::Xattrs;
#[cfg(verus_keep_ghost)]
use crate::model::{self, block_aligned, with_data, with_names, Entry, BLOCK, FILE_MAX};
use crate::model::{Ino, Link, Meta, Vol};
use crate::stored::Placed;
#[cfg(verus_keep_ghost)]
use crate::stored::{joined, shaped, total};
use vstd::prelude::*;
use vstd::slice::slice_to_vec;

verus! {

pub enum Body {
    File(File),
    Dir(Names),
}

pub struct Node {
    pub meta: Meta,
    pub links: Vec<Link<Vec<u8>>>,
    pub body: Body,
    pub xattrs: Xattrs,
    pub owner: Vol,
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

pub open spec fn entries(links: Seq<Link<Vec<u8>>>) -> Seq<Entry> {
    links.map_values(|l: Link<Vec<u8>>| l@)
}

fn holds(links: &Vec<Link<Vec<u8>>>, at: &Link<Vec<u8>>) -> (yes: bool)
    ensures
        yes == entries(links@).contains(at@),
{
    let mut k = 0;
    while k < links.len()
        invariant
            k <= links.len(),
            forall|j: int| 0 <= j < k ==> entries(links@)[j] != at@,
        decreases links.len() - k,
    {
        if same(&links[k], at) {
            assert(entries(links@)[k as int] == at@);
            return true;
        }
        k += 1;
    }
    false
}

fn all_held(a: &Vec<Link<Vec<u8>>>, b: &Vec<Link<Vec<u8>>>) -> (yes: bool)
    ensures
        yes ==> forall|e: Entry| entries(a@).contains(e) ==> entries(b@).contains(e),
{
    let mut k = 0;
    while k < a.len()
        invariant
            k <= a.len(),
            forall|j: int| 0 <= j < k ==> entries(b@).contains(#[trigger] entries(a@)[j]),
        decreases a.len() - k,
    {
        if !holds(b, &a[k]) {
            return false;
        }
        assert(entries(a@)[k as int] == a[k as int]@);
        k += 1;
    }
    true
}

impl Node {
    pub open spec fn model(&self, body: Seq<u8>) -> model::Node {
        model::Node {
            owner: self.owner,
            meta: self.meta,
            links: entries(self.links@).to_set(),
            body: match self.body {
                Body::File(file) => model::Body::File(file.bytes(body)),
                Body::Dir(names) => model::Body::Dir(names@),
            },
            xattrs: self.xattrs@,
        }
    }

    pub open spec fn inv(&self) -> bool {
        match self.body {
            Body::Dir(names) => names.inv(),
            Body::File(file) => file.inv(),
        }
    }

    pub open spec fn confined(&self, allowed: spec_fn(int) -> bool) -> bool {
        match self.body {
            Body::Dir(_) => true,
            Body::File(file) => file.confined(allowed),
        }
    }

    pub fn is_dir(&self) -> (dir: bool)
        ensures
            dir == self.body is Dir,
    {
        match &self.body {
            Body::Dir(_) => true,
            Body::File(_) => false,
        }
    }

    /// differ at most in dir contents, on any device
    pub open spec fn alike(&self, other: &Node) -> bool {
        forall|body: Seq<u8>| model::same_but_names(#[trigger] self.model(body), other.model(body))
    }

    pub proof fn alike_itself(&self)
        ensures
            self.alike(self),
    {
    }

    fn same_outside(&self, other: &Node) -> (eq: bool)
        ensures
            eq ==> self.meta == other.meta && entries(self.links@).to_set() == entries(other.links@).to_set()
                && self.xattrs@ == other.xattrs@ && self.owner == other.owner,
    {
        let meta = self.meta.mode == other.meta.mode && self.meta.uid == other.meta.uid
            && self.meta.gid == other.meta.gid && self.meta.mtime == other.meta.mtime
            && self.meta.rdev == other.meta.rdev && self.meta.ctime == other.meta.ctime
            && self.meta.atime == other.meta.atime;
        let link = all_held(&self.links, &other.links) && all_held(&other.links, &self.links);
        proof {
            entries(self.links@).to_set_ensures();
            entries(other.links@).to_set_ensures();
            if link {
                assert(entries(self.links@).to_set() =~= entries(other.links@).to_set());
            }
        }
        meta && link && self.xattrs.same(&other.xattrs) && self.owner == other.owner
    }

    /// dir contents skipped: links determine them in wf trees
    pub fn same_but_names(&self, other: &Node) -> (eq: bool)
        ensures
            eq ==> self.alike(other),
    {
        let body = match (&self.body, &other.body) {
            (Body::File(a), Body::File(b)) => a.same(b),
            (Body::Dir(_), Body::Dir(_)) => true,
            _ => false,
        };
        body && self.same_outside(other)
    }

    /// since-fork compare, one device. shared file parts not read
    pub fn same_but_names_since(&self, was: &Node, other: &Node, their_was: &Node, Ghost(body): Ghost<Seq<u8>>) -> (eq:
        bool)
        requires
            model::same_but_names(was.model(body), their_was.model(body)),
        ensures
            eq ==> model::same_but_names(self.model(body), other.model(body)),
    {
        let content = match (&self.body, &other.body) {
            (Body::File(a), Body::File(b)) => match (&was.body, &their_was.body) {
                (Body::File(was), Body::File(their_was)) => a.same_since(was, b, their_was, Ghost(body)),
                _ => a.same(b),
            },
            (Body::Dir(_), Body::Dir(_)) => true,
            _ => false,
        };
        content && self.same_outside(other)
    }

    pub fn linked(&self, Ghost(body): Ghost<Seq<u8>>) -> (yes: bool)
        ensures
            yes == !self.model(body).orphan(),
    {
        proof {
            entries(self.links@).to_set_ensures();
            if self.links@.len() > 0 {
                assert(entries(self.links@).contains(entries(self.links@)[0]));
                assert(self.model(body).links.contains(entries(self.links@)[0]));
            } else {
                assert forall|e: Entry| !self.model(body).links.contains(e) by {
                    assert(!entries(self.links@).contains(e));
                }
            }
        }
        self.links.len() > 0
    }

    /// a dir has no other
    pub fn up(&self, Ghost(body): Ghost<Seq<u8>>) -> (link: Option<&Link<Vec<u8>>>)
        ensures
            match link {
                Some(link) => self.model(body).links.contains(link@),
                None => self.model(body).orphan(),
            },
    {
        proof {
            entries(self.links@).to_set_ensures();
        }
        if self.links.len() > 0 {
            assert(entries(self.links@).contains(entries(self.links@)[0]));
            Some(&self.links[0])
        } else {
            assert forall|e: Entry| !self.model(body).links.contains(e) by {
                assert(!entries(self.links@).contains(e));
            }
            None
        }
    }

    pub fn add_link(&mut self, at: Link<Vec<u8>>, time: u64, by: Vol, Ghost(body): Ghost<Seq<u8>>)
        ensures
            final(self).model(body) == model::linked(old(self).model(body), at@, time, by),
            final(self).body == old(self).body,
    {
        self.links.push(at);
        self.meta.ctime = time;
        self.owner = by;
        proof {
            let (was, now) = (entries(old(self).links@), entries(self.links@));
            was.to_set_ensures();
            now.to_set_ensures();
            assert(now =~= was.push(at@));
            assert forall|e: Entry| now.contains(e) == (was.contains(e) || e == at@) by {
                if was.contains(e) {
                    let k = choose|k: int| 0 <= k < was.len() && was[k] == e;
                    assert(now[k] == e);
                }
                if e == at@ {
                    assert(now[was.len() as int] == e);
                }
            }
            assert(now.to_set() =~= was.to_set().insert(at@));
        }
    }

    pub fn remove_link(&mut self, at: &Link<Vec<u8>>, time: u64, by: Vol, Ghost(body): Ghost<Seq<u8>>)
        ensures
            final(self).model(body) == model::unlinked(old(self).model(body), at@, time, by),
            final(self).body == old(self).body,
    {
        let ghost was = entries(old(self).links@);
        let mut kept: Vec<Link<Vec<u8>>> = Vec::new();
        while self.links.len() > 0
            invariant
                self.body == old(self).body,
                self.meta == old(self).meta,
                forall|e: Entry|
                    e != at@ ==> (was.contains(e) <==> entries(kept@).contains(e) || entries(self.links@).contains(e)),
                forall|e: Entry| entries(self.links@).contains(e) ==> was.contains(e),
                !entries(kept@).contains(at@),
            decreases self.links.len(),
        {
            let ghost (rest, done) = (entries(self.links@), entries(kept@));
            let link = self.links.pop().unwrap();
            let keep = !same(&link, at);
            if keep {
                kept.push(link);
            }
            proof {
                let (rest2, done2) = (entries(self.links@), entries(kept@));
                assert(rest2 =~= rest.drop_last());
                assert(rest.last() == link@);
                assert forall|e: Entry| rest.contains(e) == (rest2.contains(e) || e == link@) by {
                    if rest.contains(e) {
                        let k = choose|k: int| 0 <= k < rest.len() && rest[k] == e;
                        if k < rest2.len() {
                            assert(rest2[k] == e);
                        }
                    }
                    if rest2.contains(e) {
                        let k = choose|k: int| 0 <= k < rest2.len() && rest2[k] == e;
                        assert(rest[k] == e);
                    }
                    if e == link@ {
                        assert(rest[rest.len() - 1] == e);
                    }
                }
                if keep {
                    assert(done2 =~= done.push(link@));
                    assert forall|e: Entry| done2.contains(e) == (done.contains(e) || e == link@) by {
                        if done.contains(e) {
                            let k = choose|k: int| 0 <= k < done.len() && done[k] == e;
                            assert(done2[k] == e);
                        }
                        if e == link@ {
                            assert(done2[done.len() as int] == e);
                        }
                    }
                }
            }
        }
        self.links = kept;
        self.meta.ctime = time;
        self.owner = by;
        proof {
            let now = entries(self.links@);
            was.to_set_ensures();
            now.to_set_ensures();
            assert(entries(Seq::<Link<Vec<u8>>>::empty()) =~= Seq::<Entry>::empty());
            assert(now.to_set() =~= was.to_set().remove(at@));
        }
    }

    pub fn has_no_names(&self, Ghost(body): Ghost<Seq<u8>>) -> (none: bool)
        requires
            self.inv(),
        ensures
            none == self.model(body).names().dom().is_empty(),
    {
        match &self.body {
            Body::Dir(names) => names.is_empty(),
            Body::File(_) => {
                assert(self.model(body).names().dom() =~= Set::empty());
                true
            },
        }
    }

    pub fn insert_name(&mut self, name: Vec<u8>, ino: Ino, time: u64, by: Vol, Ghost(body): Ghost<Seq<u8>>)
        requires
            old(self).inv(),
            old(self).body is Dir,
        ensures
            final(self).inv(),
            final(self).body is Dir,
            final(self).model(body) == with_names(
                old(self).model(body),
                old(self).model(body).names().insert(name@, ino),
                time,
                by,
            ),
    {
        match &mut self.body {
            Body::Dir(names) => names.insert(name, ino),
            Body::File(_) => {},
        }
        self.meta.mtime = time;
        self.meta.ctime = time;
        self.owner = by;
    }

    pub fn remove_name(&mut self, name: &[u8], time: u64, by: Vol, Ghost(body): Ghost<Seq<u8>>)
        requires
            old(self).inv(),
            old(self).body is Dir,
        ensures
            final(self).inv(),
            final(self).body is Dir,
            final(self).model(body) == with_names(
                old(self).model(body),
                old(self).model(body).names().remove(name@),
                time,
                by,
            ),
    {
        match &mut self.body {
            Body::Dir(names) => names.remove(name),
            Body::File(_) => {},
        }
        self.meta.mtime = time;
        self.meta.ctime = time;
        self.owner = by;
    }

    pub fn write(&mut self, off: u64, data: &Placed, time: u64, by: Vol, Ghost(body): Ghost<Seq<u8>>)
        requires
            old(self).inv(),
            old(self).body is File,
            forall|r: int| 0 <= r < data.runs@.len() ==> (#[trigger] data.runs@[r]).within(body.len()),
            shaped(data.runs@),
            body.len() <= u64::MAX,
            off + total(data.runs@) <= FILE_MAX,
            block_aligned(old(self).model(body).data().len(), off as nat, total(data.runs@)),
        ensures
            final(self).inv(),
            final(self).model(body) == with_data(
                old(self).model(body),
                model::spliced(old(self).model(body).data(), off as nat, joined(data.runs@, body)),
                time,
                by,
            ),
            forall|allowed: spec_fn(int) -> bool|
                old(self).confined(allowed) && (forall|r: int, a: int|
                    #![trigger data.runs@[r], allowed(a)]
                    0 <= r < data.runs@.len() && data.runs@[r].holds(a) ==> allowed(a)) ==> #[trigger] final(self).confined(
                    allowed,
                ),
    {
        match &mut self.body {
            Body::File(file) => {
                proof {
                    file.size_is_len(body);
                }
                file.write(off, data.runs.as_slice(), data.sums.as_slice(), Ghost(body))
            },
            Body::Dir(_) => {},
        }
        self.meta.mtime = time;
        self.meta.ctime = time;
        self.owner = by;
    }

    pub fn resize(&mut self, len: u64, time: u64, by: Vol, Ghost(body): Ghost<Seq<u8>>)
        requires
            old(self).inv(),
            old(self).body is File,
            len <= FILE_MAX,
        ensures
            final(self).inv(),
            final(self).model(body) == with_data(
                old(self).model(body),
                model::resized(old(self).model(body).data(), len as nat),
                time,
                by,
            ),
            forall|allowed: spec_fn(int) -> bool|
                old(self).confined(allowed) ==> #[trigger] final(self).confined(allowed),
    {
        match &mut self.body {
            Body::File(file) => {
                proof {
                    file.size_is_len(body);
                }
                file.resize(len, Ghost(body))
            },
            Body::Dir(_) => {},
        }
        self.meta.mtime = time;
        self.meta.ctime = time;
        self.owner = by;
    }

    pub fn punch(&mut self, off: u64, len: u64, time: u64, by: Vol, Ghost(body): Ghost<Seq<u8>>)
        requires
            old(self).inv(),
            old(self).body is File,
            off + len <= FILE_MAX,
            (off + len) % BLOCK as int == 0 || off + len >= old(self).model(body).data().len(),
        ensures
            final(self).inv(),
            final(self).model(body) == with_data(
                old(self).model(body),
                model::punched(old(self).model(body).data(), off as nat, len as nat),
                time,
                by,
            ),
            forall|allowed: spec_fn(int) -> bool|
                old(self).confined(allowed) ==> #[trigger] final(self).confined(allowed),
    {
        match &mut self.body {
            Body::File(file) => {
                proof {
                    file.size_is_len(body);
                }
                file.punch(off, len, Ghost(body))
            },
            Body::Dir(_) => {},
        }
        self.meta.mtime = time;
        self.meta.ctime = time;
        self.owner = by;
    }

    pub fn reserve(&mut self, off: u64, len: u64, time: u64, by: Vol, Ghost(body): Ghost<Seq<u8>>)
        requires
            old(self).inv(),
            old(self).body is File,
            off + len <= FILE_MAX,
        ensures
            final(self).inv(),
            final(self).model(body) == with_data(
                old(self).model(body),
                model::stretched(old(self).model(body).data(), (off + len) as nat),
                time,
                by,
            ),
            forall|allowed: spec_fn(int) -> bool|
                old(self).confined(allowed) ==> #[trigger] final(self).confined(allowed),
    {
        match &mut self.body {
            Body::File(file) => {
                proof {
                    file.size_is_len(body);
                }
                file.reserve(off, len, Ghost(body))
            },
            Body::Dir(_) => {},
        }
        self.meta.mtime = time;
        self.meta.ctime = time;
        self.owner = by;
    }
}

} // verus!
impl Clone for Node {
    fn clone(&self) -> Node {
        Node {
            owner: self.owner,
            meta: self.meta,
            links: self.links.clone(),
            body: match &self.body {
                Body::File(file) => Body::File(file.clone()),
                Body::Dir(names) => Body::Dir(names.clone()),
            },
            xattrs: self.xattrs.clone(),
        }
    }
}
