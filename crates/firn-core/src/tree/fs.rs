//! one tree. each edit proved against model

use super::file::File;
use super::names::Names;
#[cfg(verus_keep_ghost)]
use super::node::entries;
use super::node::{copy, same, Body, Node};
use super::nodes::Nodes;
use super::xattrs::Xattrs;
#[cfg(verus_keep_ghost)]
use crate::disk::below;
#[cfg(verus_keep_ghost)]
use crate::disk::{drawn_from, fits, gathered};
use crate::disk::{Extent, Found};
#[cfg(verus_keep_ghost)]
use crate::model::Tree;
#[cfg(verus_keep_ghost)]
use crate::model::{
    self, acyclic, bare, bare_acyclic, bare_wf, edit_preserves_acyclic, edit_preserves_wf, wf,
};
use crate::model::{
    born, reset, set_id, Edit, Error, Ino, Link, Meta, Vol, BLOCK, FILE_MAX, NAME_MAX, ROOT,
    SCRATCH, XATTR_MAX,
};
#[cfg(verus_keep_ghost)]
use crate::stored::{edit_covered, joined, joined_len, resolve_edit, shaped, total, total_grows};
use crate::stored::{Placed, StoredEdit};
use vstd::prelude::*;
use vstd::slice::slice_to_vec;

verus! {

/// Ok: post is model's. Err: same error, state unchanged
pub open spec fn refines<S>(pre: S, post: S, got: Result<(), Error>, want: Result<S, Error>) -> bool {
    match want {
        Ok(state) => got is Ok && post == state,
        Err(e) => got == Err::<(), Error>(e) && post == pre,
    }
}

pub struct Fs {
    nodes: Nodes,
}

fn valid_name(name: &Vec<u8>) -> (valid: bool)
    ensures
        valid == model::valid_name(name@),
{
    0 < name.len() && name.len() <= NAME_MAX
}

impl Fs {
    pub closed spec fn tree(&self, body: Seq<u8>) -> Tree {
        self.nodes@.map_values(|n: Node| n.model(body))
    }

    pub closed spec fn inv(&self, body: Seq<u8>) -> bool {
        self.sound() && wf(self.tree(body)) && acyclic(self.tree(body))
    }

    pub closed spec fn confined(&self, allowed: spec_fn(int) -> bool) -> bool {
        forall|ino: Ino| #[trigger] self.nodes@.contains_key(ino) ==> self.nodes@[ino].confined(allowed)
    }

    pub proof fn tree_depends_on_confined(&self, allowed: spec_fn(int) -> bool, a: Seq<u8>, b: Seq<u8>)
        requires
            self.confined(allowed),
            forall|i: int| allowed(i) ==> a[i] == b[i],
        ensures
            self.tree(a) == self.tree(b),
            self.inv(a) == self.inv(b),
    {
        assert forall|ino: Ino| self.nodes@.contains_key(ino) implies self.nodes@[ino].model(a)
            == self.nodes@[ino].model(b) by {
            if let Body::File(file) = self.nodes@[ino].body {
                file.bytes_depend_on_confined(allowed, a, b);
            }
        }
        assert(self.tree(a) =~= self.tree(b));
    }

    pub proof fn confined_weakens(&self, a: spec_fn(int) -> bool, b: spec_fn(int) -> bool)
        requires
            self.confined(a),
            forall|i: int| #![trigger a(i)] a(i) ==> b(i),
        ensures
            self.confined(b),
    {
        assert forall|ino: Ino| #[trigger] self.nodes@.contains_key(ino) implies self.nodes@[ino].confined(
            b,
        ) by {
            if let Body::File(file) = self.nodes@[ino].body {
                file.confined_weakens(a, b);
            }
        }
    }

    spec fn keeps(old: &Fs, new: &Fs) -> bool {
        forall|allowed: spec_fn(int) -> bool| old.confined(allowed) ==> #[trigger] new.confined(allowed)
    }

    spec fn sound(&self) -> bool {
        &&& self.nodes.inv()
        &&& forall|ino: Ino| #[trigger] self.nodes@.contains_key(ino) ==> self.nodes@[ino].inv()
    }

    pub fn new() -> (fs: Fs)
        ensures
            forall|body: Seq<u8>| #[trigger] fs.inv(body) && fs.tree(body) == bare(),
            forall|allowed: spec_fn(int) -> bool| #[trigger] fs.confined(allowed),
    {
        let mut nodes = Nodes::new();
        nodes.put(
            ROOT,
            Node {
                meta: Meta { mode: 0o40755, rdev: 0, uid: 0, gid: 0, mtime: 0, ctime: 0, atime: 0 },
                links: Vec::new(),
                body: Body::Dir(Names::new()),
                xattrs: Xattrs::new(),
                owner: SCRATCH,
            },
        );
        let fs = Fs { nodes };
        proof {
            bare_wf();
            bare_acyclic();
            assert forall|body: Seq<u8>| #[trigger] fs.inv(body) && fs.tree(body) == bare() by {
                entries(Seq::<Link<Vec<u8>>>::empty()).to_set_ensures();
                assert(entries(Seq::<Link<Vec<u8>>>::empty()).to_set() =~= Set::<model::Entry>::empty());
                assert(fs.nodes@[ROOT].model(body) == bare()[ROOT]);
                assert(fs.tree(body) =~= bare());
            }
        }
        fs
    }

    fn peek(&self, ino: Ino, Ghost(body): Ghost<Seq<u8>>) -> (node: Option<&Node>)
        requires
            self.sound(),
        ensures
            match node {
                Some(node) => self.tree(body).contains_key(ino) && node.model(body) == self.tree(body)[ino]
                    && node.inv() && self.nodes@.contains_key(ino) && *node == self.nodes@[ino],
                None => !self.tree(body).contains_key(ino),
            },
    {
        self.nodes.get(ino)
    }

    fn take(&mut self, ino: Ino, Ghost(body): Ghost<Seq<u8>>) -> (node: Node)
        requires
            old(self).sound(),
            old(self).tree(body).contains_key(ino),
        ensures
            final(self).sound(),
            final(self).tree(body) == old(self).tree(body).remove(ino),
            node.model(body) == old(self).tree(body)[ino],
            node.inv(),
            node == old(self).nodes@[ino],
            final(self).nodes@ == old(self).nodes@.remove(ino),
    {
        let node = self.nodes.take(ino);
        assert(self.tree(body) =~= old(self).tree(body).remove(ino));
        node
    }

    fn put(&mut self, ino: Ino, node: Node, Ghost(body): Ghost<Seq<u8>>)
        requires
            old(self).sound(),
            node.inv(),
        ensures
            final(self).sound(),
            final(self).tree(body) == old(self).tree(body).insert(ino, node.model(body)),
            final(self).nodes@ == old(self).nodes@.insert(ino, node),
    {
        self.nodes.put(ino, node);
        assert(self.tree(body) =~= old(self).tree(body).insert(ino, node.model(body)));
    }

    fn dir_at(&self, dir: Ino, Ghost(body): Ghost<Seq<u8>>) -> (names: Result<&Names, Error>)
        requires
            self.sound(),
        ensures
            match names {
                Ok(names) => model::dir_at(self.tree(body), dir) is Ok && names@ == self.tree(body)[dir].names() && names.inv(),
                Err(e) => model::dir_at(self.tree(body), dir) == Err::<(), Error>(e),
            },
    {
        match self.peek(dir, Ghost(body)) {
            None => Err(Error::NotFound),
            Some(node) => match &node.body {
                Body::Dir(names) => Ok(names),
                Body::File(_) => Err(Error::NotDir),
            },
        }
    }

    fn linked_dir_at(&self, dir: Ino, Ghost(body): Ghost<Seq<u8>>) -> (names: Result<&Names, Error>)
        requires
            self.sound(),
        ensures
            match names {
                Ok(names) => model::linked_dir_at(self.tree(body), dir) is Ok && names@ == self.tree(body)[dir].names()
                    && names.inv(),
                Err(e) => model::linked_dir_at(self.tree(body), dir) == Err::<(), Error>(e),
            },
    {
        match self.peek(dir, Ghost(body)) {
            None => Err(Error::NotFound),
            Some(node) => match &node.body {
                Body::File(_) => Err(Error::NotDir),
                Body::Dir(names) => if dir != ROOT && !node.linked(Ghost(body)) {
                    Err(Error::NotFound)
                } else {
                    Ok(names)
                },
            },
        }
    }

    pub fn size(&self, ino: Ino, Ghost(body): Ghost<Seq<u8>>) -> (size: Result<u64, Error>)
        requires
            self.inv(body),
        ensures
            match size {
                Ok(size) => model::file_at(self.tree(body), ino) is Ok && size == self.tree(body)[ino].data().len(),
                Err(e) => model::file_at(self.tree(body), ino) == Err::<(), Error>(e),
            },
    {
        self.size_of(ino, Ghost(body))
    }

    pub fn set_id(&self, ino: Ino, Ghost(body): Ghost<Seq<u8>>) -> (yes: bool)
        requires
            self.inv(body),
        ensures
            yes == (self.tree(body).contains_key(ino) && set_id(self.tree(body)[ino].meta)),
    {
        match self.peek(ino, Ghost(body)) {
            Some(node) => set_id(node.meta),
            None => false,
        }
    }

    fn size_of(&self, ino: Ino, Ghost(body): Ghost<Seq<u8>>) -> (size: Result<u64, Error>)
        requires
            self.sound(),
        ensures
            match size {
                Ok(size) => model::file_at(self.tree(body), ino) is Ok && size == self.tree(body)[ino].data().len(),
                Err(e) => model::file_at(self.tree(body), ino) == Err::<(), Error>(e),
            },
    {
        match self.peek(ino, Ghost(body)) {
            None => Err(Error::NotFound),
            Some(node) => match &node.body {
                Body::Dir(_) => Err(Error::IsDir),
                Body::File(file) => {
                    proof {
                        file.size_is_len(body);
                    }
                    Ok(file.len())
                },
            },
        }
    }

    fn add_link(&mut self, ino: Ino, at: &Link<Vec<u8>>, time: u64, by: Vol, Ghost(body): Ghost<Seq<u8>>)
        requires
            old(self).sound(),
            old(self).tree(body).contains_key(ino),
        ensures
            final(self).sound(),
            Self::keeps(old(self), final(self)),
            final(self).tree(body) == old(self).tree(body).insert(
                ino,
                model::linked(old(self).tree(body)[ino], at@, time, by),
            ),
    {
        let mut node = self.take(ino, Ghost(body));
        node.add_link(copy(at), time, by, Ghost(body));
        self.put(ino, node, Ghost(body));
        assert(self.tree(body) =~= old(self).tree(body).insert(ino, node.model(body)));
    }

    fn remove_link(&mut self, ino: Ino, at: &Link<Vec<u8>>, time: u64, by: Vol, Ghost(body): Ghost<Seq<u8>>)
        requires
            old(self).sound(),
            old(self).tree(body).contains_key(ino),
        ensures
            final(self).sound(),
            Self::keeps(old(self), final(self)),
            final(self).tree(body) == old(self).tree(body).insert(
                ino,
                model::unlinked(old(self).tree(body)[ino], at@, time, by),
            ),
    {
        let mut node = self.take(ino, Ghost(body));
        node.remove_link(at, time, by, Ghost(body));
        self.put(ino, node, Ghost(body));
        assert(self.tree(body) =~= old(self).tree(body).insert(ino, node.model(body)));
    }

    fn insert_name(&mut self, at: &Link<Vec<u8>>, ino: Ino, time: u64, by: Vol, Ghost(body): Ghost<Seq<u8>>)
        requires
            old(self).sound(),
            model::dir_at(old(self).tree(body), at.dir) is Ok,
        ensures
            final(self).sound(),
            Self::keeps(old(self), final(self)),
            final(self).tree(body) == old(self).tree(body).insert(
                at.dir,
                model::with_names(old(self).tree(body)[at.dir], old(self).tree(body)[at.dir].names().insert(at@.name, ino), time, by),
            ),
    {
        let mut dir = self.take(at.dir, Ghost(body));
        dir.insert_name(slice_to_vec(at.name.as_slice()), ino, time, by, Ghost(body));
        self.put(at.dir, dir, Ghost(body));
        assert(self.tree(body) =~= old(self).tree(body).insert(at.dir, dir.model(body)));
    }

    fn remove_name(&mut self, at: &Link<Vec<u8>>, time: u64, by: Vol, Ghost(body): Ghost<Seq<u8>>)
        requires
            old(self).sound(),
            model::dir_at(old(self).tree(body), at.dir) is Ok,
        ensures
            final(self).sound(),
            Self::keeps(old(self), final(self)),
            final(self).tree(body) == old(self).tree(body).insert(
                at.dir,
                model::with_names(old(self).tree(body)[at.dir], old(self).tree(body)[at.dir].names().remove(at@.name), time, by),
            ),
    {
        let mut dir = self.take(at.dir, Ghost(body));
        dir.remove_name(at.name.as_slice(), time, by, Ghost(body));
        self.put(at.dir, dir, Ghost(body));
        assert(self.tree(body) =~= old(self).tree(body).insert(at.dir, dir.model(body)));
    }

    fn create(&mut self, by: Vol, at: &Link<Vec<u8>>, ino: Ino, dir: bool, meta: Meta, Ghost(body): Ghost<Seq<u8>>) -> (done: Result<(), Error>)
        requires
            old(self).inv(body),
        ensures
            final(self).sound(),
            Self::keeps(old(self), final(self)),
            refines(old(self).tree(body), final(self).tree(body), done, model::create(old(self).tree(body), by, at@, ino, dir, meta)),
    {
        if !valid_name(&at.name) {
            return Err(Error::Invalid);
        }
        let names = self.linked_dir_at(at.dir, Ghost(body))?;
        if names.get(at.name.as_slice()).is_some() {
            return Err(Error::Exists);
        }
        if self.peek(ino, Ghost(body)).is_some() {
            return Err(Error::Invalid);
        }
        self.insert_name(at, ino, meta.ctime, by, Ghost(body));
        let content = if dir {
            Body::Dir(Names::new())
        } else {
            Body::File(File::new())
        };
        let ghost linked = *self;
        let mut links = Vec::new();
        links.push(copy(at));
        let node = Node { meta: born(meta, dir), links, body: content, xattrs: Xattrs::new(), owner: by };
        proof {
            entries(node.links@).to_set_ensures();
            assert(entries(node.links@)[0] == at@);
            assert(entries(node.links@).to_set() =~= set![at@]);
        }
        self.put(ino, node, Ghost(body));
        proof {
            assert forall|allowed: spec_fn(int) -> bool| linked.confined(allowed) implies #[trigger] self.confined(
                allowed,
            ) by {
                assert(self.nodes@[ino].confined(allowed));
                assert forall|i: Ino| #[trigger] self.nodes@.contains_key(i) implies self.nodes@[i].confined(
                    allowed,
                ) by {
                    if i != ino {
                        assert(linked.nodes@.contains_key(i));
                    }
                }
            }
        }
        Ok(())
    }

    fn unlink(&mut self, by: Vol, at: &Link<Vec<u8>>, time: u64, Ghost(body): Ghost<Seq<u8>>) -> (done: Result<(), Error>)
        requires
            old(self).inv(body),
        ensures
            final(self).sound(),
            Self::keeps(old(self), final(self)),
            refines(old(self).tree(body), final(self).tree(body), done, model::unlink(old(self).tree(body), by, at@, time)),
    {
        let names = self.dir_at(at.dir, Ghost(body))?;
        let Some(child) = names.get(at.name.as_slice()) else {
            return Err(Error::NotFound);
        };
        assert(model::has_entry(self.tree(body), at@));
        let Some(node) = self.peek(child, Ghost(body)) else {
            return Err(Error::NotFound);
        };
        if !node.has_no_names(Ghost(body)) {
            return Err(Error::NotEmpty);
        }
        self.remove_name(at, time, by, Ghost(body));
        self.remove_link(child, at, time, by, Ghost(body));
        Ok(())
    }

    fn under(&self, top: Ino, ino: Ino, Ghost(body): Ghost<Seq<u8>>) -> (yes: bool)
        requires
            self.inv(body),
        ensures
            yes == model::descends(self.tree(body), top, ino),
    {
        let ghost tree = self.tree(body);
        let ghost rank = choose|rank: spec_fn(Ino) -> nat| model::ranked(tree, rank);
        let mut at = ino;
        loop
            invariant
                self.sound(),
                tree == self.tree(body),
                wf(tree),
                model::ranked(tree, rank),
                model::descends(tree, top, ino) == model::descends(tree, top, at),
            decreases rank(at),
        {
            if at == top {
                assert(model::under(tree, top, at, 0));
                return true;
            }
            let up = match self.peek(at, Ghost(body)) {
                Some(node) if node.is_dir() => node.up(Ghost(body)),
                _ => None,
            };
            let Some(link) = up else {
                assert(model::parent(tree, at) is None);
                assert(forall|fuel: nat| !model::under(tree, top, at, fuel));
                return false;
            };
            proof {
                model::parent_is_link(tree, at, link@);
                model::descends_steps(tree, top, at);
            }
            at = link.dir;
        }
    }

    fn rename(&mut self, by: Vol, from: &Link<Vec<u8>>, to: &Link<Vec<u8>>, time: u64, Ghost(body): Ghost<Seq<u8>>) -> (done: Result<(), Error>)
        requires
            old(self).inv(body),
        ensures
            final(self).sound(),
            Self::keeps(old(self), final(self)),
            refines(old(self).tree(body), final(self).tree(body), done, model::rename(old(self).tree(body), by, from@, to@, time)),
    {
        if !valid_name(&to.name) {
            return Err(Error::Invalid);
        }
        let Some(moved) = self.dir_at(from.dir, Ghost(body))?.get(from.name.as_slice()) else {
            return Err(Error::NotFound);
        };
        let replaced = self.linked_dir_at(to.dir, Ghost(body))?.get(to.name.as_slice());
        if same(from, to) || replaced == Some(moved) {
            return Ok(());
        }
        assert(model::has_entry(self.tree(body), from@));
        let Some(node) = self.peek(moved, Ghost(body)) else {
            return Err(Error::NotFound);
        };
        let moving_dir = node.is_dir();
        if moving_dir && self.under(moved, to.dir, Ghost(body)) {
            return Err(Error::Invalid);
        }
        if let Some(replaced) = replaced {
            assert(model::has_entry(self.tree(body), to@));
            let Some(node) = self.peek(replaced, Ghost(body)) else {
                return Err(Error::NotFound);
            };
            if node.is_dir() != moving_dir {
                return Err(
                    if moving_dir {
                        Error::NotDir
                    } else {
                        Error::IsDir
                    },
                );
            }
            if !node.has_no_names(Ghost(body)) {
                return Err(Error::NotEmpty);
            }
            self.remove_link(replaced, to, time, by, Ghost(body));
        }
        self.remove_name(from, time, by, Ghost(body));
        self.insert_name(to, moved, time, by, Ghost(body));
        self.remove_link(moved, from, time, by, Ghost(body));
        self.add_link(moved, to, time, by, Ghost(body));
        proof {
            if let Ok(want) = model::rename(old(self).tree(body), by, from@, to@, time) {
                assert(self.tree(body) =~= want);
            }
        }
        Ok(())
    }

    fn link(&mut self, by: Vol, ino: Ino, at: &Link<Vec<u8>>, time: u64, Ghost(body): Ghost<Seq<u8>>) -> (done: Result<(), Error>)
        requires
            old(self).inv(body),
        ensures
            final(self).sound(),
            Self::keeps(old(self), final(self)),
            refines(old(self).tree(body), final(self).tree(body), done, model::link(old(self).tree(body), by, ino, at@, time)),
    {
        if !valid_name(&at.name) {
            return Err(Error::Invalid);
        }
        let names = self.linked_dir_at(at.dir, Ghost(body))?;
        if names.get(at.name.as_slice()).is_some() {
            return Err(Error::Exists);
        }
        let Some(node) = self.peek(ino, Ghost(body)) else {
            return Err(Error::NotFound);
        };
        if !node.linked(Ghost(body)) {
            return Err(Error::NotFound);
        }
        if node.is_dir() {
            return Err(Error::IsDir);
        }
        self.insert_name(at, ino, time, by, Ghost(body));
        self.add_link(ino, at, time, by, Ghost(body));
        Ok(())
    }

    fn write(&mut self, by: Vol, ino: Ino, off: u64, data: &Placed, time: u64, Ghost(body): Ghost<Seq<u8>>) -> (done:
        Result<(), Error>)
        requires
            old(self).inv(body),
            forall|r: int| 0 <= r < data.runs@.len() ==> (#[trigger] data.runs@[r]).within(body.len()),
            shaped(data.runs@),
            body.len() <= u64::MAX,
        ensures
            final(self).sound(),
            refines(
                old(self).tree(body),
                final(self).tree(body),
                done,
                model::write(old(self).tree(body), by, ino, off, joined(data.runs@, body), time),
            ),
            forall|allowed: spec_fn(int) -> bool|
                old(self).confined(allowed) && (forall|r: int, a: int|
                    #![trigger data.runs@[r], allowed(a)]
                    0 <= r < data.runs@.len() && data.runs@[r].holds(a) ==> allowed(a)) ==> #[trigger] final(self).confined(
                    allowed,
                ),
    {
        let size = self.size_of(ino, Ghost(body))?;
        proof {
            joined_len(data.runs@, body);
        }
        let len = match length(data.runs.as_slice()) {
            Some(len) if off <= FILE_MAX - len => len,
            _ => return Err(Error::TooBig),
        };
        if off % BLOCK != 0 || ((off + len) % BLOCK != 0 && off + len < size) {
            return Err(Error::Invalid);
        }
        let mut node = self.take(ino, Ghost(body));
        node.write(off, data, time, by, Ghost(body));
        self.put(ino, node, Ghost(body));
        assert(self.tree(body) =~= old(self).tree(body).insert(ino, node.model(body)));
        Ok(())
    }

    fn truncate(&mut self, by: Vol, ino: Ino, len: u64, time: u64, Ghost(body): Ghost<Seq<u8>>) -> (done: Result<(), Error>)
        requires
            old(self).inv(body),
        ensures
            final(self).sound(),
            Self::keeps(old(self), final(self)),
            refines(
                old(self).tree(body),
                final(self).tree(body),
                done,
                model::truncate(old(self).tree(body), by, ino, len, time),
            ),
    {
        self.size_of(ino, Ghost(body))?;
        if len > FILE_MAX {
            return Err(Error::TooBig);
        }
        let mut node = self.take(ino, Ghost(body));
        node.resize(len, time, by, Ghost(body));
        self.put(ino, node, Ghost(body));
        assert(self.tree(body) =~= old(self).tree(body).insert(ino, node.model(body)));
        Ok(())
    }

    fn punch(&mut self, by: Vol, ino: Ino, off: u64, len: u64, time: u64, Ghost(body): Ghost<Seq<u8>>) -> (done:
        Result<(), Error>)
        requires
            old(self).inv(body),
        ensures
            final(self).sound(),
            Self::keeps(old(self), final(self)),
            refines(
                old(self).tree(body),
                final(self).tree(body),
                done,
                model::punch(old(self).tree(body), by, ino, off, len, time),
            ),
    {
        let size = self.size_of(ino, Ghost(body))?;
        if off > FILE_MAX || len > FILE_MAX - off {
            return Err(Error::TooBig);
        }
        if (off + len) % BLOCK != 0 && off + len < size {
            return Err(Error::Invalid);
        }
        let mut node = self.take(ino, Ghost(body));
        node.punch(off, len, time, by, Ghost(body));
        self.put(ino, node, Ghost(body));
        assert(self.tree(body) =~= old(self).tree(body).insert(ino, node.model(body)));
        Ok(())
    }

    fn reserve(&mut self, by: Vol, ino: Ino, off: u64, len: u64, time: u64, Ghost(body): Ghost<Seq<u8>>) -> (done:
        Result<(), Error>)
        requires
            old(self).inv(body),
        ensures
            final(self).sound(),
            Self::keeps(old(self), final(self)),
            refines(
                old(self).tree(body),
                final(self).tree(body),
                done,
                model::reserve(old(self).tree(body), by, ino, off, len, time),
            ),
    {
        self.size_of(ino, Ghost(body))?;
        if off > FILE_MAX || len > FILE_MAX - off {
            return Err(Error::TooBig);
        }
        let mut node = self.take(ino, Ghost(body));
        node.reserve(off, len, time, by, Ghost(body));
        self.put(ino, node, Ghost(body));
        assert(self.tree(body) =~= old(self).tree(body).insert(ino, node.model(body)));
        Ok(())
    }

    fn set_meta(&mut self, by: Vol, ino: Ino, meta: Meta, Ghost(body): Ghost<Seq<u8>>) -> (done: Result<(), Error>)
        requires
            old(self).inv(body),
        ensures
            final(self).sound(),
            Self::keeps(old(self), final(self)),
            refines(old(self).tree(body), final(self).tree(body), done, model::set_meta(old(self).tree(body), by, ino, meta)),
    {
        if self.peek(ino, Ghost(body)).is_none() {
            return Err(Error::NotFound);
        }
        let mut node = self.take(ino, Ghost(body));
        node.meta = reset(node.meta, meta);
        node.owner = by;
        self.put(ino, node, Ghost(body));
        assert(self.tree(body) =~= old(self).tree(body).insert(ino, node.model(body)));
        Ok(())
    }

    fn set_xattr(&mut self, by: Vol, ino: Ino, name: &Vec<u8>, value: &Option<Vec<u8>>, time: u64, Ghost(body): Ghost<Seq<u8>>) -> (done:
        Result<(), Error>)
        requires
            old(self).inv(body),
        ensures
            final(self).sound(),
            Self::keeps(old(self), final(self)),
            refines(
                old(self).tree(body),
                final(self).tree(body),
                done,
                model::set_xattr(
                    old(self).tree(body),
                    by,
                    ino,
                    name@,
                    match value {
                        Some(value) => Some(value@),
                        None => None,
                    },
                    time,
                ),
            ),
    {
        let Some(node) = self.peek(ino, Ghost(body)) else {
            return Err(Error::NotFound);
        };
        if !valid_name(name) {
            return Err(Error::Invalid);
        }
        match value {
            Some(value) => {
                if value.len() > XATTR_MAX {
                    return Err(Error::TooBig);
                }
                let mut node = self.take(ino, Ghost(body));
                node.xattrs.set(name.as_slice(), slice_to_vec(value.as_slice()));
                node.meta.ctime = time;
                node.owner = by;
                self.put(ino, node, Ghost(body));
                assert(self.tree(body) =~= old(self).tree(body).insert(ino, node.model(body)));
            },
            None => {
                if node.xattrs.get(name.as_slice()).is_none() {
                    return Err(Error::NoXattr);
                }
                let mut node = self.take(ino, Ghost(body));
                node.xattrs.remove(name.as_slice());
                node.meta.ctime = time;
                node.owner = by;
                self.put(ino, node, Ghost(body));
                assert(self.tree(body) =~= old(self).tree(body).insert(ino, node.model(body)));
            },
        }
        Ok(())
    }

    fn reap(&mut self, ino: Ino, Ghost(body): Ghost<Seq<u8>>) -> (done: Result<(), Error>)
        requires
            old(self).inv(body),
        ensures
            final(self).sound(),
            Self::keeps(old(self), final(self)),
            refines(old(self).tree(body), final(self).tree(body), done, model::reap(old(self).tree(body), ino)),
    {
        let Some(node) = self.peek(ino, Ghost(body)) else {
            return Err(Error::NotFound);
        };
        if ino == ROOT || node.linked(Ghost(body)) {
            return Err(Error::Invalid);
        }
        if !node.has_no_names(Ghost(body)) {
            return Err(Error::NotEmpty);
        }
        self.take(ino, Ghost(body));
        Ok(())
    }

    pub fn get(&self, ino: Ino, Ghost(body): Ghost<Seq<u8>>) -> (node: Option<&Node>)
        requires
            self.inv(body),
        ensures
            match node {
                Some(node) => self.tree(body).contains_key(ino) && node.model(body) == self.tree(body)[ino],
                None => !self.tree(body).contains_key(ino),
            },
    {
        self.peek(ino, Ghost(body))
    }

    pub fn lookup(&self, dir: Ino, name: &[u8], Ghost(body): Ghost<Seq<u8>>) -> (found: Result<Ino, Error>)
        requires
            self.inv(body),
        ensures
            found == model::lookup(self.tree(body), Link { dir, name: name@ }),
    {
        self.dir_at(dir, Ghost(body))?.get(name).ok_or(Error::NotFound)
    }

    pub fn locate(
        &self,
        ino: Ino,
        off: u64,
        len: usize,
        Ghost(body): Ghost<Seq<u8>>,
        Ghost(allowed): Ghost<spec_fn(int) -> bool>,
    ) -> (found: Result<Found, Error>)
        requires
            self.inv(body),
            self.confined(allowed),
            body.len() <= u64::MAX,
            forall|a: int| #[trigger] allowed(a) ==> 0 <= a < body.len(),
        ensures
            match found {
                Ok(found) => {
                    &&& model::read(self.tree(body), ino, off as nat, len as nat) == Ok::<Seq<u8>, Error>(
                        gathered(found.pieces@, body),
                    )
                    &&& fits(found.pieces@, body.len())
                    &&& gathered(found.pieces@, body).len() <= len
                    &&& drawn_from(found.pieces@, allowed)
                },
                Err(e) => model::read(self.tree(body), ino, off as nat, len as nat) == Err::<Seq<u8>, Error>(e),
            },
    {
        match self.peek(ino, Ghost(body)) {
            None => Err(Error::NotFound),
            Some(node) => match &node.body {
                Body::Dir(_) => Err(Error::IsDir),
                Body::File(file) => Ok(file.locate(off, len, Ghost(body), Ghost(allowed))),
            },
        }
    }

    /// shares nodes until either changes
    pub fn fork(&self) -> (fs: Fs)
        ensures
            fs == *self,
    {
        Fs { nodes: self.nodes.fork() }
    }

    /// shared parts not walked
    pub fn equals(&self, other: &Fs, Ghost(body): Ghost<Seq<u8>>) -> (eq: bool)
        requires
            self.inv(body),
            other.inv(body),
        ensures
            eq ==> self.tree(body) == other.tree(body),
    {
        let eq = self.nodes.alike(&other.nodes);
        proof {
            if eq {
                let (a, b) = (self.tree(body), other.tree(body));
                assert(a.dom() =~= b.dom());
                assert forall|i: Ino| a.contains_key(i) implies model::same_but_names(#[trigger] a[i], b[i]) by {
                    assert(self.nodes@[i].alike(&other.nodes@[i]));
                }
                model::links_determine_names(a, b);
            }
        }
        eq
    }

    /// since-fork compare: time in what changed
    pub fn equals_since(&self, was: &Fs, other: &Fs, other_was: &Fs, Ghost(body): Ghost<Seq<u8>>) -> (eq: bool)
        requires
            self.inv(body),
            was.inv(body),
            other.inv(body),
            other_was.inv(body),
            was.tree(body) == other_was.tree(body),
        ensures
            eq ==> self.tree(body) == other.tree(body),
    {
        proof {
            let (x, y) = (was.tree(body), other_was.tree(body));
            assert(was.nodes@.dom() =~= x.dom());
            assert(other_was.nodes@.dom() =~= y.dom());
            assert forall|i: Ino| was.nodes@.contains_key(i) implies model::same_but_names(
                (#[trigger] was.nodes@[i]).model(body),
                other_was.nodes@[i].model(body),
            ) by {
                assert(x[i] == y[i]);
            }
        }
        let eq = self.nodes.alike_since(&was.nodes, &other.nodes, &other_was.nodes, Ghost(body));
        proof {
            if eq {
                let (a, b) = (self.tree(body), other.tree(body));
                assert(a.dom() =~= b.dom());
                assert forall|i: Ino| a.contains_key(i) implies model::same_but_names(#[trigger] a[i], b[i]) by {
                    assert(model::same_but_names(self.nodes@[i].model(body), other.nodes@[i].model(body)));
                }
                model::links_determine_names(a, b);
            }
        }
        eq
    }

    pub fn apply(&mut self, e: &StoredEdit, by: Vol, Ghost(body): Ghost<Seq<u8>>) -> (done: Result<(), Error>)
        requires
            old(self).inv(body),
            crate::stored::edit_within(e@, body.len()),
            shaped(crate::stored::edit_runs(e@)),
            body.len() <= u64::MAX,
        ensures
            final(self).inv(body),
            refines(
                old(self).tree(body),
                final(self).tree(body),
                done,
                model::edit(old(self).tree(body), by, resolve_edit(e@, body)),
            ),
            forall|allowed: spec_fn(int) -> bool|
                old(self).confined(allowed) && edit_covered(e@, allowed) ==> #[trigger] final(self).confined(allowed),
    {
        let done = match e {
            Edit::Create { at, ino, dir, meta } => self.create(by, at, *ino, *dir, *meta, Ghost(body)),
            Edit::Unlink { at, time } => self.unlink(by, at, *time, Ghost(body)),
            Edit::Rename { from, to, time } => self.rename(by, from, to, *time, Ghost(body)),
            Edit::Link { ino, at, time } => self.link(by, *ino, at, *time, Ghost(body)),
            Edit::Write { ino, off, data, time } => self.write(by, *ino, *off, data, *time, Ghost(body)),
            Edit::Truncate { ino, len, time } => self.truncate(by, *ino, *len, *time, Ghost(body)),
            Edit::Punch { ino, off, len, time } => self.punch(by, *ino, *off, *len, *time, Ghost(body)),
            Edit::Reserve { ino, off, len, time } => self.reserve(by, *ino, *off, *len, *time, Ghost(body)),
            Edit::SetMeta { ino, meta } => self.set_meta(by, *ino, *meta, Ghost(body)),
            Edit::SetXattr { ino, name, value, time } => self.set_xattr(by, *ino, name, value, *time, Ghost(body)),
            Edit::Reap { ino } => self.reap(*ino, Ghost(body)),
        };
        proof {
            edit_preserves_wf(old(self).tree(body), by, resolve_edit(e@, body));
            edit_preserves_acyclic(old(self).tree(body), by, resolve_edit(e@, body));
        }
        done
    }
}

/// None: longer than a file
fn length(runs: &[Extent]) -> (len: Option<u64>)
    ensures
        match len {
            Some(len) => len == total(runs@) <= FILE_MAX,
            None => total(runs@) > FILE_MAX,
        },
{
    let (mut k, mut len): (usize, u64) = (0, 0);
    while k < runs.len()
        invariant
            k <= runs@.len(),
            len == total(runs@.take(k as int)) <= FILE_MAX,
        decreases runs@.len() - k,
    {
        proof {
            total_grows(runs@, k as int);
            total_grows(runs@, k + 1);
        }
        if runs[k].len > FILE_MAX - len {
            return None;
        }
        len += runs[k].len;
        k += 1;
    }
    proof {
        assert(runs@.take(0) =~= Seq::<Extent>::empty());
        assert(runs@.take(k as int) =~= runs@);
    }
    Some(len)
}

} // verus!
impl Fs {
    pub fn nodes(&self) -> &Nodes {
        &self.nodes
    }
}
