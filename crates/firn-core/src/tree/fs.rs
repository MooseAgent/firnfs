use super::file::File;
use super::names::Names;
use super::node::{copy, same, Body, Node};
#[cfg(verus_keep_ghost)]
use crate::disk::below;
use crate::disk::{Disk, Extent};
#[cfg(verus_keep_ghost)]
use crate::model::Tree;
#[cfg(verus_keep_ghost)]
use crate::model::{
    self, acyclic, apply_preserves_acyclic, apply_preserves_wf, init, init_acyclic, init_wf, wf,
};
use crate::model::{Error, Ino, Link, Meta, Op, BLOCK, FILE_MAX, NAME_MAX, ROOT};
use crate::stored::StoredOp;
#[cfg(verus_keep_ghost)]
use crate::stored::{covered, resolve};
use std::collections::BTreeMap;
use vstd::prelude::*;
use vstd::slice::slice_to_vec;
#[cfg(verus_keep_ghost)]
use vstd::std_specs::btree::btree_map_inv;

verus! {

broadcast use vstd::std_specs::btree::group_btree_axioms;

/// `got` and `post` are what the model prescribes: the new tree on success,
/// the same error and an unchanged tree on failure.
pub open spec fn refines(pre: Tree, post: Tree, got: Result<(), Error>, want: Result<Tree, Error>) -> bool {
    match want {
        Ok(tree) => got is Ok && post == tree,
        Err(e) => got == Err::<(), Error>(e) && post == pre,
    }
}

pub struct Fs {
    nodes: BTreeMap<Ino, Node>,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum ReadError {
    Fs(Error),
    Io,
}

fn valid_name(name: &Vec<u8>) -> (valid: bool)
    ensures
        valid == model::valid_name(name@),
{
    0 < name.len() && name.len() <= NAME_MAX
}

impl Fs {
    /// The model tree this stands for, given the device body.
    pub closed spec fn tree(&self, body: Seq<u8>) -> Tree {
        self.nodes@.map_values(|n: Node| n.model(body))
    }

    pub closed spec fn inv(&self, body: Seq<u8>) -> bool {
        self.sound() && wf(self.tree(body)) && acyclic(self.tree(body))
    }

    /// Every stored byte of every file lies at an address `allowed` accepts.
    pub closed spec fn confined(&self, allowed: spec_fn(int) -> bool) -> bool {
        forall|ino: Ino| #[trigger] self.nodes@.contains_key(ino) ==> self.nodes@[ino].confined(allowed)
    }

    /// The tree depends only on the device bytes its files are confined to.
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
        &&& btree_map_inv(&self.nodes)
        &&& forall|ino: Ino| #[trigger] self.nodes@.contains_key(ino) ==> self.nodes@[ino].inv()
    }

    pub fn new() -> (fs: Fs)
        ensures
            forall|body: Seq<u8>| #[trigger] fs.inv(body) && fs.tree(body) == init(),
            forall|allowed: spec_fn(int) -> bool| #[trigger] fs.confined(allowed),
    {
        let mut nodes = BTreeMap::new();
        nodes.insert(
            ROOT,
            Node {
                meta: Meta { mode: 0o40755, uid: 0, gid: 0, mtime: 0 },
                link: None,
                body: Body::Dir(Names::new()),
            },
        );
        let fs = Fs { nodes };
        proof {
            init_wf();
            init_acyclic();
            assert forall|body: Seq<u8>| #[trigger] fs.inv(body) && fs.tree(body) == init() by {
                assert(fs.tree(body) =~= init());
            }
        }
        fs
    }

    fn peek(&self, Ghost(body): Ghost<Seq<u8>>, ino: Ino) -> (node: Option<&Node>)
        requires
            self.sound(),
        ensures
            match node {
                Some(node) => self.tree(body).contains_key(ino) && node.model(body) == self.tree(body)[ino]
                    && node.inv() && self.nodes@.contains_key(ino) && *node == self.nodes@[ino],
                None => !self.tree(body).contains_key(ino),
            },
    {
        self.nodes.get(&ino)
    }

    fn take(&mut self, Ghost(body): Ghost<Seq<u8>>, ino: Ino) -> (node: Node)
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
        let node = self.nodes.remove(&ino).unwrap();
        assert(self.tree(body) =~= old(self).tree(body).remove(ino));
        node
    }

    fn put(&mut self, Ghost(body): Ghost<Seq<u8>>, ino: Ino, node: Node)
        requires
            old(self).sound(),
            node.inv(),
        ensures
            final(self).sound(),
            final(self).tree(body) == old(self).tree(body).insert(ino, node.model(body)),
            final(self).nodes@ == old(self).nodes@.insert(ino, node),
    {
        self.nodes.insert(ino, node);
        assert(self.tree(body) =~= old(self).tree(body).insert(ino, node.model(body)));
    }

    fn dir_at(&self, Ghost(body): Ghost<Seq<u8>>, dir: Ino) -> (names: Result<&Names, Error>)
        requires
            self.sound(),
        ensures
            match names {
                Ok(names) => model::dir_at(self.tree(body), dir) is Ok && names@ == self.tree(body)[dir].names() && names.inv(),
                Err(e) => model::dir_at(self.tree(body), dir) == Err::<(), Error>(e),
            },
    {
        match self.peek(Ghost(body), dir) {
            None => Err(Error::NotFound),
            Some(node) => match &node.body {
                Body::Dir(names) => Ok(names),
                Body::File(_) => Err(Error::NotDir),
            },
        }
    }

    fn linked_dir_at(&self, Ghost(body): Ghost<Seq<u8>>, dir: Ino) -> (names: Result<&Names, Error>)
        requires
            self.sound(),
        ensures
            match names {
                Ok(names) => model::linked_dir_at(self.tree(body), dir) is Ok && names@ == self.tree(body)[dir].names()
                    && names.inv(),
                Err(e) => model::linked_dir_at(self.tree(body), dir) == Err::<(), Error>(e),
            },
    {
        match self.peek(Ghost(body), dir) {
            None => Err(Error::NotFound),
            Some(node) => match &node.body {
                Body::File(_) => Err(Error::NotDir),
                Body::Dir(names) => if dir != ROOT && node.link.is_none() {
                    Err(Error::NotFound)
                } else {
                    Ok(names)
                },
            },
        }
    }

    pub fn size(&self, Ghost(body): Ghost<Seq<u8>>, ino: Ino) -> (size: Result<u64, Error>)
        requires
            self.inv(body),
        ensures
            match size {
                Ok(size) => model::file_at(self.tree(body), ino) is Ok && size == self.tree(body)[ino].data().len(),
                Err(e) => model::file_at(self.tree(body), ino) == Err::<(), Error>(e),
            },
    {
        self.size_of(Ghost(body), ino)
    }

    fn size_of(&self, Ghost(body): Ghost<Seq<u8>>, ino: Ino) -> (size: Result<u64, Error>)
        requires
            self.sound(),
        ensures
            match size {
                Ok(size) => model::file_at(self.tree(body), ino) is Ok && size == self.tree(body)[ino].data().len(),
                Err(e) => model::file_at(self.tree(body), ino) == Err::<(), Error>(e),
            },
    {
        match self.peek(Ghost(body), ino) {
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

    fn set_link(&mut self, Ghost(body): Ghost<Seq<u8>>, ino: Ino, link: Option<Link<Vec<u8>>>)
        requires
            old(self).sound(),
            old(self).tree(body).contains_key(ino),
        ensures
            final(self).sound(),
            Self::keeps(old(self), final(self)),
            final(self).tree(body) == old(self).tree(body).insert(
                ino,
                model::with_link(
                    old(self).tree(body)[ino],
                    match link {
                        Some(link) => Some(link@),
                        None => None,
                    },
                ),
            ),
    {
        let mut node = self.take(Ghost(body), ino);
        node.link = link;
        self.put(Ghost(body), ino, node);
        assert(self.tree(body) =~= old(self).tree(body).insert(ino, node.model(body)));
    }

    fn insert_name(&mut self, Ghost(body): Ghost<Seq<u8>>, at: &Link<Vec<u8>>, ino: Ino)
        requires
            old(self).sound(),
            model::dir_at(old(self).tree(body), at.dir) is Ok,
        ensures
            final(self).sound(),
            Self::keeps(old(self), final(self)),
            final(self).tree(body) == old(self).tree(body).insert(
                at.dir,
                model::with_names(old(self).tree(body)[at.dir], old(self).tree(body)[at.dir].names().insert(at@.name, ino)),
            ),
    {
        let mut dir = self.take(Ghost(body), at.dir);
        dir.insert_name(slice_to_vec(at.name.as_slice()), ino, Ghost(body));
        self.put(Ghost(body), at.dir, dir);
        assert(self.tree(body) =~= old(self).tree(body).insert(at.dir, dir.model(body)));
    }

    fn remove_name(&mut self, Ghost(body): Ghost<Seq<u8>>, at: &Link<Vec<u8>>)
        requires
            old(self).sound(),
            model::dir_at(old(self).tree(body), at.dir) is Ok,
        ensures
            final(self).sound(),
            Self::keeps(old(self), final(self)),
            final(self).tree(body) == old(self).tree(body).insert(
                at.dir,
                model::with_names(old(self).tree(body)[at.dir], old(self).tree(body)[at.dir].names().remove(at@.name)),
            ),
    {
        let mut dir = self.take(Ghost(body), at.dir);
        dir.remove_name(at.name.as_slice(), Ghost(body));
        self.put(Ghost(body), at.dir, dir);
        assert(self.tree(body) =~= old(self).tree(body).insert(at.dir, dir.model(body)));
    }

    fn create(&mut self, Ghost(body): Ghost<Seq<u8>>, at: &Link<Vec<u8>>, ino: Ino, dir: bool, meta: Meta) -> (done: Result<(), Error>)
        requires
            old(self).inv(body),
        ensures
            final(self).sound(),
            Self::keeps(old(self), final(self)),
            refines(old(self).tree(body), final(self).tree(body), done, model::create(old(self).tree(body), at@, ino, dir, meta)),
    {
        if !valid_name(&at.name) {
            return Err(Error::Invalid);
        }
        let names = self.linked_dir_at(Ghost(body), at.dir)?;
        if names.get(at.name.as_slice()).is_some() {
            return Err(Error::Exists);
        }
        if self.peek(Ghost(body), ino).is_some() {
            return Err(Error::Invalid);
        }
        self.insert_name(Ghost(body), at, ino);
        let content = if dir {
            Body::Dir(Names::new())
        } else {
            Body::File(File::new())
        };
        let ghost linked = *self;
        self.put(Ghost(body), ino, Node { meta, link: Some(copy(at)), body: content });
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

    fn unlink(&mut self, Ghost(body): Ghost<Seq<u8>>, at: &Link<Vec<u8>>) -> (done: Result<(), Error>)
        requires
            old(self).inv(body),
        ensures
            final(self).sound(),
            Self::keeps(old(self), final(self)),
            refines(old(self).tree(body), final(self).tree(body), done, model::unlink(old(self).tree(body), at@)),
    {
        let names = self.dir_at(Ghost(body), at.dir)?;
        let Some(child) = names.get(at.name.as_slice()) else {
            return Err(Error::NotFound);
        };
        assert(model::has_entry(self.tree(body), at@));
        let Some(node) = self.peek(Ghost(body), child) else {
            return Err(Error::NotFound);
        };
        if !node.has_no_names(Ghost(body)) {
            return Err(Error::NotEmpty);
        }
        self.remove_name(Ghost(body), at);
        self.set_link(Ghost(body), child, None);
        Ok(())
    }

    fn under(&self, Ghost(body): Ghost<Seq<u8>>, top: Ino, ino: Ino) -> (yes: bool)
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
                model::ranked(tree, rank),
                model::descends(tree, top, ino) == model::descends(tree, top, at),
            decreases rank(at),
        {
            if at == top {
                assert(model::under(tree, top, at, 0));
                return true;
            }
            let Some(Node { link: Some(link), .. }) = self.peek(Ghost(body), at) else {
                assert(model::parent(tree, at) is None);
                assert(forall|fuel: nat| !model::under(tree, top, at, fuel));
                return false;
            };
            proof {
                model::descends_steps(tree, top, at);
            }
            at = link.dir;
        }
    }

    fn rename(&mut self, Ghost(body): Ghost<Seq<u8>>, from: &Link<Vec<u8>>, to: &Link<Vec<u8>>) -> (done: Result<(), Error>)
        requires
            old(self).inv(body),
        ensures
            final(self).sound(),
            Self::keeps(old(self), final(self)),
            refines(old(self).tree(body), final(self).tree(body), done, model::rename(old(self).tree(body), from@, to@)),
    {
        if !valid_name(&to.name) {
            return Err(Error::Invalid);
        }
        let Some(moved) = self.dir_at(Ghost(body), from.dir)?.get(from.name.as_slice()) else {
            return Err(Error::NotFound);
        };
        let replaced = self.linked_dir_at(Ghost(body), to.dir)?.get(to.name.as_slice());
        if same(from, to) {
            return Ok(());
        }
        assert(model::has_entry(self.tree(body), from@));
        let Some(node) = self.peek(Ghost(body), moved) else {
            return Err(Error::NotFound);
        };
        let moving_dir = node.is_dir();
        if moving_dir && self.under(Ghost(body), moved, to.dir) {
            return Err(Error::Invalid);
        }
        if let Some(replaced) = replaced {
            assert(model::has_entry(self.tree(body), to@));
            let Some(node) = self.peek(Ghost(body), replaced) else {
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
            self.set_link(Ghost(body), replaced, None);
        }
        self.remove_name(Ghost(body), from);
        self.insert_name(Ghost(body), to, moved);
        self.set_link(Ghost(body), moved, Some(copy(to)));
        Ok(())
    }

    fn write(&mut self, Ghost(body): Ghost<Seq<u8>>, ino: Ino, off: u64, at: Extent, mtime: u64) -> (done: Result<
        (),
        Error,
    >)
        requires
            old(self).inv(body),
            at.within(body.len()),
            body.len() <= u64::MAX,
        ensures
            final(self).sound(),
            refines(
                old(self).tree(body),
                final(self).tree(body),
                done,
                model::write(old(self).tree(body), ino, off, at.of(body), mtime),
            ),
            forall|allowed: spec_fn(int) -> bool|
                old(self).confined(allowed) && (forall|i: int|
                    at.addr <= i < at.addr + at.len ==> #[trigger] allowed(i)) ==> #[trigger] final(self).confined(
                    allowed,
                ),
    {
        let size = self.size_of(Ghost(body), ino)?;
        if at.len > FILE_MAX || off > FILE_MAX - at.len {
            return Err(Error::TooBig);
        }
        if off % BLOCK != 0 || ((off + at.len) % BLOCK != 0 && off + at.len < size) {
            return Err(Error::Invalid);
        }
        let mut node = self.take(Ghost(body), ino);
        node.write(off, at, mtime, Ghost(body));
        self.put(Ghost(body), ino, node);
        assert(self.tree(body) =~= old(self).tree(body).insert(ino, node.model(body)));
        Ok(())
    }

    fn truncate(&mut self, Ghost(body): Ghost<Seq<u8>>, ino: Ino, len: u64, mtime: u64) -> (done: Result<(), Error>)
        requires
            old(self).inv(body),
        ensures
            final(self).sound(),
            Self::keeps(old(self), final(self)),
            refines(
                old(self).tree(body),
                final(self).tree(body),
                done,
                model::truncate(old(self).tree(body), ino, len, mtime),
            ),
    {
        let size = self.size_of(Ghost(body), ino)?;
        if len > FILE_MAX {
            return Err(Error::TooBig);
        }
        if len % BLOCK != 0 && len < size {
            return Err(Error::Invalid);
        }
        let mut node = self.take(Ghost(body), ino);
        node.resize(len, mtime, Ghost(body));
        self.put(Ghost(body), ino, node);
        assert(self.tree(body) =~= old(self).tree(body).insert(ino, node.model(body)));
        Ok(())
    }

    fn set_meta(&mut self, Ghost(body): Ghost<Seq<u8>>, ino: Ino, meta: Meta) -> (done: Result<(), Error>)
        requires
            old(self).inv(body),
        ensures
            final(self).sound(),
            Self::keeps(old(self), final(self)),
            refines(old(self).tree(body), final(self).tree(body), done, model::set_meta(old(self).tree(body), ino, meta)),
    {
        if self.peek(Ghost(body), ino).is_none() {
            return Err(Error::NotFound);
        }
        let mut node = self.take(Ghost(body), ino);
        node.meta = meta;
        self.put(Ghost(body), ino, node);
        assert(self.tree(body) =~= old(self).tree(body).insert(ino, node.model(body)));
        Ok(())
    }

    fn reap(&mut self, Ghost(body): Ghost<Seq<u8>>, ino: Ino) -> (done: Result<(), Error>)
        requires
            old(self).inv(body),
        ensures
            final(self).sound(),
            Self::keeps(old(self), final(self)),
            refines(old(self).tree(body), final(self).tree(body), done, model::reap(old(self).tree(body), ino)),
    {
        let Some(node) = self.peek(Ghost(body), ino) else {
            return Err(Error::NotFound);
        };
        if ino == ROOT || node.link.is_some() {
            return Err(Error::Invalid);
        }
        if !node.has_no_names(Ghost(body)) {
            return Err(Error::NotEmpty);
        }
        self.take(Ghost(body), ino);
        Ok(())
    }

    pub fn get(&self, Ghost(body): Ghost<Seq<u8>>, ino: Ino) -> (node: Option<&Node>)
        requires
            self.inv(body),
        ensures
            match node {
                Some(node) => self.tree(body).contains_key(ino) && node.model(body) == self.tree(body)[ino],
                None => !self.tree(body).contains_key(ino),
            },
    {
        self.peek(Ghost(body), ino)
    }

    pub fn lookup(&self, Ghost(body): Ghost<Seq<u8>>, dir: Ino, name: &[u8]) -> (found: Result<Ino, Error>)
        requires
            self.inv(body),
        ensures
            found == model::lookup(self.tree(body), Link { dir, name: name@ }),
    {
        self.dir_at(Ghost(body), dir)?.get(name).ok_or(Error::NotFound)
    }

    pub fn read<D: Disk>(&self, disk: &D, ino: Ino, off: u64, len: usize) -> (data: Result<Vec<u8>, ReadError>)
        requires
            self.inv(disk.model().body),
            self.confined(below(disk.model().body.len())),
        ensures
            match data {
                Ok(data) => model::read(self.tree(disk.model().body), ino, off as nat, len as nat) == Ok::<
                    Seq<u8>,
                    Error,
                >(data@),
                Err(ReadError::Fs(e)) => model::read(self.tree(disk.model().body), ino, off as nat, len as nat)
                    == Err::<Seq<u8>, Error>(e),
                Err(ReadError::Io) => true,
            },
    {
        let ghost body = disk.model().body;
        match self.peek(Ghost(body), ino) {
            None => Err(ReadError::Fs(Error::NotFound)),
            Some(node) => match &node.body {
                Body::Dir(_) => Err(ReadError::Fs(Error::IsDir)),
                Body::File(file) => match file.read(disk, off, len) {
                    Ok(data) => Ok(data),
                    Err(_) => Err(ReadError::Io),
                },
            },
        }
    }

    pub fn len(&self, Ghost(body): Ghost<Seq<u8>>) -> (len: usize)
        requires
            self.inv(body),
        ensures
            len == self.tree(body).dom().len(),
    {
        assert(self.tree(body).dom() =~= self.nodes@.dom());
        self.nodes.len()
    }

    /// Whether two trees are equal, given a superset of `other`'s inodes.
    /// `false` may be a false negative only if `candidates` repeats nothing
    /// and still misses; it is never a false positive.
    pub fn equals(&self, Ghost(body): Ghost<Seq<u8>>, other: &Fs, candidates: &Vec<Ino>) -> (eq: bool)
        requires
            self.inv(body),
            other.inv(body),
            forall|i: Ino| #[trigger] other.tree(body).contains_key(i) ==> i == ROOT || candidates@.contains(i),
        ensures
            eq ==> self.tree(body) == other.tree(body),
    {
        if self.len(Ghost(body)) != other.len(Ghost(body)) || !self.agrees_at(Ghost(body), other, ROOT) {
            return false;
        }
        let mut n = 0;
        while n < candidates.len()
            invariant
                n <= candidates.len(),
                self.sound(),
                other.sound(),
                forall|k: int| 0 <= k < n ==> Self::agree(self.tree(body), other.tree(body), #[trigger] candidates@[k]),
            decreases candidates.len() - n,
        {
            if !self.agrees_at(Ghost(body), other, candidates[n]) {
                return false;
            }
            n += 1;
        }
        proof {
            assert forall|i: Ino| other.tree(body).contains_key(i) implies Self::agree(self.tree(body), other.tree(body), i) by {
                if i != ROOT {
                    assert(candidates@.contains(i));
                    let k = choose|k: int| 0 <= k < candidates@.len() && candidates@[k] == i;
                    assert(Self::agree(self.tree(body), other.tree(body), candidates@[k]));
                }
            }
            assert(other.tree(body).dom().subset_of(self.tree(body).dom()));
            vstd::set_lib::lemma_subset_equality(other.tree(body).dom(), self.tree(body).dom());
            model::links_determine_names(self.tree(body), other.tree(body));
        }
        true
    }

    spec fn agree(a: Tree, b: Tree, ino: Ino) -> bool {
        b.contains_key(ino) ==> a.contains_key(ino) && model::same_but_names(a[ino], b[ino])
    }

    fn agrees_at(&self, Ghost(body): Ghost<Seq<u8>>, other: &Fs, ino: Ino) -> (yes: bool)
        requires
            self.sound(),
            other.sound(),
        ensures
            yes ==> Self::agree(self.tree(body), other.tree(body), ino),
    {
        match (self.peek(Ghost(body), ino), other.peek(Ghost(body), ino)) {
            (_, None) => true,
            (Some(mine), Some(theirs)) => mine.same_but_names(theirs),
            (None, Some(_)) => false,
        }
    }

    pub fn apply(&mut self, op: &StoredOp, Ghost(body): Ghost<Seq<u8>>) -> (done: Result<(), Error>)
        requires
            old(self).inv(body),
            crate::stored::extent(op@).within(body.len()),
            body.len() <= u64::MAX,
        ensures
            final(self).inv(body),
            refines(
                old(self).tree(body),
                final(self).tree(body),
                done,
                model::apply(old(self).tree(body), resolve(op@, body)),
            ),
            forall|allowed: spec_fn(int) -> bool|
                old(self).confined(allowed) && covered(op@, allowed) ==> #[trigger] final(self).confined(allowed),
    {
        let done = match op {
            Op::Create { at, ino, dir, meta } => self.create(Ghost(body), at, *ino, *dir, *meta),
            Op::Unlink { at } => self.unlink(Ghost(body), at),
            Op::Rename { from, to } => self.rename(Ghost(body), from, to),
            Op::Write { ino, off, data, mtime } => self.write(Ghost(body), *ino, *off, *data, *mtime),
            Op::Truncate { ino, len, mtime } => self.truncate(Ghost(body), *ino, *len, *mtime),
            Op::SetMeta { ino, meta } => self.set_meta(Ghost(body), *ino, *meta),
            Op::Reap { ino } => self.reap(Ghost(body), *ino),
        };
        proof {
            apply_preserves_wf(old(self).tree(body), resolve(op@, body));
            apply_preserves_acyclic(old(self).tree(body), resolve(op@, body));
        }
        done
    }
}

} // verus!
impl Fs {
    pub fn nodes(&self) -> &BTreeMap<Ino, Node> {
        &self.nodes
    }
}
