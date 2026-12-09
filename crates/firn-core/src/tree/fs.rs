use super::names::Names;
use super::node::{copy, same, Body, Node};
#[cfg(verus_keep_ghost)]
use crate::model::{self, apply_preserves_wf, init, init_wf, wf};
use crate::model::{Error, Ino, Link, Meta, Op, Tree, FILE_MAX, NAME_MAX, ROOT};
use std::collections::BTreeMap;
use vstd::prelude::*;
use vstd::slice::{slice_subrange, slice_to_vec};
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

impl View for Fs {
    type V = Tree;

    closed spec fn view(&self) -> Tree {
        self.nodes@.map_values(|n: Node| n@)
    }
}

fn valid_name(name: &Vec<u8>) -> (valid: bool)
    ensures
        valid == model::valid_name(name@),
{
    0 < name.len() && name.len() <= NAME_MAX
}

impl Fs {
    pub closed spec fn inv(&self) -> bool {
        self.sound() && wf(self@)
    }

    spec fn sound(&self) -> bool {
        &&& btree_map_inv(&self.nodes)
        &&& forall|ino: Ino| #[trigger] self.nodes@.contains_key(ino) ==> self.nodes@[ino].inv()
    }

    pub fn new() -> (fs: Fs)
        ensures
            fs.inv(),
            fs@ == init(),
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
            assert(fs@ =~= init());
            init_wf();
        }
        fs
    }

    fn peek(&self, ino: Ino) -> (node: Option<&Node>)
        requires
            self.sound(),
        ensures
            match node {
                Some(node) => self@.contains_key(ino) && node@ == self@[ino] && node.inv(),
                None => !self@.contains_key(ino),
            },
    {
        self.nodes.get(&ino)
    }

    fn take(&mut self, ino: Ino) -> (node: Node)
        requires
            old(self).sound(),
            old(self)@.contains_key(ino),
        ensures
            final(self).sound(),
            final(self)@ == old(self)@.remove(ino),
            node@ == old(self)@[ino],
            node.inv(),
    {
        let node = self.nodes.remove(&ino).unwrap();
        assert(self@ =~= old(self)@.remove(ino));
        node
    }

    fn put(&mut self, ino: Ino, node: Node)
        requires
            old(self).sound(),
            node.inv(),
        ensures
            final(self).sound(),
            final(self)@ == old(self)@.insert(ino, node@),
    {
        self.nodes.insert(ino, node);
        assert(self@ =~= old(self)@.insert(ino, node@));
    }

    fn dir_at(&self, dir: Ino) -> (names: Result<&Names, Error>)
        requires
            self.sound(),
        ensures
            match names {
                Ok(names) => model::dir_at(self@, dir) is Ok && names@ == self@[dir].names() && names.inv(),
                Err(e) => model::dir_at(self@, dir) == Err::<(), Error>(e),
            },
    {
        match self.peek(dir) {
            None => Err(Error::NotFound),
            Some(node) => match &node.body {
                Body::Dir(names) => Ok(names),
                Body::File(_) => Err(Error::NotDir),
            },
        }
    }

    fn linked_dir_at(&self, dir: Ino) -> (names: Result<&Names, Error>)
        requires
            self.sound(),
        ensures
            match names {
                Ok(names) => model::linked_dir_at(self@, dir) is Ok && names@ == self@[dir].names()
                    && names.inv(),
                Err(e) => model::linked_dir_at(self@, dir) == Err::<(), Error>(e),
            },
    {
        match self.peek(dir) {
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

    fn file_at(&self, ino: Ino) -> (found: Result<(), Error>)
        requires
            self.sound(),
        ensures
            found == model::file_at(self@, ino),
    {
        match self.peek(ino) {
            None => Err(Error::NotFound),
            Some(node) => if node.is_dir() {
                Err(Error::IsDir)
            } else {
                Ok(())
            },
        }
    }

    fn set_link(&mut self, ino: Ino, link: Option<Link<Vec<u8>>>)
        requires
            old(self).sound(),
            old(self)@.contains_key(ino),
        ensures
            final(self).sound(),
            final(self)@ == old(self)@.insert(
                ino,
                model::with_link(
                    old(self)@[ino],
                    match link {
                        Some(link) => Some(link@),
                        None => None,
                    },
                ),
            ),
    {
        let mut node = self.take(ino);
        node.link = link;
        self.put(ino, node);
        assert(self@ =~= old(self)@.insert(ino, node@));
    }

    fn insert_name(&mut self, at: &Link<Vec<u8>>, ino: Ino)
        requires
            old(self).sound(),
            model::dir_at(old(self)@, at.dir) is Ok,
        ensures
            final(self).sound(),
            final(self)@ == old(self)@.insert(
                at.dir,
                model::with_names(old(self)@[at.dir], old(self)@[at.dir].names().insert(at@.name, ino)),
            ),
    {
        let mut dir = self.take(at.dir);
        dir.insert_name(slice_to_vec(at.name.as_slice()), ino);
        self.put(at.dir, dir);
        assert(self@ =~= old(self)@.insert(at.dir, dir@));
    }

    fn remove_name(&mut self, at: &Link<Vec<u8>>)
        requires
            old(self).sound(),
            model::dir_at(old(self)@, at.dir) is Ok,
        ensures
            final(self).sound(),
            final(self)@ == old(self)@.insert(
                at.dir,
                model::with_names(old(self)@[at.dir], old(self)@[at.dir].names().remove(at@.name)),
            ),
    {
        let mut dir = self.take(at.dir);
        dir.remove_name(at.name.as_slice());
        self.put(at.dir, dir);
        assert(self@ =~= old(self)@.insert(at.dir, dir@));
    }

    fn create(&mut self, at: &Link<Vec<u8>>, ino: Ino, dir: bool, meta: Meta) -> (done: Result<(), Error>)
        requires
            old(self).inv(),
        ensures
            final(self).sound(),
            refines(old(self)@, final(self)@, done, model::create(old(self)@, at@, ino, dir, meta)),
    {
        if !valid_name(&at.name) {
            return Err(Error::Invalid);
        }
        let names = self.linked_dir_at(at.dir)?;
        if names.get(at.name.as_slice()).is_some() {
            return Err(Error::Exists);
        }
        if self.peek(ino).is_some() {
            return Err(Error::Invalid);
        }
        self.insert_name(at, ino);
        let body = if dir {
            Body::Dir(Names::new())
        } else {
            Body::File(Vec::new())
        };
        self.put(ino, Node { meta, link: Some(copy(at)), body });
        Ok(())
    }

    fn unlink(&mut self, at: &Link<Vec<u8>>) -> (done: Result<(), Error>)
        requires
            old(self).inv(),
        ensures
            final(self).sound(),
            refines(old(self)@, final(self)@, done, model::unlink(old(self)@, at@)),
    {
        let names = self.dir_at(at.dir)?;
        let Some(child) = names.get(at.name.as_slice()) else {
            return Err(Error::NotFound);
        };
        assert(model::has_entry(self@, at@));
        let Some(node) = self.peek(child) else {
            return Err(Error::NotFound);
        };
        if !node.has_no_names() {
            return Err(Error::NotEmpty);
        }
        self.remove_name(at);
        self.set_link(child, None);
        Ok(())
    }

    fn rename(&mut self, from: &Link<Vec<u8>>, to: &Link<Vec<u8>>) -> (done: Result<(), Error>)
        requires
            old(self).inv(),
        ensures
            final(self).sound(),
            refines(old(self)@, final(self)@, done, model::rename(old(self)@, from@, to@)),
    {
        if !valid_name(&to.name) {
            return Err(Error::Invalid);
        }
        let Some(moved) = self.dir_at(from.dir)?.get(from.name.as_slice()) else {
            return Err(Error::NotFound);
        };
        let replaced = self.linked_dir_at(to.dir)?.get(to.name.as_slice());
        if same(from, to) {
            return Ok(());
        }
        assert(model::has_entry(self@, from@));
        let Some(node) = self.peek(moved) else {
            return Err(Error::NotFound);
        };
        let moving_dir = node.is_dir();
        if moving_dir && from.dir != to.dir {
            return Err(Error::CrossDir);
        }
        if let Some(replaced) = replaced {
            assert(model::has_entry(self@, to@));
            let Some(node) = self.peek(replaced) else {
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
            if !node.has_no_names() {
                return Err(Error::NotEmpty);
            }
            self.set_link(replaced, None);
        }
        self.remove_name(from);
        self.insert_name(to, moved);
        self.set_link(moved, Some(copy(to)));
        Ok(())
    }

    fn write(&mut self, ino: Ino, off: u64, data: &Vec<u8>, mtime: u64) -> (done: Result<(), Error>)
        requires
            old(self).inv(),
        ensures
            final(self).sound(),
            refines(old(self)@, final(self)@, done, model::write(old(self)@, ino, off, data@, mtime)),
    {
        self.file_at(ino)?;
        if data.len() as u64 > FILE_MAX || off > FILE_MAX - data.len() as u64 {
            return Err(Error::TooBig);
        }
        let mut node = self.take(ino);
        node.splice(off as usize, data.as_slice(), mtime);
        self.put(ino, node);
        assert(self@ =~= old(self)@.insert(ino, node@));
        Ok(())
    }

    fn truncate(&mut self, ino: Ino, len: u64, mtime: u64) -> (done: Result<(), Error>)
        requires
            old(self).inv(),
        ensures
            final(self).sound(),
            refines(old(self)@, final(self)@, done, model::truncate(old(self)@, ino, len, mtime)),
    {
        self.file_at(ino)?;
        if len > FILE_MAX {
            return Err(Error::TooBig);
        }
        let mut node = self.take(ino);
        node.resize(len as usize, mtime);
        self.put(ino, node);
        assert(self@ =~= old(self)@.insert(ino, node@));
        Ok(())
    }

    fn set_meta(&mut self, ino: Ino, meta: Meta) -> (done: Result<(), Error>)
        requires
            old(self).inv(),
        ensures
            final(self).sound(),
            refines(old(self)@, final(self)@, done, model::set_meta(old(self)@, ino, meta)),
    {
        if self.peek(ino).is_none() {
            return Err(Error::NotFound);
        }
        let mut node = self.take(ino);
        node.meta = meta;
        self.put(ino, node);
        assert(self@ =~= old(self)@.insert(ino, node@));
        Ok(())
    }

    fn reap(&mut self, ino: Ino) -> (done: Result<(), Error>)
        requires
            old(self).inv(),
        ensures
            final(self).sound(),
            refines(old(self)@, final(self)@, done, model::reap(old(self)@, ino)),
    {
        let Some(node) = self.peek(ino) else {
            return Err(Error::NotFound);
        };
        if ino == ROOT || node.link.is_some() {
            return Err(Error::Invalid);
        }
        if !node.has_no_names() {
            return Err(Error::NotEmpty);
        }
        self.take(ino);
        Ok(())
    }

    pub fn get(&self, ino: Ino) -> (node: Option<&Node>)
        requires
            self.inv(),
        ensures
            match node {
                Some(node) => self@.contains_key(ino) && node@ == self@[ino],
                None => !self@.contains_key(ino),
            },
    {
        self.peek(ino)
    }

    pub fn lookup(&self, dir: Ino, name: &[u8]) -> (found: Result<Ino, Error>)
        requires
            self.inv(),
        ensures
            found == model::lookup(self@, Link { dir, name: name@ }),
    {
        self.dir_at(dir)?.get(name).ok_or(Error::NotFound)
    }

    pub fn read(&self, ino: Ino, off: u64, len: usize) -> (data: Result<&[u8], Error>)
        requires
            self.inv(),
        ensures
            match data {
                Ok(data) => model::read(self@, ino, off as nat, len as nat) == Ok::<Seq<u8>, Error>(data@),
                Err(e) => model::read(self@, ino, off as nat, len as nat) == Err::<Seq<u8>, Error>(e),
            },
    {
        match self.peek(ino) {
            None => Err(Error::NotFound),
            Some(node) => match &node.body {
                Body::Dir(_) => Err(Error::IsDir),
                Body::File(data) => {
                    let start = if off < data.len() as u64 {
                        off as usize
                    } else {
                        data.len()
                    };
                    let end = if len < data.len() - start {
                        start + len
                    } else {
                        data.len()
                    };
                    Ok(slice_subrange(data.as_slice(), start, end))
                },
            },
        }
    }

    pub fn len(&self) -> (len: usize)
        requires
            self.inv(),
        ensures
            len == self@.dom().len(),
    {
        assert(self@.dom() =~= self.nodes@.dom());
        self.nodes.len()
    }

    /// Whether two trees are equal, given a superset of `other`'s inodes.
    /// `false` may be a false negative only if `candidates` repeats nothing
    /// and still misses; it is never a false positive.
    pub fn equals(&self, other: &Fs, candidates: &Vec<Ino>) -> (eq: bool)
        requires
            self.inv(),
            other.inv(),
            forall|i: Ino| #[trigger] other@.contains_key(i) ==> i == ROOT || candidates@.contains(i),
        ensures
            eq ==> self@ == other@,
    {
        if self.len() != other.len() || !self.agrees_at(other, ROOT) {
            return false;
        }
        let mut n = 0;
        while n < candidates.len()
            invariant
                n <= candidates.len(),
                self.sound(),
                other.sound(),
                forall|k: int| 0 <= k < n ==> Self::agree(self@, other@, #[trigger] candidates@[k]),
            decreases candidates.len() - n,
        {
            if !self.agrees_at(other, candidates[n]) {
                return false;
            }
            n += 1;
        }
        proof {
            assert forall|i: Ino| other@.contains_key(i) implies Self::agree(self@, other@, i) by {
                if i != ROOT {
                    assert(candidates@.contains(i));
                    let k = choose|k: int| 0 <= k < candidates@.len() && candidates@[k] == i;
                    assert(Self::agree(self@, other@, candidates@[k]));
                }
            }
            assert(other@.dom().subset_of(self@.dom()));
            vstd::set_lib::lemma_subset_equality(other@.dom(), self@.dom());
            model::links_determine_names(self@, other@);
        }
        true
    }

    spec fn agree(a: Tree, b: Tree, ino: Ino) -> bool {
        b.contains_key(ino) ==> a.contains_key(ino) && model::same_but_names(a[ino], b[ino])
    }

    fn agrees_at(&self, other: &Fs, ino: Ino) -> (yes: bool)
        requires
            self.sound(),
            other.sound(),
        ensures
            yes ==> Self::agree(self@, other@, ino),
    {
        match (self.peek(ino), other.peek(ino)) {
            (_, None) => true,
            (Some(mine), Some(theirs)) => mine.same_but_names(theirs),
            (None, Some(_)) => false,
        }
    }

    pub fn apply(&mut self, op: &Op<Vec<u8>>) -> (done: Result<(), Error>)
        requires
            old(self).inv(),
        ensures
            final(self).inv(),
            refines(old(self)@, final(self)@, done, model::apply(old(self)@, op@)),
    {
        let done = match op {
            Op::Create { at, ino, dir, meta } => self.create(at, *ino, *dir, *meta),
            Op::Unlink { at } => self.unlink(at),
            Op::Rename { from, to } => self.rename(from, to),
            Op::Write { ino, off, data, mtime } => self.write(*ino, *off, data, *mtime),
            Op::Truncate { ino, len, mtime } => self.truncate(*ino, *len, *mtime),
            Op::SetMeta { ino, meta } => self.set_meta(*ino, *meta),
            Op::Reap { ino } => self.reap(*ino),
        };
        proof {
            apply_preserves_wf(old(self)@, op@);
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
