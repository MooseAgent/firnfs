//! refines `model::Space`

#[cfg(verus_keep_ghost)]
use super::fs::refines;
use super::fs::Fs;
#[cfg(verus_keep_ghost)]
use crate::disk::below;
use crate::disk::Found;
#[cfg(verus_keep_ghost)]
use crate::disk::{drawn_from, fits, gathered};
#[cfg(verus_keep_ghost)]
use crate::model::{self, apply_preserves_sound, init, init_sound, sound, tree_of, Link, Space};
use crate::model::{Error, Ino, Op, Vol, SCRATCH};
use crate::stored::StoredOp;
#[cfg(verus_keep_ghost)]
use crate::stored::{covered, resolve, within};
use std::collections::BTreeMap;
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::std_specs::btree::btree_map_inv;

verus! {

broadcast use vstd::std_specs::btree::group_btree_axioms;

pub struct Volume {
    pub fs: Fs,
    pub sealed: bool,
    pub parent: Vol,
}

impl Volume {
    pub open spec fn model(&self, body: Seq<u8>) -> model::Volume {
        model::Volume { tree: self.fs.tree(body), sealed: self.sealed, parent: self.parent }
    }
}

pub struct Volumes {
    vols: BTreeMap<Vol, Volume>,
    /// walk order. may hold dropped names
    ids: Vec<Vol>,
}

/// keeps order: parent ahead of forks
fn forget(ids: &mut Vec<Vol>, vol: Vol)
    ensures
        forall|v: Vol| v != vol && old(ids)@.contains(v) ==> #[trigger] final(ids)@.contains(v),
{
    let mut k = 0;
    while k < ids.len()
        invariant
            k <= ids.len(),
            *ids == *old(ids),
        decreases ids.len() - k,
    {
        if ids[k] == vol {
            let ghost before = ids@;
            ids.remove(k);
            assert forall|v: Vol| v != vol && before.contains(v) implies #[trigger] ids@.contains(v) by {
                let j = choose|j: int| 0 <= j < before.len() && before[j] == v;
                if j < k {
                    assert(ids@[j] == v);
                } else {
                    assert(ids@[j - 1] == v);
                }
            }
            return ;
        }
        k += 1;
    }
}

impl Volumes {
    pub closed spec fn space(&self, body: Seq<u8>) -> Space {
        self.vols@.map_values(|v: Volume| v.model(body))
    }

    pub closed spec fn inv(&self, body: Seq<u8>) -> bool {
        &&& btree_map_inv(&self.vols)
        &&& forall|v: Vol| #[trigger]
            self.vols@.contains_key(v) ==> self.vols@[v].fs.inv(body) && self.ids@.contains(v)
        &&& sound(self.space(body))
    }

    pub closed spec fn confined(&self, allowed: spec_fn(int) -> bool) -> bool {
        forall|v: Vol| #[trigger] self.vols@.contains_key(v) ==> self.vols@[v].fs.confined(allowed)
    }

    pub proof fn space_depends_on_confined(&self, allowed: spec_fn(int) -> bool, a: Seq<u8>, b: Seq<u8>)
        requires
            self.confined(allowed),
            forall|i: int| allowed(i) ==> a[i] == b[i],
        ensures
            self.space(a) == self.space(b),
            self.inv(a) == self.inv(b),
    {
        assert forall|v: Vol| #[trigger] self.vols@.contains_key(v) implies self.vols@[v].fs.tree(a)
            == self.vols@[v].fs.tree(b) && self.vols@[v].fs.inv(a) == self.vols@[v].fs.inv(b) by {
            self.vols@[v].fs.tree_depends_on_confined(allowed, a, b);
        }
        assert(self.space(a) =~= self.space(b));
    }

    pub proof fn confined_weakens(&self, a: spec_fn(int) -> bool, b: spec_fn(int) -> bool)
        requires
            self.confined(a),
            forall|i: int| #![trigger a(i)] a(i) ==> b(i),
        ensures
            self.confined(b),
    {
        assert forall|v: Vol| #[trigger] self.vols@.contains_key(v) implies self.vols@[v].fs.confined(b) by {
            self.vols@[v].fs.confined_weakens(a, b);
        }
    }

    pub fn new() -> (out: Volumes)
        ensures
            forall|body: Seq<u8>| #[trigger] out.inv(body) && out.space(body) == init(),
            forall|allowed: spec_fn(int) -> bool| #[trigger] out.confined(allowed),
    {
        let scratch = Volume { fs: Fs::new(), sealed: true, parent: SCRATCH };
        let mut vols = BTreeMap::new();
        vols.insert(SCRATCH, scratch);
        let mut ids = Vec::new();
        ids.push(SCRATCH);
        let out = Volumes { vols, ids };
        proof {
            init_sound();
            assert forall|body: Seq<u8>| #[trigger] out.inv(body) && out.space(body) == init() by {
                assert(scratch.fs.inv(body));
                assert(out.vols@ =~= Map::empty().insert(SCRATCH, scratch));
                assert(out.space(body) =~= init());
                assert(out.ids@[0] == SCRATCH);
            }
        }
        out
    }

    /// shares nodes until either changes
    pub fn copy(&self, Ghost(body): Ghost<Seq<u8>>) -> (out: Volumes)
        requires
            self.inv(body),
        ensures
            out.inv(body),
            out.space(body) == self.space(body),
    {
        let mut vols: BTreeMap<Vol, Volume> = BTreeMap::new();
        let mut ids: Vec<Vol> = Vec::with_capacity(self.ids.len());
        while ids.len() < self.ids.len()
            invariant
                btree_map_inv(&self.vols),
                btree_map_inv(&vols),
                ids@ == self.ids@.take(ids@.len() as int),
                ids@.len() <= self.ids@.len(),
                forall|v: Vol| #[trigger]
                    vols@.contains_key(v) ==> self.vols@.contains_key(v) && vols@[v] == self.vols@[v],
                forall|v: Vol| ids@.contains(v) && self.vols@.contains_key(v) ==> #[trigger] vols@.contains_key(v),
            decreases self.ids@.len() - ids@.len(),
        {
            let vol = self.ids[ids.len()];
            if let Some(volume) = self.vols.get(&vol) {
                let copy = Volume { fs: volume.fs.fork(), sealed: volume.sealed, parent: volume.parent };
                assert(copy == *volume);
                vols.insert(vol, copy);
            }
            ids.push(vol);
            assert(ids@ =~= self.ids@.take(ids@.len() as int));
        }
        assert(ids@ =~= self.ids@);
        assert(vols@ =~= self.vols@);
        Volumes { vols, ids }
    }

    pub fn get(&self, vol: Vol, Ghost(body): Ghost<Seq<u8>>) -> (found: Option<&Volume>)
        requires
            self.inv(body),
        ensures
            match found {
                Some(v) => self.space(body).contains_key(vol) && self.space(body)[vol] == v.model(body) && v.fs.inv(
                    body,
                ) && forall|allowed: spec_fn(int) -> bool| self.confined(allowed) ==> #[trigger] v.fs.confined(allowed),
                None => !self.space(body).contains_key(vol),
            },
    {
        self.vols.get(&vol)
    }

    pub fn lookup(&self, vol: Vol, dir: Ino, name: &[u8], Ghost(body): Ghost<Seq<u8>>) -> (found: Result<Ino, Error>)
        requires
            self.inv(body),
        ensures
            found == match tree_of(self.space(body), vol) {
                Ok(tree) => model::lookup(tree, Link { dir, name: name@ }),
                Err(e) => Err(e),
            },
    {
        match self.get(vol, Ghost(body)) {
            Some(v) => v.fs.lookup(dir, name, Ghost(body)),
            None => Err(Error::NotFound),
        }
    }

    pub fn size(&self, vol: Vol, ino: Ino, Ghost(body): Ghost<Seq<u8>>) -> (size: Result<u64, Error>)
        requires
            self.inv(body),
        ensures
            match size {
                Ok(size) => (tree_of(self.space(body), vol) matches Ok(tree) && model::file_at(tree, ino) is Ok
                    && size == tree[ino].data().len()),
                Err(e) => match tree_of(self.space(body), vol) {
                    Ok(tree) => model::file_at(tree, ino) == Err::<(), Error>(e),
                    Err(gone) => e == gone,
                },
            },
    {
        match self.get(vol, Ghost(body)) {
            Some(v) => v.fs.size(ino, Ghost(body)),
            None => Err(Error::NotFound),
        }
    }

    pub fn open(&self, vol: Vol, Ghost(body): Ghost<Seq<u8>>) -> (open: Result<(), Error>)
        requires
            self.inv(body),
        ensures
            open == model::open_at(self.space(body), vol),
    {
        match self.get(vol, Ghost(body)) {
            Some(v) if v.sealed => Err(Error::ReadOnly),
            Some(_) => Ok(()),
            None => Err(Error::NotFound),
        }
    }

    pub fn lends(&self, vol: Vol, ino: Ino, Ghost(body): Ghost<Seq<u8>>) -> (yes: bool)
        requires
            self.inv(body),
        ensures
            yes == model::lends(self.space(body), vol, ino),
    {
        match self.get(vol, Ghost(body)) {
            Some(v) => v.fs.set_id(ino, Ghost(body)),
            None => false,
        }
    }

    pub fn locate(
        &self,
        vol: Vol,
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
            match (found, tree_of(self.space(body), vol)) {
                (Ok(found), Ok(tree)) => {
                    &&& model::read(tree, ino, off as nat, len as nat) == Ok::<Seq<u8>, Error>(
                        gathered(found.pieces@, body),
                    )
                    &&& fits(found.pieces@, body.len())
                    &&& gathered(found.pieces@, body).len() <= len
                    &&& drawn_from(found.pieces@, allowed)
                },
                (Err(e), Ok(tree)) => model::read(tree, ino, off as nat, len as nat) == Err::<Seq<u8>, Error>(e),
                (Err(e), Err(gone)) => e == gone,
                (Ok(_), Err(_)) => false,
            },
    {
        match self.get(vol, Ghost(body)) {
            Some(v) => v.fs.locate(ino, off, len, Ghost(body), Ghost(allowed)),
            None => Err(Error::NotFound),
        }
    }

    fn parent(&self, vol: Vol, Ghost(body): Ghost<Seq<u8>>) -> (parent: Option<Vol>)
        requires
            self.inv(body),
        ensures
            match parent {
                Some(parent) => self.space(body).contains_key(vol) && self.space(body)[vol].parent == parent,
                None => !self.space(body).contains_key(vol),
            },
    {
        match self.vols.get(&vol) {
            Some(v) => Some(v.parent),
            None => None,
        }
    }

    fn has_fork(&self, vol: Vol, Ghost(body): Ghost<Seq<u8>>) -> (yes: bool)
        requires
            self.inv(body),
        ensures
            yes == model::has_fork(self.space(body), vol),
    {
        let ghost space = self.space(body);
        let mut k = 0;
        while k < self.ids.len()
            invariant
                k <= self.ids.len(),
                self.inv(body),
                space == self.space(body),
                forall|j: int|
                    0 <= j < k ==> !(space.contains_key(#[trigger] self.ids@[j]) && self.ids@[j] != vol
                        && space[self.ids@[j]].parent == vol),
            decreases self.ids.len() - k,
        {
            let id = self.ids[k];
            if id != vol && self.parent(id, Ghost(body)) == Some(vol) {
                return true;
            }
            k += 1;
        }
        proof {
            assert forall|kid: Vol| #[trigger] space.contains_key(kid) && kid != vol implies space[kid].parent
                != vol by {
                assert(self.vols@.contains_key(kid));
                let j = choose|j: int| 0 <= j < self.ids@.len() && self.ids@[j] == kid;
                assert(self.ids@[j] == kid);
            }
        }
        false
    }

    fn edit(&mut self, vol: Vol, e: &crate::stored::StoredEdit, Ghost(body): Ghost<Seq<u8>>) -> (done: Result<
        (),
        Error,
    >)
        requires
            old(self).inv(body),
            crate::stored::edit_within(e@, body.len()),
            crate::stored::shaped(crate::stored::edit_runs(e@)),
            body.len() <= u64::MAX,
        ensures
            final(self).inv(body),
            refines(
                old(self).space(body),
                final(self).space(body),
                done,
                model::edit_in(old(self).space(body), vol, crate::stored::resolve_edit(e@, body)),
            ),
            forall|allowed: spec_fn(int) -> bool|
                old(self).confined(allowed) && crate::stored::edit_covered(e@, allowed) ==> #[trigger] final(self).confined(allowed),
    {
        let ghost before = old(self).space(body);
        let ghost model_edit = crate::stored::resolve_edit(e@, body);
        match self.vols.get(&vol) {
            None => return Err(Error::NotFound),
            Some(v) => if v.sealed {
                return Err(Error::ReadOnly);
            },
        }
        let mut volume = self.vols.remove(&vol).unwrap();
        let ghost was = volume;
        let done = volume.fs.apply(e, vol, Ghost(body));
        self.vols.insert(vol, volume);
        proof {
            apply_preserves_sound(before, Op::Edit { vol, edit: model_edit });
            if done is Ok {
                assert(self.space(body) =~= before.insert(vol, volume.model(body)));
            } else {
                assert(self.space(body) =~= before);
            }
            assert forall|allowed: spec_fn(int) -> bool|
                old(self).confined(allowed) && crate::stored::edit_covered(e@, allowed) implies #[trigger] self.confined(
                allowed,
            ) by {
                assert forall|v: Vol| #[trigger] self.vols@.contains_key(v) implies self.vols@[v].fs.confined(
                    allowed,
                ) by {
                    if v != vol {
                        assert(old(self).vols@.contains_key(v));
                    } else {
                        assert(old(self).vols@.contains_key(vol));
                        assert(was.fs.confined(allowed));
                    }
                }
            }
            assert forall|v: Vol| #[trigger] self.vols@.contains_key(v) implies self.vols@[v].fs.inv(body)
                && self.ids@.contains(v) by {
                assert(old(self).vols@.contains_key(v));
            }
        }
        done
    }

    pub fn apply(&mut self, op: &StoredOp, Ghost(body): Ghost<Seq<u8>>) -> (done: Result<(), Error>)
        requires
            old(self).inv(body),
            within(op@, body.len()),
            crate::stored::shaped(crate::stored::runs(op@)),
            body.len() <= u64::MAX,
        ensures
            final(self).inv(body),
            refines(
                old(self).space(body),
                final(self).space(body),
                done,
                model::apply(old(self).space(body), resolve(op@, body)),
            ),
            forall|allowed: spec_fn(int) -> bool|
                old(self).confined(allowed) && covered(op@, allowed) ==> #[trigger] final(self).confined(allowed),
    {
        let ghost before = old(self).space(body);
        proof {
            apply_preserves_sound(before, resolve(op@, body));
        }
        match op {
            Op::Edit { vol, edit } => self.edit(*vol, edit, Ghost(body)),
            Op::Fork { from, to } => {
                let (from, to) = (*from, *to);
                let Some(source) = self.vols.get(&from) else {
                    return Err(Error::NotFound);
                };
                if !source.sealed || to <= from {
                    return Err(Error::Invalid);
                }
                if self.vols.contains_key(&to) {
                    return Err(Error::Exists);
                }
                let fork = Volume { fs: source.fs.fork(), sealed: false, parent: from };
                self.vols.insert(to, fork);
                self.ids.push(to);
                proof {
                    assert(self.space(body) =~= before.insert(to, fork.model(body)));
                    assert forall|v: Vol| #[trigger] self.vols@.contains_key(v) implies self.vols@[v].fs.inv(body)
                        && self.ids@.contains(v) by {
                        if v == to {
                            assert(old(self).vols@.contains_key(from));
                            assert(self.ids@.last() == to);
                        } else {
                            assert(old(self).vols@.contains_key(v));
                            let j = choose|j: int| 0 <= j < old(self).ids@.len() && old(self).ids@[j] == v;
                            assert(self.ids@[j] == v);
                        }
                    }
                    assert forall|allowed: spec_fn(int) -> bool| old(self).confined(allowed) implies #[trigger] self.confined(
                        allowed,
                    ) by {
                        assert forall|v: Vol| #[trigger] self.vols@.contains_key(v) implies self.vols@[v].fs.confined(
                            allowed,
                        ) by {
                            if v == to {
                                assert(old(self).vols@.contains_key(from));
                            } else {
                                assert(old(self).vols@.contains_key(v));
                            }
                        }
                    }
                }
                Ok(())
            },
            Op::Seal { vol } => {
                let vol = *vol;
                if !self.vols.contains_key(&vol) {
                    return Err(Error::NotFound);
                }
                let mut volume = self.vols.remove(&vol).unwrap();
                volume.sealed = true;
                self.vols.insert(vol, volume);
                proof {
                    assert(self.space(body) =~= before.insert(vol, volume.model(body)));
                    assert forall|v: Vol| #[trigger] self.vols@.contains_key(v) implies self.vols@[v].fs.inv(body)
                        && self.ids@.contains(v) by {
                        assert(old(self).vols@.contains_key(v));
                    }
                    assert forall|allowed: spec_fn(int) -> bool| old(self).confined(allowed) implies #[trigger] self.confined(
                        allowed,
                    ) by {
                        assert forall|v: Vol| #[trigger] self.vols@.contains_key(v) implies self.vols@[v].fs.confined(
                            allowed,
                        ) by {
                            assert(old(self).vols@.contains_key(v));
                        }
                    }
                }
                Ok(())
            },
            Op::Drop { vol } => {
                let vol = *vol;
                if !self.vols.contains_key(&vol) {
                    return Err(Error::NotFound);
                }
                if vol == SCRATCH {
                    return Err(Error::Invalid);
                }
                if self.has_fork(vol, Ghost(body)) {
                    return Err(Error::Busy);
                }
                self.vols.remove(&vol);
                forget(&mut self.ids, vol);
                proof {
                    assert(self.space(body) =~= before.remove(vol));
                    assert forall|v: Vol| #[trigger] self.vols@.contains_key(v) implies self.vols@[v].fs.inv(body)
                        && self.ids@.contains(v) by {
                        assert(old(self).vols@.contains_key(v));
                    }
                    assert forall|allowed: spec_fn(int) -> bool| old(self).confined(allowed) implies #[trigger] self.confined(
                        allowed,
                    ) by {
                        assert forall|v: Vol| #[trigger] self.vols@.contains_key(v) implies self.vols@[v].fs.confined(
                            allowed,
                        ) by {
                            assert(old(self).vols@.contains_key(v));
                        }
                    }
                }
                Ok(())
            },
        }
    }

    /// None if `self` lacks it. `equal`: already found same
    fn same_volume(&self, other: &Volumes, id: Vol, equal: &BTreeMap<Vol, ()>, Ghost(body): Ghost<Seq<u8>>) -> (same:
        Option<bool>)
        requires
            self.inv(body),
            other.inv(body),
            btree_map_inv(equal),
            forall|v: Vol| #[trigger]
                equal@.contains_key(v) ==> self.space(body).contains_key(v) && other.space(body).contains_key(v)
                    && self.space(body)[v] == other.space(body)[v],
        ensures
            match same {
                Some(true) => self.space(body).contains_key(id) && other.space(body).contains_key(id)
                    && self.space(body)[id] == other.space(body)[id],
                Some(false) => true,
                None => !self.space(body).contains_key(id),
            },
    {
        let Some(mine) = self.vols.get(&id) else {
            return None;
        };
        let Some(theirs) = other.vols.get(&id) else {
            return Some(false);
        };
        if mine.sealed != theirs.sealed || mine.parent != theirs.parent {
            return Some(false);
        }
        let parents = if equal.contains_key(&mine.parent) {
            match (self.vols.get(&mine.parent), other.vols.get(&mine.parent)) {
                (Some(mine), Some(theirs)) => Some((mine, theirs)),
                _ => None,
            }
        } else {
            None
        };
        let same = match parents {
            Some((was, their_was)) => {
                assert(self.space(body)[mine.parent] == other.space(body)[mine.parent]);
                mine.fs.equals_since(&was.fs, &theirs.fs, &their_was.fs, Ghost(body))
            },
            None => mine.fs.equals(&theirs.fs, Ghost(body)),
        };
        Some(same)
    }

    /// found same joins `equal`
    fn agrees(&self, other: &Volumes, id: Vol, equal: &mut BTreeMap<Vol, ()>, Ghost(body): Ghost<Seq<u8>>) -> (yes: bool)
        requires
            self.inv(body),
            other.inv(body),
            btree_map_inv(old(equal)),
            forall|v: Vol| #[trigger]
                old(equal)@.contains_key(v) ==> self.space(body).contains_key(v) && other.space(body).contains_key(v)
                    && self.space(body)[v] == other.space(body)[v],
        ensures
            btree_map_inv(final(equal)),
            forall|v: Vol| #[trigger]
                final(equal)@.contains_key(v) ==> self.space(body).contains_key(v) && other.space(body).contains_key(v)
                    && self.space(body)[v] == other.space(body)[v],
            yes && self.space(body).contains_key(id) ==> other.space(body).contains_key(id) && self.space(body)[id]
                == other.space(body)[id],
    {
        let ghost known = equal@;
        match self.same_volume(other, id, equal, Ghost(body)) {
            Some(false) => false,
            Some(true) => {
                equal.insert(id, ());
                assert forall|v: Vol| #[trigger] equal@.contains_key(v) implies v == id || known.contains_key(v) by {}
                true
            },
            None => true,
        }
    }

    /// fork of equal parent compared by its difference
    fn within(&self, other: &Volumes, Ghost(body): Ghost<Seq<u8>>) -> (yes: bool)
        requires
            self.inv(body),
            other.inv(body),
        ensures
            yes ==> forall|v: Vol| #[trigger]
                self.space(body).contains_key(v) ==> other.space(body).contains_key(v) && self.space(body)[v]
                    == other.space(body)[v],
    {
        let ghost (a, b) = (self.space(body), other.space(body));
        let mut equal: BTreeMap<Vol, ()> = BTreeMap::new();
        let mut k = 0;
        while k < self.ids.len()
            invariant
                k <= self.ids.len(),
                self.inv(body),
                other.inv(body),
                a == self.space(body),
                b == other.space(body),
                btree_map_inv(&equal),
                forall|v: Vol| #[trigger]
                    equal@.contains_key(v) ==> a.contains_key(v) && b.contains_key(v) && a[v] == b[v],
                forall|j: int|
                    0 <= j < k ==> (a.contains_key(#[trigger] self.ids@[j]) ==> b.contains_key(self.ids@[j])
                        && a[self.ids@[j]] == b[self.ids@[j]]),
            decreases self.ids.len() - k,
        {
            if !self.agrees(other, self.ids[k], &mut equal, Ghost(body)) {
                return false;
            }
            k += 1;
        }
        proof {
            assert forall|v: Vol| #[trigger] a.contains_key(v) implies b.contains_key(v) && a[v] == b[v] by {
                assert(self.vols@.contains_key(v));
                let j = choose|j: int| 0 <= j < self.ids@.len() && self.ids@[j] == v;
                assert(self.ids@[j] == v);
            }
        }
        true
    }

    pub fn equals(&self, other: &Volumes, Ghost(body): Ghost<Seq<u8>>) -> (eq: bool)
        requires
            self.inv(body),
            other.inv(body),
        ensures
            eq ==> self.space(body) == other.space(body),
    {
        let eq = self.within(other, Ghost(body)) && other.within(self, Ghost(body));
        proof {
            if eq {
                assert(self.space(body) =~= other.space(body));
            }
        }
        eq
    }
}

} // verus!
impl Volumes {
    /// rising name
    pub fn iter(&self) -> impl Iterator<Item = (Vol, &Volume)> {
        self.vols.iter().map(|(vol, volume)| (*vol, volume))
    }

    pub fn volume(&self, vol: Vol) -> Option<&Volume> {
        self.vols.get(&vol)
    }
}
