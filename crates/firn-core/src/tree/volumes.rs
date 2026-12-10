//! The volumes of a device, in memory. Refines `model::Space`.

#[cfg(verus_keep_ghost)]
use super::fs::refines;
use super::fs::{Fs, ReadError};
#[cfg(verus_keep_ghost)]
use crate::disk::below;
use crate::disk::Disk;
#[cfg(verus_keep_ghost)]
use crate::model::{self, apply_preserves_sound, init, init_sound, sound, tree_of, Link, Space};
use crate::model::{Error, Ino, Op, Vol, SCRATCH};
use crate::stored::StoredOp;
#[cfg(verus_keep_ghost)]
use crate::stored::{covered, extent, resolve};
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
    /// Every volume's name, to walk them by. May hold names of volumes
    /// that are gone.
    ids: Vec<Vol>,
}

/// Takes one `vol` out of `ids`.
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
            ids.swap_remove(k);
            assert forall|v: Vol| v != vol && before.contains(v) implies #[trigger] ids@.contains(v) by {
                let j = choose|j: int| 0 <= j < before.len() && before[j] == v;
                if j == before.len() - 1 {
                    assert(ids@[k as int] == v);
                } else {
                    assert(ids@[j] == v);
                }
            }
            return ;
        }
        k += 1;
    }
}

impl Volumes {
    /// The model volumes this stands for, given the device body.
    pub closed spec fn space(&self, body: Seq<u8>) -> Space {
        self.vols@.map_values(|v: Volume| v.model(body))
    }

    pub closed spec fn inv(&self, body: Seq<u8>) -> bool {
        &&& btree_map_inv(&self.vols)
        &&& forall|v: Vol| #[trigger]
            self.vols@.contains_key(v) ==> self.vols@[v].fs.inv(body) && self.ids@.contains(v)
        &&& sound(self.space(body))
    }

    /// Every stored byte of every file of every volume lies at an address
    /// `allowed` accepts.
    pub closed spec fn confined(&self, allowed: spec_fn(int) -> bool) -> bool {
        forall|v: Vol| #[trigger] self.vols@.contains_key(v) ==> self.vols@[v].fs.confined(allowed)
    }

    /// The volumes depend only on the device bytes their files are
    /// confined to.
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
            Some(v) => v.fs.lookup(Ghost(body), dir, name),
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
            Some(v) => v.fs.size(Ghost(body), ino),
            None => Err(Error::NotFound),
        }
    }

    pub fn read<D: Disk>(&self, disk: &D, vol: Vol, ino: Ino, off: u64, len: usize) -> (data: Result<
        Vec<u8>,
        ReadError,
    >)
        requires
            self.inv(disk.model().body),
            self.confined(below(disk.model().body.len())),
        ensures
            match (data, tree_of(self.space(disk.model().body), vol)) {
                (Ok(data), Ok(tree)) => model::read(tree, ino, off as nat, len as nat) == Ok::<Seq<u8>, Error>(
                    data@,
                ),
                (Err(ReadError::Fs(e)), Ok(tree)) => model::read(tree, ino, off as nat, len as nat) == Err::<
                    Seq<u8>,
                    Error,
                >(e),
                (Err(ReadError::Fs(e)), Err(gone)) => e == gone,
                (Err(ReadError::Io), _) => true,
                (Ok(_), Err(_)) => false,
            },
    {
        match self.get(vol, Ghost(disk.model().body)) {
            Some(v) => v.fs.read(disk, ino, off, len),
            None => Err(ReadError::Fs(Error::NotFound)),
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
            if id != vol {
                if let Some(v) = self.vols.get(&id) {
                    if v.parent == vol {
                        assert(space.contains_key(id) && space[id].parent == vol);
                        return true;
                    }
                }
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
            crate::stored::edit_extent(e@).within(body.len()),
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
            extent(op@).within(body.len()),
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

    /// Whether `other` has every volume `self` has, equal to it.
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
        let mut k = 0;
        while k < self.ids.len()
            invariant
                k <= self.ids.len(),
                self.inv(body),
                other.inv(body),
                a == self.space(body),
                b == other.space(body),
                forall|j: int|
                    0 <= j < k ==> (a.contains_key(#[trigger] self.ids@[j]) ==> b.contains_key(self.ids@[j])
                        && a[self.ids@[j]] == b[self.ids@[j]]),
            decreases self.ids.len() - k,
        {
            let id = self.ids[k];
            if let Some(mine) = self.vols.get(&id) {
                let Some(theirs) = other.vols.get(&id) else {
                    return false;
                };
                if mine.sealed != theirs.sealed || mine.parent != theirs.parent || !mine.fs.equals(
                    Ghost(body),
                    &theirs.fs,
                ) {
                    return false;
                }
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

    /// Whether the two hold the same volumes. Never a false positive.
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
    /// Every volume, by rising name.
    pub fn iter(&self) -> impl Iterator<Item = (Vol, &Volume)> {
        self.vols.iter().map(|(vol, volume)| (*vol, volume))
    }

    pub fn volume(&self, vol: Vol) -> Option<&Volume> {
        self.vols.get(&vol)
    }
}
