use super::error::StoreError;
use super::layout::Layout;
use super::marks::Marks;
#[cfg(verus_keep_ghost)]
use crate::disk::below;
#[cfg(verus_keep_ghost)]
use crate::disk::{drawn_from, fits, gathered};
use crate::disk::{Extent, Found};
#[cfg(verus_keep_ghost)]
use crate::model::{
    apply, file_at, init, lends, lookup, open_at, read, replay, tree_of, Link, Space, SpecOp,
};
use crate::model::{Error, Ino, Vol, BLOCK};
#[cfg(verus_keep_ghost)]
use crate::stored::{covered, resolve, resolve_all, resolve_depends_on_covered, runs};
use crate::stored::{SpecStoredOp, StoredOp};
use crate::tree::Volumes;
use vstd::prelude::*;

verus! {

/// volumes, and marks over every block their history names
pub struct Image {
    vols: Volumes,
    marks: Marks,
}

impl Image {
    pub closed spec fn space(&self, body: Seq<u8>) -> Space {
        self.vols.space(body)
    }

    pub closed spec fn layout(&self) -> Layout {
        self.marks.layout()
    }

    pub closed spec fn marked(&self, a: int) -> bool {
        self.marks.marked(a)
    }

    pub closed spec fn allowed(&self) -> spec_fn(int) -> bool {
        self.marks.allowed()
    }

    pub open spec fn extends(&self, old: &Image) -> bool {
        &&& self.layout() == old.layout()
        &&& forall|a: int| old.marked(a) ==> #[trigger] self.marked(a)
    }

    /// replay of `ops`. every referenced byte marked
    pub closed spec fn inv(&self, ops: Seq<SpecStoredOp>, body: Seq<u8>) -> bool {
        &&& self.marks.inv()
        &&& self.marks.layout().data_at + self.marks.layout().blocks * BLOCK <= body.len() <= u64::MAX
        &&& self.vols.inv(body)
        &&& self.vols.confined(self.marks.allowed())
        &&& replay(resolve_all(ops, body)) == Some(self.vols.space(body))
        &&& forall|i: int, r: int|
            0 <= i < ops.len() && 0 <= r < runs(ops[i]).len() ==> (#[trigger] runs(ops[i])[r]).within(body.len()) && covered(
                ops[i],
                self.marks.allowed(),
            )
    }

    pub proof fn space_is_replay(&self, ops: Seq<SpecStoredOp>, body: Seq<u8>)
        requires
            self.inv(ops, body),
        ensures
            replay(resolve_all(ops, body)) == Some(self.space(body)),
            body.len() <= u64::MAX,
            forall|a: int| self.marked(a) ==> #[trigger] self.layout().in_data(a),
            self.layout().data_at + self.layout().blocks * BLOCK <= body.len(),
            forall|a: int| #[trigger] self.allowed()(a) == self.marked(a),
            forall|i: int, r: int|
                0 <= i < ops.len() && 0 <= r < runs(ops[i]).len() ==> (#[trigger] runs(ops[i])[r]).within(body.len()) && covered(
                    ops[i],
                    self.allowed(),
                ),
    {
        assert forall|a: int| self.marked(a) implies #[trigger] self.layout().in_data(a) by {
            self.marks.marked_is_in_data(a);
        }
    }

    pub proof fn ignores_unmarked(&self, ops: Seq<SpecStoredOp>, a: Seq<u8>, b: Seq<u8>)
        requires
            self.inv(ops, a),
            a.len() == b.len(),
            forall|i: int| self.marked(i) ==> a[i] == b[i],
        ensures
            self.inv(ops, b),
            self.space(a) == self.space(b),
            resolve_all(ops, a) == resolve_all(ops, b),
    {
        self.vols.space_depends_on_confined(self.marks.allowed(), a, b);
        assert forall|i: int| 0 <= i < ops.len() implies resolve(ops[i], a) == resolve(ops[i], b) by {
            resolve_depends_on_covered(ops[i], self.marks.allowed(), a, b);
        }
        assert(resolve_all(ops, a) =~= resolve_all(ops, b));
    }

    pub fn new(layout: Layout, Ghost(body): Ghost<Seq<u8>>) -> (image: Image)
        requires
            layout.data_at + layout.blocks * BLOCK <= body.len() <= u64::MAX,
        ensures
            image.inv(Seq::empty(), body),
            image.layout() == layout,
            image.space(body) == init(),
            forall|a: int| !image.marked(a),
    {
        let image = Image { vols: Volumes::new(), marks: Marks::new(layout) };
        assert(resolve_all(Seq::empty(), body) =~= Seq::<SpecOp>::empty());
        assert(image.vols.inv(body) && image.vols.space(body) == init());
        image
    }

    pub open spec fn placed(&self, at: Extent) -> bool {
        at.len > 0 && self.layout().in_data(at.addr as int) && self.layout().in_data(at.addr + at.len - 1)
    }

    /// run was free in `old`
    pub open spec fn took(&self, old: &Image, run: Extent) -> bool {
        forall|a: int|
            #![trigger self.marked(a)]
            #![trigger old.marked(a)]
            run.holds(a) ==> !old.marked(a) && self.marked(a)
    }

    pub proof fn took_part(&self, old: &Image, run: Extent, part: Extent)
        requires
            forall|a: int|
                #![trigger self.marked(a)]
                #![trigger old.marked(a)]
                run.addr <= a < run.addr + run.len ==> !old.marked(a) && self.marked(a),
            run.addr <= part.addr,
            part.addr + part.len <= run.addr + run.len,
        ensures
            self.took(old, part),
    {
    }

    /// taken blocks are marked
    pub fn take(&mut self, want: u64, Ghost(ops): Ghost<Seq<SpecStoredOp>>, Ghost(body): Ghost<Seq<u8>>) -> (run:
        Option<Extent>)
        requires
            old(self).inv(ops, body),
            want > 0,
        ensures
            final(self).inv(ops, body),
            final(self).extends(old(self)),
            final(self).same_vols(old(self)),
            final(self).space(body) == old(self).space(body),
            run matches Some(run) ==> 0 < run.len <= want * BLOCK && run.len % BLOCK == 0 && run.within(body.len())
                && final(self).layout().in_data(run.addr as int) && final(self).layout().in_data(
                run.addr + run.len - 1,
            ),
            forall|a: int|
                #![trigger final(self).marked(a)]
                #![trigger old(self).marked(a)]
                run is Some && run.unwrap().addr <= a < run.unwrap().addr + run.unwrap().len ==> !old(self).marked(a)
                    && final(self).marked(a),
    {
        let run = self.marks.take(want);
        proof {
            self.widened(old(self), ops, body);
            if let Some(run) = run {
                let layout = self.marks.layout();
                assert(layout.in_data(run.addr + run.len - 1));
                assert(layout == old(self).marks.layout());
            }
            assert forall|a: int|
                #![trigger self.marked(a)]
                #![trigger old(self).marked(a)]
                run is Some && run.unwrap().addr <= a < run.unwrap().addr + run.unwrap().len implies !old(
                    self,
                ).marked(a) && self.marked(a) by {
                assert(self.marks.marked(a));
            }
        }
        run
    }

    proof fn widened(&self, old: &Image, ops: Seq<SpecStoredOp>, body: Seq<u8>)
        requires
            old.inv(ops, body),
            self.vols == old.vols,
            self.marks.inv(),
            self.marks.extends(&old.marks),
        ensures
            self.inv(ops, body),
    {
        self.vols.confined_weakens(old.marks.allowed(), self.marks.allowed());
        assert forall|i: int| 0 <= i < ops.len() implies covered(#[trigger] ops[i], self.marks.allowed()) by {
            assert forall|r: int, a: int|
                #![trigger runs(ops[i])[r], self.marks.allowed()(a)]
                0 <= r < runs(ops[i]).len() && runs(ops[i])[r].holds(a) implies self.marks.allowed()(a) by {
                assert(old.marks.allowed()(a));
            }
        }
    }

    pub fn absorb(&mut self, op: &StoredOp, Ghost(ops): Ghost<Seq<SpecStoredOp>>, Ghost(body): Ghost<Seq<u8>>) -> (done:
        Result<(), StoreError>)
        requires
            old(self).inv(ops, body),
        ensures
            final(self).extends(old(self)),
            match done {
                Ok(()) => {
                    &&& final(self).inv(ops.push(op@), body)
                    &&& apply(old(self).space(body), resolve(op@, body)) == Ok::<Space, Error>(final(self).space(body))
                },
                Err(e) => {
                    &&& final(self).inv(ops, body)
                    &&& final(self).space(body) == old(self).space(body)
                    &&& e matches StoreError::Fs(e) ==> apply(old(self).space(body), resolve(op@, body)) == Err::<
                        Space,
                        Error,
                    >(e)
                },
            },
    {
        let named = runs_of(op);
        let mut k: usize = 0;
        while k < named.len()
            invariant
                k <= named@.len(),
                named@ == runs(op@),
                self.inv(ops, body),
                self.extends(old(self)),
                self.vols == old(self).vols,
                forall|r: int| 0 <= r < k ==> (#[trigger] named@[r]).within(body.len()),
                forall|r: int| 0 <= r < k && r < named@.len() - 1 ==> (#[trigger] named@[r]).len % BLOCK == 0,
                forall|r: int, a: int|
                    #![trigger named@[r], self.marks.allowed()(a)]
                    0 <= r < k && named@[r].holds(a) ==> self.marks.allowed()(a),
            decreases named@.len() - k,
        {
            let at = named[k];
            let ghost before = *self;
            if (at.len == 0 && at.addr != 0) || (k + 1 < named.len() && at.len % BLOCK != 0) {
                return Err(StoreError::Corrupt);
            }
            let marked = self.marks.mark(at);
            proof {
                self.widened(&before, ops, body);
                assert forall|a: int| old(self).marked(a) implies #[trigger] self.marked(a) by {
                    assert(before.marked(a));
                }
            }
            if !marked {
                return Err(StoreError::Corrupt);
            }
            proof {
                if at.len > 0 {
                    assert(self.marks.marked(at.addr + at.len - 1));
                    self.marks.marked_is_in_data(at.addr + at.len - 1);
                }
                assert forall|r: int, a: int|
                    #![trigger named@[r], self.marks.allowed()(a)]
                    0 <= r < k + 1 && named@[r].holds(a) implies self.marks.allowed()(a) by {
                    if r < k {
                        assert(before.marks.allowed()(a));
                    } else {
                        assert(self.marks.marked(a));
                    }
                }
            }
            k += 1;
        }
        let ghost marked = *self;
        let done = self.vols.apply(op, Ghost(body));
        assert forall|a: int| old(self).marked(a) implies #[trigger] self.marked(a) by {
            assert(marked.marked(a));
        }
        if let Err(e) = done {
            return Err(StoreError::Fs(e));
        }
        proof {
            let grown = ops.push(op@);
            assert(resolve_all(grown, body).drop_last() =~= resolve_all(ops, body));
            assert(resolve_all(grown, body).last() == resolve(op@, body));
        }
        Ok(())
    }

    /// pieces name marked bytes only
    pub fn locate(
        &self,
        vol: Vol,
        ino: Ino,
        off: u64,
        len: usize,
        Ghost(ops): Ghost<Seq<SpecStoredOp>>,
        Ghost(body): Ghost<Seq<u8>>,
    ) -> (found: Result<Found, Error>)
        requires
            self.inv(ops, body),
        ensures
            match (found, tree_of(self.space(body), vol)) {
                (Ok(found), Ok(tree)) => {
                    &&& read(tree, ino, off as nat, len as nat) == Ok::<Seq<u8>, Error>(gathered(found.pieces@, body))
                    &&& fits(found.pieces@, body.len())
                    &&& gathered(found.pieces@, body).len() <= len
                    &&& drawn_from(found.pieces@, self.allowed())
                },
                (Err(e), Ok(tree)) => read(tree, ino, off as nat, len as nat) == Err::<Seq<u8>, Error>(e),
                (Err(e), Err(gone)) => e == gone,
                (Ok(_), Err(_)) => false,
            },
    {
        proof {
            assert forall|a: int| #[trigger] self.marks.allowed()(a) implies 0 <= a < body.len() by {
                self.marks.marked_is_in_data(a);
            }
        }
        self.vols.locate(vol, ino, off, len, Ghost(body), Ghost(self.marks.allowed()))
    }

    pub fn lookup(
        &self,
        vol: Vol,
        dir: Ino,
        name: &[u8],
        Ghost(ops): Ghost<Seq<SpecStoredOp>>,
        Ghost(body): Ghost<Seq<u8>>,
    ) -> (found: Result<Ino, Error>)
        requires
            self.inv(ops, body),
        ensures
            found == match tree_of(self.space(body), vol) {
                Ok(tree) => lookup(tree, Link { dir, name: name@ }),
                Err(e) => Err(e),
            },
    {
        self.vols.lookup(vol, dir, name, Ghost(body))
    }

    pub fn has_volumes(&self, vols: &Volumes, Ghost(ops): Ghost<Seq<SpecStoredOp>>, Ghost(body): Ghost<Seq<u8>>) -> (yes:
        bool)
        requires
            self.inv(ops, body),
            vols.inv(body),
        ensures
            yes ==> self.space(body) == vols.space(body),
    {
        self.vols.equals(vols, Ghost(body))
    }

    /// every block marked here is marked in `marks`
    pub fn marks_within(&self, marks: &Marks, Ghost(ops): Ghost<Seq<SpecStoredOp>>, Ghost(body): Ghost<Seq<u8>>) -> (yes:
        bool)
        requires
            self.inv(ops, body),
            marks.inv(),
        ensures
            yes ==> forall|a: int| #[trigger] self.marked(a) ==> marks.marked(a),
    {
        self.marks.within(marks)
    }

    /// shares memory until either changes
    pub fn copies(&self, Ghost(ops): Ghost<Seq<SpecStoredOp>>, Ghost(body): Ghost<Seq<u8>>) -> (out: (Volumes, Marks))
        requires
            self.inv(ops, body),
        ensures
            out.0.inv(body),
            out.0.space(body) == self.space(body),
            out.1.inv(),
            out.1.layout() == self.layout(),
            forall|a: int| #[trigger] out.1.marked(a) ==> self.marked(a),
    {
        (self.vols.copy(Ghost(body)), self.marks.copy())
    }

    /// `old`: earlier state, same volumes
    pub proof fn ignores_fresh(&self, old: &Image, ops: Seq<SpecStoredOp>, a: Seq<u8>, b: Seq<u8>)
        requires
            old.inv(ops, a),
            self.inv(ops, a),
            self.same_vols(old),
            a.len() == b.len(),
            forall|i: int| old.marked(i) ==> a[i] == b[i],
        ensures
            self.inv(ops, b),
            self.space(a) == self.space(b),
            resolve_all(ops, a) == resolve_all(ops, b),
    {
        old.ignores_unmarked(ops, a, b);
    }

    pub fn size(&self, vol: Vol, ino: Ino, Ghost(ops): Ghost<Seq<SpecStoredOp>>, Ghost(body): Ghost<Seq<u8>>) -> (size:
        Result<u64, Error>)
        requires
            self.inv(ops, body),
        ensures
            match size {
                Ok(size) => (tree_of(self.space(body), vol) matches Ok(tree) && file_at(tree, ino) is Ok && size
                    == tree[ino].data().len()),
                Err(e) => match tree_of(self.space(body), vol) {
                    Ok(tree) => file_at(tree, ino) == Err::<(), Error>(e),
                    Err(gone) => e == gone,
                },
            },
    {
        self.vols.size(vol, ino, Ghost(body))
    }

    pub fn open(&self, vol: Vol, Ghost(ops): Ghost<Seq<SpecStoredOp>>, Ghost(body): Ghost<Seq<u8>>) -> (open:
        Result<(), Error>)
        requires
            self.inv(ops, body),
        ensures
            open == open_at(self.space(body), vol),
    {
        self.vols.open(vol, Ghost(body))
    }

    pub fn lends(&self, vol: Vol, ino: Ino, Ghost(ops): Ghost<Seq<SpecStoredOp>>, Ghost(body): Ghost<Seq<u8>>) -> (yes:
        bool)
        requires
            self.inv(ops, body),
        ensures
            yes == lends(self.space(body), vol, ino),
    {
        self.vols.lends(vol, ino, Ghost(body))
    }

    pub closed spec fn same_vols(&self, other: &Image) -> bool {
        self.vols == other.vols
    }

    pub fn vols(&self) -> &Volumes {
        &self.vols
    }

    pub fn volumes(&self, Ghost(ops): Ghost<Seq<SpecStoredOp>>, Ghost(body): Ghost<Seq<u8>>) -> (vols: &Volumes)
        requires
            self.inv(ops, body),
        ensures
            vols.inv(body),
            vols.space(body) == self.space(body),
    {
        &self.vols
    }

    /// bytes a log half holds
    pub fn room(&self) -> (room: u64)
        ensures
            room == self.layout().room,
    {
        self.marks.room()
    }

    pub fn free_blocks(&self) -> u64 {
        self.marks.free()
    }
}

fn runs_of(op: &StoredOp) -> (named: &[Extent])
    ensures
        named@ == runs(op@),
{
    match op {
        crate::model::Op::Edit { edit: crate::model::Edit::Write { data, .. }, .. } => data.runs.as_slice(),
        _ => {
            let none: &[Extent] = &[];
            assert(none@ =~= Seq::<Extent>::empty());
            none
        },
    }
}

} // verus!
