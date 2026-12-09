use super::error::StoreError;
use super::layout::Layout;
use super::marks::Marks;
#[cfg(verus_keep_ghost)]
use crate::disk::below;
use crate::disk::{Disk, Extent};
#[cfg(verus_keep_ghost)]
use crate::model::{apply, file_at, init, lookup, read, replay, Link, SpecOp, Tree, BLOCK, ROOT};
use crate::model::{Error, Ino, Op};
#[cfg(verus_keep_ghost)]
use crate::stored::{covered, extent, resolve, resolve_all, resolve_depends_on_covered};
use crate::stored::{SpecStoredOp, StoredOp};
use crate::tree::{Fs, ReadError};
use vstd::prelude::*;

verus! {

/// A tree together with the marks that cover every block its history
/// refers to.
pub struct Image {
    fs: Fs,
    marks: Marks,
}

impl Image {
    pub closed spec fn tree(&self, body: Seq<u8>) -> Tree {
        self.fs.tree(body)
    }

    pub closed spec fn layout(&self) -> Layout {
        self.marks.layout()
    }

    pub closed spec fn marked(&self, a: int) -> bool {
        self.marks.marked(a)
    }

    /// `marked`, as a predicate value.
    pub closed spec fn allowed(&self) -> spec_fn(int) -> bool {
        self.marks.allowed()
    }

    pub open spec fn extends(&self, old: &Image) -> bool {
        &&& self.layout() == old.layout()
        &&& forall|a: int| old.marked(a) ==> #[trigger] self.marked(a)
    }

    /// The image is the replay of `ops` on a device holding `body`, and
    /// every byte `ops` and the tree refer to is marked.
    pub closed spec fn inv(&self, ops: Seq<SpecStoredOp>, body: Seq<u8>) -> bool {
        &&& self.marks.inv()
        &&& self.marks.layout().data_at + self.marks.layout().blocks * BLOCK <= body.len() <= u64::MAX
        &&& self.fs.inv(body)
        &&& self.fs.confined(self.marks.allowed())
        &&& replay(resolve_all(ops, body)) == Some(self.fs.tree(body))
        &&& forall|i: int|
            0 <= i < ops.len() ==> extent(#[trigger] ops[i]).within(body.len()) && covered(
                ops[i],
                self.marks.allowed(),
            )
    }

    pub proof fn tree_is_replay(&self, ops: Seq<SpecStoredOp>, body: Seq<u8>)
        requires
            self.inv(ops, body),
        ensures
            replay(resolve_all(ops, body)) == Some(self.tree(body)),
            body.len() <= u64::MAX,
            forall|a: int| self.marked(a) ==> #[trigger] self.layout().in_data(a),
            self.layout().data_at + self.layout().blocks * BLOCK <= body.len(),
            forall|a: int| #[trigger] self.allowed()(a) == self.marked(a),
            forall|i: int|
                0 <= i < ops.len() ==> extent(#[trigger] ops[i]).within(body.len()) && covered(
                    ops[i],
                    self.allowed(),
                ),
    {
        assert forall|a: int| self.marked(a) implies #[trigger] self.layout().in_data(a) by {
            self.marks.marked_is_in_data(a);
        }
    }

    /// Nothing about the image changes when the device changes only at
    /// unmarked addresses.
    pub proof fn ignores_unmarked(&self, ops: Seq<SpecStoredOp>, a: Seq<u8>, b: Seq<u8>)
        requires
            self.inv(ops, a),
            a.len() == b.len(),
            forall|i: int| self.marked(i) ==> a[i] == b[i],
        ensures
            self.inv(ops, b),
            self.tree(a) == self.tree(b),
            resolve_all(ops, a) == resolve_all(ops, b),
    {
        self.fs.tree_depends_on_confined(self.marks.allowed(), a, b);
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
            image.tree(body) == init(),
            forall|a: int| !image.marked(a),
    {
        let image = Image { fs: Fs::new(), marks: Marks::new(layout) };
        assert(resolve_all(Seq::empty(), body) =~= Seq::<SpecOp>::empty());
        assert(image.fs.inv(body) && image.fs.tree(body) == init());
        image
    }

    /// Takes a run of up to `want` free blocks. They become marked, so no
    /// later request gets them.
    pub fn take(&mut self, want: u64, Ghost(ops): Ghost<Seq<SpecStoredOp>>, Ghost(body): Ghost<Seq<u8>>) -> (run:
        Option<Extent>)
        requires
            old(self).inv(ops, body),
            want > 0,
        ensures
            final(self).inv(ops, body),
            final(self).extends(old(self)),
            final(self).same_fs(old(self)),
            final(self).tree(body) == old(self).tree(body),
            run matches Some(run) ==> 0 < run.len <= want * BLOCK && run.len % BLOCK == 0 && run.within(body.len()),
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
            self.fs == old.fs,
            self.marks.inv(),
            self.marks.extends(&old.marks),
        ensures
            self.inv(ops, body),
    {
        self.fs.confined_weakens(old.marks.allowed(), self.marks.allowed());
        assert forall|i: int| 0 <= i < ops.len() implies covered(#[trigger] ops[i], self.marks.allowed()) by {
            assert forall|a: int|
                extent(ops[i]).addr <= a < extent(ops[i]).addr + extent(ops[i]).len implies #[trigger] self.marks.allowed()(
                a,
            ) by {
                assert(old.marks.allowed()(a));
            }
        }
    }

    /// Applies `op` and marks the blocks it refers to.
    pub fn absorb(&mut self, op: &StoredOp, Ghost(ops): Ghost<Seq<SpecStoredOp>>, Ghost(body): Ghost<Seq<u8>>) -> (done:
        Result<(), StoreError>)
        requires
            old(self).inv(ops, body),
        ensures
            final(self).extends(old(self)),
            match done {
                Ok(()) => {
                    &&& final(self).inv(ops.push(op@), body)
                    &&& apply(old(self).tree(body), resolve(op@, body)) == Ok::<Tree, Error>(final(self).tree(body))
                },
                Err(e) => {
                    &&& final(self).inv(ops, body)
                    &&& final(self).tree(body) == old(self).tree(body)
                    &&& e matches StoreError::Fs(e) ==> apply(old(self).tree(body), resolve(op@, body)) == Err::<
                        Tree,
                        Error,
                    >(e)
                },
            },
    {
        let at = match op {
            Op::Write { data, .. } => *data,
            _ => Extent { addr: 0, len: 0 },
        };
        if at.len == 0 && at.addr != 0 {
            return Err(StoreError::Corrupt);
        }
        let marked = self.marks.mark(at);
        proof {
            self.widened(old(self), ops, body);
        }
        if !marked {
            return Err(StoreError::Corrupt);
        }
        proof {
            if at.len > 0 {
                assert(self.marks.marked(at.addr + at.len - 1));
                self.marks.marked_is_in_data(at.addr + at.len - 1);
            }
        }
        let ghost before = self.fs.tree(body);
        if let Err(e) = self.fs.apply(op, Ghost(body)) {
            return Err(StoreError::Fs(e));
        }
        proof {
            let grown = ops.push(op@);
            assert(resolve_all(grown, body).drop_last() =~= resolve_all(ops, body));
            assert(resolve_all(grown, body).last() == resolve(op@, body));
        }
        Ok(())
    }

    pub fn read<D: Disk>(
        &self,
        disk: &D,
        ino: Ino,
        off: u64,
        len: usize,
        Ghost(ops): Ghost<Seq<SpecStoredOp>>,
    ) -> (data: Result<Vec<u8>, ReadError>)
        requires
            self.inv(ops, disk.model().body),
        ensures
            match data {
                Ok(data) => read(self.tree(disk.model().body), ino, off as nat, len as nat) == Ok::<Seq<u8>, Error>(
                    data@,
                ),
                Err(ReadError::Fs(e)) => read(self.tree(disk.model().body), ino, off as nat, len as nat) == Err::<
                    Seq<u8>,
                    Error,
                >(e),
                Err(ReadError::Io) => true,
            },
    {
        proof {
            let body = disk.model().body;
            assert forall|a: int| #![trigger self.marks.allowed()(a)] self.marks.allowed()(a) implies below(
                body.len(),
            )(a) by {
                self.marks.marked_is_in_data(a);
            }
            self.fs.confined_weakens(self.marks.allowed(), below(body.len()));
        }
        self.fs.read(disk, ino, off, len)
    }

    pub fn lookup(
        &self,
        dir: Ino,
        name: &[u8],
        Ghost(ops): Ghost<Seq<SpecStoredOp>>,
        Ghost(body): Ghost<Seq<u8>>,
    ) -> (found: Result<Ino, Error>)
        requires
            self.inv(ops, body),
        ensures
            found == lookup(self.tree(body), Link { dir, name: name@ }),
    {
        self.fs.lookup(Ghost(body), dir, name)
    }

    /// Whether two images hold the same tree. `made` must list every inode
    /// of `other` but the root. Never a false positive.
    pub fn same_tree(
        &self,
        other: &Image,
        made: &Vec<Ino>,
        Ghost(mine): Ghost<Seq<SpecStoredOp>>,
        Ghost(theirs): Ghost<Seq<SpecStoredOp>>,
        Ghost(body): Ghost<Seq<u8>>,
    ) -> (eq: bool)
        requires
            self.inv(mine, body),
            other.inv(theirs, body),
            forall|i: Ino| #[trigger] other.tree(body).contains_key(i) ==> i == ROOT || made@.contains(i),
        ensures
            eq ==> self.tree(body) == other.tree(body),
    {
        proof {
            assert forall|i: Ino| #[trigger] other.fs.tree(body).contains_key(i) implies i == ROOT
                || made@.contains(i) by {
                assert(other.tree(body).contains_key(i));
            }
        }
        self.fs.equals(Ghost(body), &other.fs, made)
    }

    /// The image as it stands after the device changed only where `old`,
    /// an earlier state with the same tree, had no marks.
    pub proof fn ignores_fresh(&self, old: &Image, ops: Seq<SpecStoredOp>, a: Seq<u8>, b: Seq<u8>)
        requires
            old.inv(ops, a),
            self.inv(ops, a),
            self.same_fs(old),
            a.len() == b.len(),
            forall|i: int| old.marked(i) ==> a[i] == b[i],
        ensures
            self.inv(ops, b),
            self.tree(a) == self.tree(b),
            resolve_all(ops, a) == resolve_all(ops, b),
    {
        old.ignores_unmarked(ops, a, b);
    }

    pub fn size(&self, ino: Ino, Ghost(ops): Ghost<Seq<SpecStoredOp>>, Ghost(body): Ghost<Seq<u8>>) -> (size: Result<
        u64,
        Error,
    >)
        requires
            self.inv(ops, body),
        ensures
            match size {
                Ok(size) => file_at(self.tree(body), ino) is Ok && size == self.tree(body)[ino].data().len(),
                Err(e) => file_at(self.tree(body), ino) == Err::<(), Error>(e),
            },
    {
        self.fs.size(Ghost(body), ino)
    }

    pub closed spec fn same_fs(&self, other: &Image) -> bool {
        self.fs == other.fs
    }

    pub fn fs(&self) -> &Fs {
        &self.fs
    }

    pub fn free_blocks(&self) -> u64 {
        self.marks.free()
    }
}

} // verus!
