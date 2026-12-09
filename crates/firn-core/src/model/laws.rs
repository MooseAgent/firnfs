#[cfg(verus_keep_ghost)]
use super::{op::*, state::*};
use vstd::prelude::*;

verus! {

pub proof fn init_wf()
    ensures
        wf(init()),
{
}

proof fn create_wf(t: Tree, at: Entry, ino: Ino, dir: bool, meta: Meta)
    requires
        wf(t),
    ensures
        create(t, at, ino, dir, meta) matches Ok(u) ==> wf(u),
{
    if let Ok(u) = create(t, at, ino, dir, meta) {
        assert forall|e: Entry| #[trigger] has_entry(u, e) implies u.contains_key(target(u, e))
            && u[target(u, e)].link == Some(e) by {
            if e != at {
                assert(has_entry(t, e));
            }
        }
        assert forall|i: Ino| #[trigger] u.contains_key(i) && u[i].link is Some implies has_entry(
            u,
            u[i].link.unwrap(),
        ) && target(u, u[i].link.unwrap()) == i by {
            if i != ino {
                assert(has_entry(t, t[i].link.unwrap()));
            }
        }
    }
}

proof fn unlink_wf(t: Tree, at: Entry)
    requires
        wf(t),
    ensures
        unlink(t, at) matches Ok(u) ==> wf(u),
{
    if let Ok(u) = unlink(t, at) {
        assert(has_entry(t, at));
        assert forall|e: Entry| #[trigger] has_entry(u, e) implies u.contains_key(target(u, e))
            && u[target(u, e)].link == Some(e) by {
            assert(has_entry(t, e));
        }
        assert forall|i: Ino| #[trigger] u.contains_key(i) && u[i].link is Some implies has_entry(
            u,
            u[i].link.unwrap(),
        ) && target(u, u[i].link.unwrap()) == i by {
            assert(has_entry(t, t[i].link.unwrap()));
        }
    }
}

proof fn rename_wf(t: Tree, from: Entry, to: Entry)
    requires
        wf(t),
    ensures
        rename(t, from, to) matches Ok(u) ==> wf(u),
{
    if let Ok(u) = rename(t, from, to) {
        if from != to {
            let moved = target(t, from);
            assert(has_entry(t, from));
            if has_entry(t, to) {
                assert(t[target(t, to)].link == Some(to));
            }
            assert forall|e: Entry| #[trigger] has_entry(u, e) implies u.contains_key(
                target(u, e),
            ) && u[target(u, e)].link == Some(e) by {
                if e != to {
                    assert(has_entry(t, e));
                }
            }
            assert forall|i: Ino| #[trigger] u.contains_key(i) && u[i].link is Some implies has_entry(
                u,
                u[i].link.unwrap(),
            ) && target(u, u[i].link.unwrap()) == i by {
                if i != moved {
                    assert(has_entry(t, t[i].link.unwrap()));
                }
            }
        }
    }
}

proof fn content_wf(t: Tree, ino: Ino, n: Node)
    requires
        wf(t),
        t.contains_key(ino),
        n.link == t[ino].link,
        n.names() == t[ino].names(),
        n.body is Dir == t[ino].body is Dir,
    ensures
        wf(t.insert(ino, n)),
{
    let u = t.insert(ino, n);
    assert forall|e: Entry| #[trigger] has_entry(u, e) implies u.contains_key(target(u, e))
        && u[target(u, e)].link == Some(e) by {
        assert(has_entry(t, e));
    }
    assert forall|i: Ino| #[trigger] u.contains_key(i) && u[i].link is Some implies has_entry(
        u,
        u[i].link.unwrap(),
    ) && target(u, u[i].link.unwrap()) == i by {
        assert(has_entry(t, t[i].link.unwrap()));
    }
}

proof fn reap_wf(t: Tree, ino: Ino)
    requires
        wf(t),
    ensures
        reap(t, ino) matches Ok(u) ==> wf(u),
{
    if let Ok(u) = reap(t, ino) {
        assert forall|e: Entry| #[trigger] has_entry(u, e) implies u.contains_key(target(u, e))
            && u[target(u, e)].link == Some(e) by {
            assert(has_entry(t, e));
        }
        assert forall|i: Ino| #[trigger] u.contains_key(i) && u[i].link is Some implies has_entry(
            u,
            u[i].link.unwrap(),
        ) && target(u, u[i].link.unwrap()) == i by {
            let e = t[i].link.unwrap();
            assert(has_entry(t, e));
            if e.dir == ino {
                assert(t[ino].names().dom().contains(e.name));
            }
        }
    }
}

pub proof fn apply_preserves_wf(t: Tree, op: SpecOp)
    requires
        wf(t),
    ensures
        apply(t, op) matches Ok(u) ==> wf(u),
{
    match op {
        Op::Create { at, ino, dir, meta } => create_wf(t, at, ino, dir, meta),
        Op::Unlink { at } => unlink_wf(t, at),
        Op::Rename { from, to } => rename_wf(t, from, to),
        Op::Write { ino, off, data, mtime } => if let Ok(u) = write(t, ino, off, data, mtime) {
            content_wf(t, ino, u[ino]);
        },
        Op::Truncate { ino, len, mtime } => if let Ok(u) = truncate(t, ino, len, mtime) {
            content_wf(t, ino, u[ino]);
        },
        Op::SetMeta { ino, meta } => if let Ok(u) = set_meta(t, ino, meta) {
            content_wf(t, ino, u[ino]);
        },
        Op::Reap { ino } => reap_wf(t, ino),
    }
}

/// Inodes an operation may add to the tree.
pub open spec fn created(op: SpecOp) -> Set<Ino> {
    match op {
        Op::Create { ino, .. } => set![ino],
        _ => Set::empty(),
    }
}

pub proof fn apply_adds_only_created(t: Tree, op: SpecOp)
    requires
        wf(t),
    ensures
        apply(t, op) matches Ok(u) ==> u.dom().subset_of(t.dom().union(created(op))),
{
    match op {
        Op::Unlink { at } => {
            assert(has_entry(t, at) ==> t.contains_key(target(t, at)));
        },
        Op::Rename { from, to } => {
            assert(has_entry(t, from) ==> t.contains_key(target(t, from)));
            assert(has_entry(t, to) ==> t.contains_key(target(t, to)));
        },
        _ => {},
    }
}

} // verus!
