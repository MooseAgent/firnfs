//! No directory lies below itself, and no edit makes one.

#[cfg(verus_keep_ghost)]
use super::{edit::*, laws::*, state::*};
use vstd::prelude::*;

verus! {

/// Every linked node ranks one above its parent.
pub open spec fn ranked(t: Tree, rank: spec_fn(Ino) -> nat) -> bool {
    forall|i: Ino| #![trigger parent(t, i)] parent(t, i) matches Some(p) ==> rank(i) == rank(p) + 1
}

/// Climbing parent links from any node ends: a ranking exists, and each
/// step up lowers it.
pub open spec fn acyclic(t: Tree) -> bool {
    exists|rank: spec_fn(Ino) -> nat| ranked(t, rank)
}

pub proof fn bare_acyclic()
    ensures
        acyclic(bare()),
{
    assert(ranked(bare(), |i: Ino| 0nat));
}

proof fn same_parents(t: Tree, u: Tree)
    requires
        acyclic(t),
        forall|i: Ino| #[trigger] parent(u, i) is Some ==> parent(u, i) == parent(t, i),
    ensures
        acyclic(u),
{
    let rank = choose|rank: spec_fn(Ino) -> nat| ranked(t, rank);
    assert(ranked(u, rank));
}

proof fn under_ranks_higher(t: Tree, rank: spec_fn(Ino) -> nat, top: Ino, i: Ino, fuel: nat)
    requires
        ranked(t, rank),
        under(t, top, i, fuel),
    ensures
        rank(i) >= rank(top),
    decreases fuel,
{
    if i != top {
        under_ranks_higher(t, rank, top, parent(t, i).unwrap(), (fuel - 1) as nat);
    }
}

proof fn only_dirs_have_nodes_under(t: Tree, top: Ino, i: Ino, fuel: nat)
    requires
        wf(t),
        under(t, top, i, fuel),
        i != top,
    ensures
        t.contains_key(top) && t[top].body is Dir,
    decreases fuel,
{
    let p = parent(t, i).unwrap();
    let e = choose|e: Entry| t[i].links.contains(e);
    assert(t[i].links.contains(e));
    assert(has_entry(t, e));
    if p != top {
        only_dirs_have_nodes_under(t, top, p, (fuel - 1) as nat);
    }
}

/// Descending from `top` is the same question one link up.
pub proof fn descends_steps(t: Tree, top: Ino, i: Ino)
    requires
        parent(t, i) is Some,
        i != top,
    ensures
        descends(t, top, i) == descends(t, top, parent(t, i).unwrap()),
{
    let p = parent(t, i).unwrap();
    if descends(t, top, i) {
        let fuel = choose|fuel: nat| under(t, top, i, fuel);
        assert(under(t, top, p, (fuel - 1) as nat));
    }
    if descends(t, top, p) {
        let fuel = choose|fuel: nat| under(t, top, p, fuel);
        assert(under(t, top, i, fuel + 1));
    }
}

proof fn create_acyclic(t: Tree, by: Vol, at: Entry, ino: Ino, dir: bool, meta: Meta)
    requires
        wf(t),
        acyclic(t),
    ensures
        create(t, by, at, ino, dir, meta) matches Ok(u) ==> acyclic(u),
{
    if let Ok(u) = create(t, by, at, ino, dir, meta) {
        let rank = choose|rank: spec_fn(Ino) -> nat| ranked(t, rank);
        let grown = |i: Ino|
            if i == ino {
                rank(at.dir) + 1
            } else {
                rank(i)
            };
        assert forall|i: Ino| #![trigger parent(u, i)] parent(u, i) is Some implies grown(i) == grown(
            parent(u, i).unwrap(),
        ) + 1 by {
            if i == ino {
                assert(u[ino].links.contains(at));
                let found = choose|e: Entry| u[ino].links.contains(e);
                assert(u[ino].links.contains(found));
            } else {
                parent_follows_links(t, u, i);
                let e = choose|e: Entry| t[i].links.contains(e);
                assert(t[i].links.contains(e));
                assert(has_entry(t, e));
            }
        }
        assert(ranked(u, grown));
    }
}

/// An edit that leaves every directory its links, or takes them away,
/// leaves the parents that remain as they were.
proof fn links_only_shrink(t: Tree, u: Tree)
    requires
        wf(t),
        acyclic(t),
        forall|i: Ino|
            #[trigger] u.contains_key(i) && u[i].body is Dir ==> t.contains_key(i) && t[i].body is Dir && forall|
                e: Entry,
            |
                u[i].links.contains(e) ==> t[i].links.contains(e),
    ensures
        acyclic(u),
{
    assert forall|i: Ino| #[trigger] parent(u, i) is Some implies parent(u, i) == parent(t, i) by {
        let e = choose|e: Entry| u[i].links.contains(e);
        assert(u[i].links.contains(e));
        assert(t[i].links.contains(e));
        parent_is_link(t, i, e);
    }
    same_parents(t, u);
}

/// Moving a subtree shifts its ranks to sit one above the new parent. The
/// new parent keeps its rank because it is not in the subtree.
proof fn rename_acyclic(t: Tree, by: Vol, from: Entry, to: Entry, time: u64)
    requires
        wf(t),
        acyclic(t),
    ensures
        rename(t, by, from, to, time) matches Ok(u) ==> acyclic(u),
{
    if let Ok(u) = rename(t, by, from, to, time) {
        if u != t {
            let rank = choose|rank: spec_fn(Ino) -> nat| ranked(t, rank);
            let moved = target(t, from);
            assert(has_entry(t, from));
            assert(t[moved].links.contains(from));
            assert(!descends(t, moved, to.dir)) by {
                if descends(t, moved, to.dir) && !(t[moved].body is Dir) {
                    let fuel = choose|fuel: nat| under(t, moved, to.dir, fuel);
                    if to.dir != moved {
                        only_dirs_have_nodes_under(t, moved, to.dir, fuel);
                    }
                }
            }
            let shifted = |i: Ino|
                if descends(t, moved, i) {
                    (rank(i) + rank(to.dir) + 1 - rank(moved)) as nat
                } else {
                    rank(i)
                };
            assert(under(t, moved, moved, 0));
            assert forall|i: Ino| #![trigger parent(u, i)] parent(u, i) is Some implies shifted(i) == shifted(
                parent(u, i).unwrap(),
            ) + 1 by {
                let p = parent(u, i).unwrap();
                let e = choose|e: Entry| u[i].links.contains(e);
                assert(u[i].links.contains(e));
                if i == moved {
                    if e != to {
                        assert(t[moved].links.contains(e));
                    }
                    assert(u[moved].links.contains(to));
                    assert(p == to.dir);
                } else {
                    if e == to {
                        assert(t[i].links.contains(e));
                        assert(has_entry(t, to) && target(t, to) == i);
                    }
                    assert(t[i].links.contains(e));
                    parent_is_link(t, i, e);
                    assert(parent(t, i) == Some(p));
                    descends_steps(t, moved, i);
                    if descends(t, moved, i) {
                        under_ranks_higher(t, rank, moved, i, choose|fuel: nat| under(t, moved, i, fuel));
                        under_ranks_higher(t, rank, moved, p, choose|fuel: nat| under(t, moved, p, fuel));
                    }
                }
            }
            assert(ranked(u, shifted));
        }
    }
}

/// No edit closes a loop of parent links.
pub proof fn edit_preserves_acyclic(t: Tree, by: Vol, e: SpecEdit)
    requires
        wf(t),
        acyclic(t),
    ensures
        edit(t, by, e) matches Ok(u) ==> acyclic(u),
{
    if let Ok(u) = edit(t, by, e) {
        match e {
            Edit::Create { at, ino, dir, meta } => create_acyclic(t, by, at, ino, dir, meta),
            Edit::Rename { from, to, time } => rename_acyclic(t, by, from, to, time),
            Edit::Unlink { at, .. } => {
                assert(has_entry(t, at));
                links_only_shrink(t, u);
            },
            _ => links_only_shrink(t, u),
        }
    }
}

} // verus!
