//! Every edit keeps a tree well-formed and leaves its mark on what it
//! touches.

#[cfg(verus_keep_ghost)]
use super::{edit::*, state::*};
use vstd::prelude::*;

verus! {

pub proof fn bare_wf()
    ensures
        wf(bare()),
{
}

/// A directory's parent is the directory its one link lies in.
pub proof fn parent_is_link(t: Tree, i: Ino, e: Entry)
    requires
        wf(t),
        t.contains_key(i),
        t[i].body is Dir,
        t[i].links.contains(e),
    ensures
        parent(t, i) == Some(e.dir),
        has_entry(t, e),
        target(t, e) == i,
{
    let found = choose|e: Entry| t[i].links.contains(e);
    assert(t[i].links.contains(found));
}

/// Nodes with the same links and of the same kind have the same parent.
pub proof fn parent_follows_links(t: Tree, u: Tree, i: Ino)
    requires
        t.contains_key(i) == u.contains_key(i),
        t.contains_key(i) ==> t[i].links == u[i].links && t[i].body is Dir == u[i].body is Dir,
    ensures
        parent(t, i) == parent(u, i),
{
}

proof fn create_wf(t: Tree, by: Vol, at: Entry, ino: Ino, dir: bool, meta: Meta)
    requires
        wf(t),
    ensures
        create(t, by, at, ino, dir, meta) matches Ok(u) ==> wf(u),
{
    if let Ok(u) = create(t, by, at, ino, dir, meta) {
        assert forall|e: Entry| #[trigger] has_entry(u, e) implies u.contains_key(target(u, e))
            && u[target(u, e)].links.contains(e) by {
            if e != at {
                assert(has_entry(t, e));
            }
        }
        assert forall|i: Ino, e: Entry| u.contains_key(i) && #[trigger] u[i].links.contains(e) implies has_entry(
            u,
            e,
        ) && target(u, e) == i by {
            if i != ino {
                assert(t[i].links.contains(e));
            }
        }
        assert forall|i: Ino, a: Entry, b: Entry|
            u.contains_key(i) && u[i].body is Dir && #[trigger] u[i].links.contains(a)
                && #[trigger] u[i].links.contains(b) implies a == b by {
            if i != ino {
                assert(t[i].links.contains(a) && t[i].links.contains(b));
            }
        }
    }
}

proof fn link_wf(t: Tree, by: Vol, ino: Ino, at: Entry, time: u64)
    requires
        wf(t),
    ensures
        link(t, by, ino, at, time) matches Ok(u) ==> wf(u),
{
    if let Ok(u) = link(t, by, ino, at, time) {
        assert forall|e: Entry| #[trigger] has_entry(u, e) implies u.contains_key(target(u, e))
            && u[target(u, e)].links.contains(e) by {
            if e != at {
                assert(has_entry(t, e));
            }
        }
        assert forall|i: Ino, e: Entry| u.contains_key(i) && #[trigger] u[i].links.contains(e) implies has_entry(
            u,
            e,
        ) && target(u, e) == i by {
            if e != at {
                assert(t[i].links.contains(e));
            }
        }
        assert forall|i: Ino, a: Entry, b: Entry|
            u.contains_key(i) && u[i].body is Dir && #[trigger] u[i].links.contains(a)
                && #[trigger] u[i].links.contains(b) implies a == b by {
            assert(t[i].links.contains(a) && t[i].links.contains(b));
        }
        assert forall|e: Entry| !u[ROOT].links.contains(e) by {
            assert(!t[ROOT].links.contains(e));
        }
    }
}

proof fn unlink_wf(t: Tree, by: Vol, at: Entry, time: u64)
    requires
        wf(t),
    ensures
        unlink(t, by, at, time) matches Ok(u) ==> wf(u),
{
    if let Ok(u) = unlink(t, by, at, time) {
        let child = target(t, at);
        assert(has_entry(t, at));
        assert forall|e: Entry| #[trigger] has_entry(u, e) implies u.contains_key(target(u, e))
            && u[target(u, e)].links.contains(e) by {
            assert(has_entry(t, e));
        }
        assert forall|i: Ino, e: Entry| u.contains_key(i) && #[trigger] u[i].links.contains(e) implies has_entry(
            u,
            e,
        ) && target(u, e) == i by {
            assert(t[i].links.contains(e));
            assert(has_entry(t, e));
        }
        assert forall|i: Ino, a: Entry, b: Entry|
            u.contains_key(i) && u[i].body is Dir && #[trigger] u[i].links.contains(a)
                && #[trigger] u[i].links.contains(b) implies a == b by {
            assert(t[i].links.contains(a) && t[i].links.contains(b));
        }
        assert forall|e: Entry| !u[ROOT].links.contains(e) by {
            assert(!t[ROOT].links.contains(e));
        }
    }
}

proof fn rename_wf(t: Tree, by: Vol, from: Entry, to: Entry, time: u64)
    requires
        wf(t),
    ensures
        rename(t, by, from, to, time) matches Ok(u) ==> wf(u),
{
    if let Ok(u) = rename(t, by, from, to, time) {
        if u != t {
            let moved = target(t, from);
            assert(has_entry(t, from));
            assert(t[moved].links.contains(from));
            if has_entry(t, to) {
                assert(t[target(t, to)].links.contains(to));
            }
            assert forall|e: Entry| #[trigger] has_entry(u, e) implies u.contains_key(target(u, e))
                && u[target(u, e)].links.contains(e) by {
                if e != to {
                    assert(has_entry(t, e));
                }
            }
            assert forall|i: Ino, e: Entry| u.contains_key(i) && #[trigger] u[i].links.contains(e) implies has_entry(
                u,
                e,
            ) && target(u, e) == i by {
                if e != to {
                    assert(t[i].links.contains(e));
                    assert(has_entry(t, e));
                }
            }
            assert forall|i: Ino, a: Entry, b: Entry|
                u.contains_key(i) && u[i].body is Dir && #[trigger] u[i].links.contains(a)
                    && #[trigger] u[i].links.contains(b) implies a == b by {
                if a != to {
                    assert(t[i].links.contains(a));
                }
                if b != to {
                    assert(t[i].links.contains(b));
                }
            }
            assert forall|e: Entry| !u[ROOT].links.contains(e) by {
                assert(!t[ROOT].links.contains(e));
            }
        }
    }
}

proof fn content_wf(t: Tree, ino: Ino, n: Node)
    requires
        wf(t),
        t.contains_key(ino),
        n.links == t[ino].links,
        n.names() == t[ino].names(),
        n.body is Dir == t[ino].body is Dir,
    ensures
        wf(t.insert(ino, n)),
{
    let u = t.insert(ino, n);
    assert forall|e: Entry| #[trigger] has_entry(u, e) implies u.contains_key(target(u, e))
        && u[target(u, e)].links.contains(e) by {
        assert(has_entry(t, e));
    }
    assert forall|i: Ino, e: Entry| u.contains_key(i) && #[trigger] u[i].links.contains(e) implies has_entry(u, e)
        && target(u, e) == i by {
        assert(t[i].links.contains(e));
        assert(has_entry(t, e));
    }
    assert forall|i: Ino, a: Entry, b: Entry|
        u.contains_key(i) && u[i].body is Dir && #[trigger] u[i].links.contains(a) && #[trigger] u[i].links.contains(
            b,
        ) implies a == b by {
        assert(t[i].links.contains(a) && t[i].links.contains(b));
    }
    assert forall|e: Entry| !u[ROOT].links.contains(e) by {
        assert(!t[ROOT].links.contains(e));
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
            && u[target(u, e)].links.contains(e) by {
            assert(has_entry(t, e));
        }
        assert forall|i: Ino, e: Entry| u.contains_key(i) && #[trigger] u[i].links.contains(e) implies has_entry(
            u,
            e,
        ) && target(u, e) == i by {
            assert(t[i].links.contains(e));
            assert(has_entry(t, e));
            if e.dir == ino {
                assert(t[ino].names().dom().contains(e.name));
            }
        }
        assert forall|i: Ino, a: Entry, b: Entry|
            u.contains_key(i) && u[i].body is Dir && #[trigger] u[i].links.contains(a)
                && #[trigger] u[i].links.contains(b) implies a == b by {
            assert(t[i].links.contains(a) && t[i].links.contains(b));
        }
    }
}

pub proof fn edit_preserves_wf(t: Tree, by: Vol, e: SpecEdit)
    requires
        wf(t),
    ensures
        edit(t, by, e) matches Ok(u) ==> wf(u),
{
    match e {
        Edit::Create { at, ino, dir, meta } => create_wf(t, by, at, ino, dir, meta),
        Edit::Unlink { at, time } => unlink_wf(t, by, at, time),
        Edit::Rename { from, to, time } => rename_wf(t, by, from, to, time),
        Edit::Link { ino, at, time } => link_wf(t, by, ino, at, time),
        Edit::Write { ino, off, data, time } => if let Ok(u) = write(t, by, ino, off, data, time) {
            content_wf(t, ino, u[ino]);
        },
        Edit::Truncate { ino, len, time } => if let Ok(u) = truncate(t, by, ino, len, time) {
            content_wf(t, ino, u[ino]);
        },
        Edit::SetMeta { ino, meta } => if let Ok(u) = set_meta(t, by, ino, meta) {
            content_wf(t, ino, u[ino]);
        },
        Edit::SetXattr { ino, name, value, time } => if let Ok(u) = set_xattr(t, by, ino, name, value, time) {
            content_wf(t, ino, u[ino]);
        },
        Edit::Reap { ino } => reap_wf(t, ino),
    }
}

/// An edit leaves a node as it was or makes it the editing volume's.
pub proof fn edit_stamps(t: Tree, by: Vol, e: SpecEdit)
    ensures
        edit(t, by, e) matches Ok(u) ==> forall|i: Ino|
            #[trigger] u.contains_key(i) ==> u[i].owner == by || (t.contains_key(i) && t[i] == u[i]),
{
}

pub open spec fn same_but_names(a: Node, b: Node) -> bool {
    a.meta == b.meta && a.links == b.links && a.xattrs == b.xattrs && a.owner == b.owner && a.body is Dir == b.body is Dir && a.data() == b.data()
}

/// Entries and links are inverse, so two well-formed trees that agree on
/// everything but directory contents agree on those too.
pub proof fn links_determine_names(a: Tree, b: Tree)
    requires
        wf(a),
        wf(b),
        a.dom() == b.dom(),
        forall|i: Ino| a.contains_key(i) ==> same_but_names(#[trigger] a[i], b[i]),
    ensures
        a == b,
{
    assert forall|i: Ino| a.contains_key(i) implies a[i] == b[i] by {
        assert(same_but_names(a[i], b[i]));
        let (x, y) = (a[i].names(), b[i].names());
        assert forall|name: Seq<u8>|
            #![trigger x.contains_key(name)]
            #![trigger y.contains_key(name)]
            x.contains_key(name) == y.contains_key(name) && (x.contains_key(name) ==> x[name] == y[name]) by {
            let e = Link { dir: i, name };
            if has_entry(a, e) {
                let found = target(a, e);
                assert(a[found].links.contains(e));
                assert(same_but_names(a[found], b[found]));
                assert(b.contains_key(found) && b[found].links.contains(e));
            }
            if has_entry(b, e) {
                let found = target(b, e);
                assert(b[found].links.contains(e));
                assert(a.contains_key(found));
                assert(same_but_names(a[found], b[found]));
                assert(a[found].links.contains(e));
            }
        }
        assert(x =~= y);
        assert(a[i].body == b[i].body);
    }
    assert(a =~= b);
}

} // verus!
