#[cfg(verus_keep_ghost)]
use super::{edit::*, state::*};
use vstd::prelude::*;

verus! {

pub proof fn bare_wf()
    ensures
        wf(bare()),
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

proof fn unlink_wf(t: Tree, by: Vol, at: Entry)
    requires
        wf(t),
    ensures
        unlink(t, by, at) matches Ok(u) ==> wf(u),
{
    if let Ok(u) = unlink(t, by, at) {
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

proof fn rename_wf(t: Tree, by: Vol, from: Entry, to: Entry)
    requires
        wf(t),
    ensures
        rename(t, by, from, to) matches Ok(u) ==> wf(u),
{
    if let Ok(u) = rename(t, by, from, to) {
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

pub proof fn edit_preserves_wf(t: Tree, by: Vol, e: SpecEdit)
    requires
        wf(t),
    ensures
        edit(t, by, e) matches Ok(u) ==> wf(u),
{
    match e {
        Edit::Create { at, ino, dir, meta } => create_wf(t, by, at, ino, dir, meta),
        Edit::Unlink { at } => unlink_wf(t, by, at),
        Edit::Rename { from, to } => rename_wf(t, by, from, to),
        Edit::Write { ino, off, data, mtime } => if let Ok(u) = write(t, by, ino, off, data, mtime) {
            content_wf(t, ino, u[ino]);
        },
        Edit::Truncate { ino, len, mtime } => if let Ok(u) = truncate(t, by, ino, len, mtime) {
            content_wf(t, ino, u[ino]);
        },
        Edit::SetMeta { ino, meta } => if let Ok(u) = set_meta(t, by, ino, meta) {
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
    a.meta == b.meta && a.link == b.link && a.owner == b.owner && a.body is Dir == b.body is Dir && a.data() == b.data()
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
                assert(same_but_names(a[target(a, e)], b[target(a, e)]));
                assert(b.contains_key(target(a, e)));
            }
            if has_entry(b, e) {
                assert(a.contains_key(target(b, e)));
                assert(same_but_names(a[target(b, e)], b[target(b, e)]));
            }
        }
        assert(x =~= y);
        assert(a[i].body == b[i].body);
    }
    assert(a =~= b);
}

} // verus!
