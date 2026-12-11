//! invariants of every reachable Space

#[cfg(verus_keep_ghost)]
use super::{acyclic::*, edit::*, laws::*, space::*, state::*};
use vstd::prelude::*;

verus! {

/// forked from sealed volume, smaller name
pub open spec fn rooted(s: Space, v: Vol) -> bool {
    let p = s[v].parent;
    p < v && s.contains_key(p) && s[p].sealed
}

/// own node, or parent's node unchanged
pub open spec fn kept(s: Space, v: Vol, i: Ino) -> bool {
    let p = s[v].parent;
    s[v].tree[i].owner == v || (p != v && s.contains_key(p) && s[p].tree.contains_key(i) && s[p].tree[i]
        == s[v].tree[i])
}

pub open spec fn sound(s: Space) -> bool {
    &&& s.contains_key(SCRATCH)
    &&& s[SCRATCH].sealed
    &&& s[SCRATCH].parent == SCRATCH
    &&& forall|v: Vol| #[trigger] s.contains_key(v) ==> wf(s[v].tree) && acyclic(s[v].tree)
    &&& forall|v: Vol| #[trigger] s.contains_key(v) && v != SCRATCH ==> rooted(s, v)
    &&& forall|v: Vol, i: Ino| s.contains_key(v) && #[trigger] s[v].tree.contains_key(i) ==> kept(s, v, i)
}

pub proof fn init_sound()
    ensures
        sound(init()),
{
    bare_wf();
    bare_acyclic();
}

proof fn edit_sound(s: Space, vol: Vol, e: SpecEdit)
    requires
        sound(s),
    ensures
        edit_in(s, vol, e) matches Ok(u) ==> sound(u),
{
    if let Ok(u) = edit_in(s, vol, e) {
        let t = s[vol].tree;
        edit_preserves_wf(t, vol, e);
        edit_preserves_acyclic(t, vol, e);
        edit_stamps(t, vol, e);
        assert forall|v: Vol| #[trigger] u.contains_key(v) && v != SCRATCH implies rooted(u, v) by {
            assert(rooted(s, v));
        }
        assert forall|v: Vol, i: Ino| u.contains_key(v) && #[trigger] u[v].tree.contains_key(i) implies kept(
            u,
            v,
            i,
        ) by {
            if v == vol {
                if u[v].tree[i].owner != vol {
                    assert(kept(s, v, i));
                }
            } else {
                assert(kept(s, v, i));
                if v != SCRATCH {
                    assert(rooted(s, v));
                }
            }
        }
    }
}

pub proof fn apply_preserves_sound(s: Space, op: SpecOp)
    requires
        sound(s),
    ensures
        apply(s, op) matches Ok(u) ==> sound(u),
{
    if let Ok(u) = apply(s, op) {
        match op {
            Op::Edit { vol, edit } => edit_sound(s, vol, edit),
            Op::Fork { from, to } => {
                assert forall|v: Vol| #[trigger] u.contains_key(v) && v != SCRATCH implies rooted(u, v) by {
                    if v != to {
                        assert(rooted(s, v));
                    }
                }
                assert forall|v: Vol, i: Ino| u.contains_key(v) && #[trigger] u[v].tree.contains_key(i) implies kept(
                    u,
                    v,
                    i,
                ) by {
                    if v != to {
                        assert(kept(s, v, i));
                        if v != SCRATCH {
                            assert(rooted(s, v));
                        }
                    }
                }
            },
            Op::Seal { vol } => {
                assert forall|v: Vol| #[trigger] u.contains_key(v) && v != SCRATCH implies rooted(u, v) by {
                    assert(rooted(s, v));
                }
                assert forall|v: Vol, i: Ino| u.contains_key(v) && #[trigger] u[v].tree.contains_key(i) implies kept(
                    u,
                    v,
                    i,
                ) by {
                    assert(kept(s, v, i));
                }
            },
            Op::Drop { vol } => {
                assert forall|v: Vol| #[trigger] u.contains_key(v) && v != SCRATCH implies rooted(u, v) by {
                    assert(rooted(s, v));
                    assert(s.contains_key(v) && v != vol);
                }
                assert forall|v: Vol, i: Ino| u.contains_key(v) && #[trigger] u[v].tree.contains_key(i) implies kept(
                    u,
                    v,
                    i,
                ) by {
                    assert(kept(s, v, i));
                    assert(s.contains_key(v) && v != vol);
                }
            },
        }
    }
}

pub proof fn sealed_stays(s: Space, op: SpecOp, v: Vol)
    requires
        s.contains_key(v),
        s[v].sealed,
    ensures
        apply(s, op) matches Ok(u) ==> u.contains_key(v) ==> u[v] == s[v],
{
}

/// inherited node is owner's node, owner sealed. page sharing rests here
pub proof fn owner_has_it(s: Space, v: Vol, i: Ino)
    requires
        sound(s),
        s.contains_key(v),
        s[v].tree.contains_key(i),
    ensures
        ({
            let o = s[v].tree[i].owner;
            &&& s.contains_key(o)
            &&& s[o].tree.contains_key(i)
            &&& s[o].tree[i] == s[v].tree[i]
            &&& o != v ==> s[o].sealed
        }),
    decreases v,
{
    if s[v].tree[i].owner != v {
        assert(kept(s, v, i));
        assert(rooted(s, v));
        owner_has_it(s, s[v].parent, i);
    }
}

} // verus!
