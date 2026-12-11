//! A node's extended attributes.

use vstd::prelude::*;
use vstd::slice::slice_to_vec;

verus! {

struct Xattr {
    name: Vec<u8>,
    value: Vec<u8>,
}

/// The value `name` has in a list: that of its last item, if it has one.
spec fn value_in(items: Seq<Xattr>, name: Seq<u8>) -> Option<Seq<u8>>
    decreases items.len(),
{
    if items.len() == 0 {
        None
    } else if items.last().name@ == name {
        Some(items.last().value@)
    } else {
        value_in(items.drop_last(), name)
    }
}

/// The list as a map: a later item hides an earlier one of its name.
spec fn map_of(items: Seq<Xattr>) -> Map<Seq<u8>, Seq<u8>>
    decreases items.len(),
{
    if items.len() == 0 {
        Map::empty()
    } else {
        map_of(items.drop_last()).insert(items.last().name@, items.last().value@)
    }
}

proof fn map_is_values(items: Seq<Xattr>)
    ensures
        forall|name: Seq<u8>|
            #![trigger map_of(items).contains_key(name)]
            #![trigger value_in(items, name)]
            match value_in(items, name) {
                Some(value) => map_of(items).contains_key(name) && map_of(items)[name] == value,
                None => !map_of(items).contains_key(name),
            },
    decreases items.len(),
{
    if items.len() > 0 {
        map_is_values(items.drop_last());
        let rest = items.drop_last();
        assert forall|name: Seq<u8>|
            #![trigger map_of(items).contains_key(name)]
            #![trigger value_in(items, name)]
            match value_in(items, name) {
                Some(value) => map_of(items).contains_key(name) && map_of(items)[name] == value,
                None => !map_of(items).contains_key(name),
            } by {
            if items.last().name@ != name {
                assert(value_in(items, name) == value_in(rest, name));
                assert(map_of(items).contains_key(name) == map_of(rest).contains_key(name));
            }
        }
    }
}

proof fn removal_keeps_others(items: Seq<Xattr>, at: int, name: Seq<u8>)
    requires
        0 <= at < items.len(),
        items[at].name@ != name,
    ensures
        value_in(items.remove(at), name) == value_in(items, name),
    decreases items.len(),
{
    if at == items.len() - 1 {
        assert(items.remove(at) =~= items.drop_last());
    } else {
        assert(items.remove(at).last() == items.last());
        assert(items.remove(at).drop_last() =~= items.drop_last().remove(at));
        removal_keeps_others(items.drop_last(), at, name);
    }
}

proof fn valued_is_listed(items: Seq<Xattr>, name: Seq<u8>)
    requires
        value_in(items, name) is Some,
    ensures
        exists|i: int| 0 <= i < items.len() && (#[trigger] items[i]).name@ == name,
    decreases items.len(),
{
    if items.last().name@ != name {
        valued_is_listed(items.drop_last(), name);
        let i = choose|i: int| 0 <= i < items.len() - 1 && (#[trigger] items.drop_last()[i]).name@ == name;
        assert(items[i].name@ == name);
    }
}

/// Extended attributes of one node. Few nodes have any and none has many,
/// so a list.
pub struct Xattrs {
    items: Vec<Xattr>,
}

impl View for Xattrs {
    type V = Map<Seq<u8>, Seq<u8>>;

    closed spec fn view(&self) -> Map<Seq<u8>, Seq<u8>> {
        map_of(self.items@)
    }
}

impl Xattrs {
    pub fn new() -> (xattrs: Xattrs)
        ensures
            xattrs@ == Map::<Seq<u8>, Seq<u8>>::empty(),
    {
        Xattrs { items: Vec::new() }
    }

    fn find(&self, name: &[u8]) -> (at: Option<usize>)
        ensures
            match at {
                Some(i) => i < self.items.len() && self.items[i as int].name@ == name@ && value_in(self.items@, name@)
                    == Some(self.items[i as int].value@),
                None => value_in(self.items@, name@) is None,
            },
    {
        let mut i = self.items.len();
        assert(self.items@.take(i as int) =~= self.items@);
        while i > 0
            invariant
                i <= self.items.len(),
                value_in(self.items@, name@) == value_in(self.items@.take(i as int), name@),
            decreases i,
        {
            let ghost front = self.items@.take(i as int);
            assert(front.last() == self.items[i - 1]);
            assert(front.drop_last() =~= self.items@.take(i - 1));
            let same = self.items[i - 1].name.as_slice() == name;
            assert(same == (self.items[i - 1].name@ == name@)) by {
                if same {
                    assert(self.items[i - 1].name@ =~= name@);
                }
            }
            if same {
                return Some(i - 1);
            }
            i -= 1;
        }
        assert(self.items@.take(0).len() == 0);
        None
    }

    pub fn get(&self, name: &[u8]) -> (value: Option<&[u8]>)
        ensures
            match value {
                Some(value) => self@.contains_key(name@) && self@[name@] == value@,
                None => !self@.contains_key(name@),
            },
    {
        proof {
            map_is_values(self.items@);
        }
        match self.find(name) {
            Some(i) => Some(self.items[i].value.as_slice()),
            None => None,
        }
    }

    /// Removes `name`. Says whether it was there.
    pub fn remove(&mut self, name: &[u8]) -> (found: bool)
        ensures
            found == old(self)@.contains_key(name@),
            final(self)@ == old(self)@.remove(name@),
    {
        let mut found = false;
        loop
            invariant
                found || self.items@ == old(self).items@,
                found ==> value_in(old(self).items@, name@) is Some,
                forall|k: Seq<u8>| k != name@ ==> value_in(self.items@, k) == value_in(old(self).items@, k),
            ensures
                found == value_in(old(self).items@, name@) is Some,
                value_in(self.items@, name@) is None,
                forall|k: Seq<u8>| k != name@ ==> value_in(self.items@, k) == value_in(old(self).items@, k),
            decreases self.items.len(),
        {
            let Some(i) = self.find(name) else {
                break ;
            };
            let ghost before = self.items@;
            self.items.remove(i);
            found = true;
            assert forall|k: Seq<u8>| k != name@ implies value_in(self.items@, k) == value_in(before, k) by {
                removal_keeps_others(before, i as int, k);
            }
        }
        proof {
            map_is_values(self.items@);
            map_is_values(old(self).items@);
        }
        assert(self@ =~= old(self)@.remove(name@));
        found
    }

    pub fn set(&mut self, name: &[u8], value: Vec<u8>)
        ensures
            final(self)@ == old(self)@.insert(name@, value@),
    {
        self.remove(name);
        let ghost before = self.items@;
        let item = Xattr { name: slice_to_vec(name), value };
        self.items.push(item);
        assert(self.items@.drop_last() =~= before);
        assert(self.items@.last() == item);
    }

    /// Whether every attribute of `self` is one of `other`, with its value.
    fn within(&self, other: &Xattrs) -> (yes: bool)
        ensures
            yes ==> forall|k: Seq<u8>| #[trigger]
                self@.contains_key(k) ==> other@.contains_key(k) && other@[k] == self@[k],
    {
        proof {
            map_is_values(self.items@);
            map_is_values(other.items@);
        }
        let mut i = 0;
        while i < self.items.len()
            invariant
                i <= self.items.len(),
                forall|name: Seq<u8>| #[trigger]
                    value_in(self.items@, name) == if self@.contains_key(name) {
                        Some(self@[name])
                    } else {
                        None
                    },
                forall|name: Seq<u8>| #[trigger]
                    value_in(other.items@, name) == if other@.contains_key(name) {
                        Some(other@[name])
                    } else {
                        None
                    },
                forall|j: int|
                    0 <= j < i ==> value_in(other.items@, (#[trigger] self.items[j]).name@) == value_in(
                        self.items@,
                        self.items[j].name@,
                    ),
            decreases self.items.len() - i,
        {
            let name = self.items[i].name.as_slice();
            let same = match (self.get(name), other.get(name)) {
                (Some(a), Some(b)) => {
                    let same = a == b;
                    assert(same ==> a@ =~= b@);
                    same
                },
                (None, None) => true,
                _ => false,
            };
            if !same {
                return false;
            }
            i += 1;
        }
        assert forall|k: Seq<u8>| #[trigger] self@.contains_key(k) implies other@.contains_key(k) && other@[k]
            == self@[k] by {
            valued_is_listed(self.items@, k);
        }
        true
    }

    pub fn same(&self, other: &Xattrs) -> (eq: bool)
        ensures
            eq ==> self@ == other@,
    {
        let eq = self.within(other) && other.within(self);
        assert(eq ==> self@ =~= other@);
        eq
    }
}

} // verus!
impl Xattrs {
    pub fn is_empty(&self) -> bool {
        self.items.is_empty()
    }

    pub fn iter(&self) -> impl Iterator<Item = (&[u8], &[u8])> {
        self.items
            .iter()
            .map(|item| (item.name.as_slice(), item.value.as_slice()))
    }
}

impl Clone for Xattrs {
    fn clone(&self) -> Xattrs {
        let copy = |item: &Xattr| Xattr {
            name: item.name.clone(),
            value: item.value.clone(),
        };
        Xattrs {
            items: self.items.iter().map(copy).collect(),
        }
    }
}
