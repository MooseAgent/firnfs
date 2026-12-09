use crate::model::Ino;
use std::collections::BTreeMap;
use vstd::prelude::*;

verus! {

/// Directory contents.
///
/// Trusted: the specifications below are assumed of `BTreeMap`. vstd can
/// prove them only for keys with ordering laws, and it has none for byte
/// strings.
#[verifier::external_body]
pub struct Names {
    map: BTreeMap<Vec<u8>, Ino>,
}

impl View for Names {
    type V = Map<Seq<u8>, Ino>;

    uninterp spec fn view(&self) -> Map<Seq<u8>, Ino>;
}

impl Names {
    #[verifier::external_body]
    pub fn new() -> (names: Names)
        ensures
            names@ == Map::<Seq<u8>, Ino>::empty(),
    {
        Names { map: BTreeMap::new() }
    }

    #[verifier::external_body]
    pub fn get(&self, name: &[u8]) -> (ino: Option<Ino>)
        ensures
            ino == if self@.contains_key(name@) {
                Some(self@[name@])
            } else {
                None
            },
    {
        self.map.get(name).copied()
    }

    #[verifier::external_body]
    pub fn insert(&mut self, name: Vec<u8>, ino: Ino)
        ensures
            final(self)@ == old(self)@.insert(name@, ino),
    {
        self.map.insert(name, ino);
    }

    #[verifier::external_body]
    pub fn remove(&mut self, name: &[u8])
        ensures
            final(self)@ == old(self)@.remove(name@),
    {
        self.map.remove(name);
    }

    #[verifier::external_body]
    pub fn same(&self, other: &Names) -> (eq: bool)
        ensures
            eq == (self@ == other@),
    {
        self.map == other.map
    }

    #[verifier::external_body]
    pub fn is_empty(&self) -> (empty: bool)
        ensures
            empty == self@.dom().is_empty(),
    {
        self.map.is_empty()
    }
}

} // verus!
impl Names {
    pub fn iter(&self) -> impl Iterator<Item = (&[u8], Ino)> {
        self.map.iter().map(|(name, ino)| (name.as_slice(), *ino))
    }

    pub fn len(&self) -> usize {
        self.map.len()
    }
}
