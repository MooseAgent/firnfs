use vstd::prelude::*;

verus! {

pub type Ino = u64;

/// Names a volume: one tree among the many a device holds.
pub type Vol = u64;

/// The volume every other descends from: sealed, and empty forever.
pub const SCRATCH: Vol = 0;

pub const ROOT: Ino = 1;

pub const NAME_MAX: usize = 255;

pub const FILE_MAX: u64 = 0x100_0000_0000;

pub const BLOCK: u64 = 4096;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Meta {
    pub mode: u32,
    pub uid: u32,
    pub gid: u32,
    pub mtime: u64,
}

/// Address of a directory entry. `B` is `Vec<u8>` in code and `Seq<u8>` in
/// specifications.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Link<B> {
    pub dir: Ino,
    pub name: B,
}

pub type Entry = Link<Seq<u8>>;

impl View for Link<Vec<u8>> {
    type V = Entry;

    open spec fn view(&self) -> Entry {
        Link { dir: self.dir, name: self.name@ }
    }
}

pub ghost enum Body {
    File(Seq<u8>),
    Dir(Map<Seq<u8>, Ino>),
}

pub ghost struct Node {
    pub meta: Meta,
    pub link: Option<Entry>,
    pub body: Body,
    /// The volume that last changed this node. A fork inherits nodes with
    /// their owners, so a node another volume owns has not changed since
    /// it was inherited.
    pub owner: Vol,
}

impl Node {
    pub open spec fn names(self) -> Map<Seq<u8>, Ino> {
        match self.body {
            Body::Dir(names) => names,
            Body::File(_) => Map::empty(),
        }
    }

    pub open spec fn data(self) -> Seq<u8> {
        match self.body {
            Body::File(data) => data,
            Body::Dir(_) => Seq::empty(),
        }
    }
}

pub type Tree = Map<Ino, Node>;

pub open spec fn has_entry(t: Tree, e: Entry) -> bool {
    t.contains_key(e.dir) && t[e.dir].names().contains_key(e.name)
}

pub open spec fn parent(t: Tree, i: Ino) -> Option<Ino> {
    if t.contains_key(i) && t[i].link is Some {
        Some(t[i].link.unwrap().dir)
    } else {
        None
    }
}

pub open spec fn target(t: Tree, e: Entry) -> Ino {
    t[e.dir].names()[e.name]
}

/// Entries and links are inverse: every entry names an existing node whose
/// link is that entry, and every link is backed by its entry. So no node has
/// two names and no entry dangles.
pub open spec fn wf(t: Tree) -> bool {
    &&& t.contains_key(ROOT)
    &&& t[ROOT].body is Dir
    &&& t[ROOT].link is None
    &&& forall|e: Entry| #[trigger]
        has_entry(t, e) ==> t.contains_key(target(t, e)) && t[target(t, e)].link == Some(e)
    &&& forall|i: Ino| #[trigger]
        t.contains_key(i) && t[i].link is Some ==> has_entry(t, t[i].link.unwrap()) && target(
            t,
            t[i].link.unwrap(),
        ) == i
}

pub open spec fn root_meta() -> Meta {
    Meta { mode: 0o40755, uid: 0, gid: 0, mtime: 0 }
}

/// A tree with nothing but its root.
pub open spec fn bare() -> Tree {
    Map::empty().insert(
        ROOT,
        Node { meta: root_meta(), link: None, body: Body::Dir(Map::empty()), owner: SCRATCH },
    )
}

} // verus!
