use vstd::prelude::*;

verus! {

pub type Ino = u64;

pub type Vol = u64;

/// sealed, empty, ancestor of all
pub const SCRATCH: Vol = 0;

pub const ROOT: Ino = 1;

pub const NAME_MAX: usize = 255;

/// 16 TiB less a block, as ext4: block numbers fit 32 bits
pub const FILE_MAX: u64 = 0xfff_ffff_f000;

pub const BLOCK: u64 = 4096;

pub const XATTR_MAX: usize = 0x1_0000;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Meta {
    pub mode: u32,
    /// zero unless device node
    pub rdev: u32,
    pub uid: u32,
    pub gid: u32,
    /// file bytes or dir names changed
    pub mtime: u64,
    /// anything changed
    pub ctime: u64,
    /// as set. reading does not move it
    pub atime: u64,
}

/// B: Vec<u8> in code, Seq<u8> in specs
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
    /// dir has at most one
    pub links: Set<Entry>,
    pub body: Body,
    pub xattrs: Map<Seq<u8>, Seq<u8>>,
    /// last volume to change node. other owner: unchanged since fork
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

impl Node {
    /// lives only while held open
    pub open spec fn orphan(self) -> bool {
        forall|e: Entry| !self.links.contains(e)
    }
}

/// dirs only: a file may have many names
pub open spec fn parent(t: Tree, i: Ino) -> Option<Ino> {
    if t.contains_key(i) && t[i].body is Dir && !t[i].orphan() {
        Some((choose|e: Entry| t[i].links.contains(e)).dir)
    } else {
        None
    }
}

pub open spec fn target(t: Tree, e: Entry) -> Ino {
    t[e.dir].names()[e.name]
}

/// entries and links are inverse. dir has one name
pub open spec fn wf(t: Tree) -> bool {
    &&& t.contains_key(ROOT)
    &&& t[ROOT].body is Dir
    &&& t[ROOT].orphan()
    &&& forall|e: Entry| #[trigger]
        has_entry(t, e) ==> t.contains_key(target(t, e)) && t[target(t, e)].links.contains(e)
    &&& forall|i: Ino, e: Entry|
        t.contains_key(i) && #[trigger] t[i].links.contains(e) ==> has_entry(t, e) && target(t, e) == i
    &&& forall|i: Ino, a: Entry, b: Entry|
        t.contains_key(i) && t[i].body is Dir && #[trigger] t[i].links.contains(a) && #[trigger] t[i].links.contains(
            b,
        ) ==> a == b
}

pub open spec fn root_meta() -> Meta {
    Meta { mode: 0o40755, rdev: 0, uid: 0, gid: 0, mtime: 0, ctime: 0, atime: 0 }
}

pub open spec fn bare() -> Tree {
    Map::empty().insert(
        ROOT,
        Node {
            meta: root_meta(),
            links: Set::empty(),
            body: Body::Dir(Map::empty()),
            xattrs: Map::empty(),
            owner: SCRATCH,
        },
    )
}

} // verus!
