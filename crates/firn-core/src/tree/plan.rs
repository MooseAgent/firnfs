//! Finds a short history that rebuilds the volumes: each as a fork of its
//! parent followed by the edits that set it apart.
//!
//! Not verified, and it does not need to be: the store replays whatever
//! comes out of here and compares the result with the volumes. A bug here
//! can make a checkpoint fail. It cannot make one wrong.
//!
//! The replay must also give every node its owner, so an edit may touch
//! only nodes the volume itself changed. That rules out a fixed scratch
//! directory: a node on its way elsewhere waits under a spare name in the
//! directory it came from.

use super::file::File;
use super::fs::Fs;
use super::node::{Body, Node};
use super::volumes::Volumes;
use super::xattrs::Xattrs;
use crate::disk::Extent;
use crate::model::{Edit, Ino, Link, Op, BLOCK, ROOT, SCRATCH};
use crate::stored::{StoredEdit, StoredOp};
use std::collections::{HashMap, HashSet};
use vstd::prelude::*;

/// Edits whose time does not matter: the plan ends by setting the times
/// of every node it touched.
mod unstamped {
    use super::*;

    pub fn unlink(at: Link<Vec<u8>>) -> StoredEdit {
        Edit::Unlink { at, time: 0 }
    }

    pub fn link(ino: Ino, at: Link<Vec<u8>>) -> StoredEdit {
        Edit::Link { ino, at, time: 0 }
    }

    pub fn rename(from: Link<Vec<u8>>, to: Link<Vec<u8>>) -> StoredEdit {
        Edit::Rename { from, to, time: 0 }
    }
}

/// A name no lookup can ask for: it starts with a zero byte.
fn spare(ino: Ino) -> Vec<u8> {
    let mut name = vec![0];
    name.extend_from_slice(&ino.to_le_bytes());
    name
}

/// Writes that point a file at the blocks `file` has. Whole blocks that
/// follow each other both in the file and on the device become one write.
/// Edits that turn the attributes `old` into `new`.
fn restate(edits: &mut Vec<StoredEdit>, ino: Ino, old: Option<&Xattrs>, new: &Xattrs) {
    let was = |name: &[u8]| old.and_then(|old| old.get(name));
    let gone = old
        .into_iter()
        .flat_map(Xattrs::iter)
        .filter(|(name, _)| new.get(name).is_none())
        .map(|(name, _)| (name, None));
    let set = new
        .iter()
        .filter(|(name, value)| was(name) != Some(value))
        .map(|(name, value)| (name, Some(value.to_vec())));
    edits.extend(gone.chain(set).map(|(name, value)| Edit::SetXattr {
        ino,
        name: name.to_vec(),
        value,
        time: 0,
    }));
}

fn refill(edits: &mut Vec<StoredEdit>, ino: Ino, file: &File, mtime: u64) {
    let mut runs: Vec<(u64, Extent)> = Vec::new();
    for (k, block) in file.extents().iter().enumerate() {
        let off = k as u64 * BLOCK;
        match runs.last_mut() {
            _ if block.len == 0 => {}
            Some((start, run))
                if run.len % BLOCK == 0
                    && *start + run.len == off
                    && run.addr + run.len == block.addr =>
            {
                run.len += block.len;
            }
            _ => runs.push((off, *block)),
        }
    }
    let stored = runs.last().map_or(0, |(off, run)| off + run.len);
    edits.extend(runs.into_iter().map(|(off, data)| Edit::Write {
        ino,
        off,
        data,
        mtime,
    }));
    if file.len() != stored {
        edits.push(Edit::Truncate {
            ino,
            len: file.len(),
            mtime,
        });
    }
}

fn is_dir(node: &Node) -> bool {
    matches!(node.body, Body::Dir(_))
}

fn same(a: &Link<Vec<u8>>, b: &Link<Vec<u8>>) -> bool {
    a.dir == b.dir && a.name == b.name
}

/// The links of `a` that `b` lacks.
fn missing<'a>(a: &'a Node, b: &Node) -> impl Iterator<Item = &'a Link<Vec<u8>>> + use<'a> {
    let theirs: Vec<Link<Vec<u8>>> = b.links.iter().map(clone).collect();
    (a.links.iter()).filter(move |link| !theirs.iter().any(|other| same(link, other)))
}

fn clone(link: &Link<Vec<u8>>) -> Link<Vec<u8>> {
    Link {
        dir: link.dir,
        name: link.name.clone(),
    }
}

/// How many links lie between the directory `ino` and the root of `fs`.
fn depth(fs: &Fs, mut ino: Ino) -> usize {
    let mut depth = 0;
    while let Some(link) = fs.nodes().get(ino).and_then(|node| node.links.first()) {
        ino = link.dir;
        depth += 1;
    }
    depth
}

struct Delta<'a> {
    now: &'a Fs,
    edits: Vec<StoredEdit>,
    /// Directories that wait under a spare name in the directory they
    /// came from.
    parked: HashMap<Ino, Ino>,
    /// Directories still to be put where `now` has them.
    unplaced: HashSet<Ino>,
}

impl Delta<'_> {
    fn park(&mut self, ino: Ino, at: &Link<Vec<u8>>) {
        self.parked.insert(ino, at.dir);
        let to = Link {
            dir: at.dir,
            name: spare(ino),
        };
        self.edits.push(unstamped::rename(clone(at), to));
    }

    fn parked_at(&self, ino: Ino) -> Option<Link<Vec<u8>>> {
        let dir = *self.parked.get(&ino)?;
        Some(Link {
            dir,
            name: spare(ino),
        })
    }

    /// Puts the directory `ino` where `now` has it, after every directory
    /// above that place. A directory can then never land below itself.
    fn place(&mut self, ino: Ino) {
        let mut chain = vec![ino];
        let mut at = ino;
        while let Some(link) = (self.now.nodes().get(at)).and_then(|node| node.links.first()) {
            at = link.dir;
            chain.push(at);
        }
        for ino in chain.into_iter().rev() {
            if !self.unplaced.remove(&ino) {
                continue;
            }
            let Some(node) = self.now.nodes().get(ino) else {
                continue;
            };
            let Some(to) = node.links.first().map(clone) else {
                continue;
            };
            match self.parked_at(ino) {
                Some(from) => self.edits.push(unstamped::rename(from, to)),
                None => self.edits.push(Edit::Create {
                    at: to,
                    ino,
                    dir: true,
                    meta: node.meta,
                }),
            }
        }
    }
}

/// Edits that turn the tree `was` into the tree `now`.
///
/// Names are freed before they are taken: files drop the links they
/// lose and directories on the move step aside first, then directories
/// land top down, then files gain their links.
fn delta(was: &Fs, now: &Fs) -> Vec<StoredEdit> {
    let changes = was.nodes().diff(now.nodes());
    let mut d = Delta {
        now,
        edits: Vec::new(),
        parked: HashMap::new(),
        unplaced: HashSet::new(),
    };
    // A directory of `now` that this volume changed and that has a name:
    // a place to make a node that is to have none.
    let home = changes.iter().find_map(|(ino, _, new)| {
        let new = (*new)?;
        (is_dir(new) && (!new.links.is_empty() || *ino == ROOT)).then_some(*ino)
    });
    let spare_at = |dir: Ino, ino: Ino| Link {
        dir,
        name: spare(ino),
    };

    // A file about to lose every link it has, and to gain others, holds
    // on to a spare one meanwhile: a file with no link cannot be given one.
    let mut held: HashMap<Ino, Link<Vec<u8>>> = HashMap::new();
    for &(ino, old, new) in &changes {
        let Some(old) = old.filter(|old| !is_dir(old)) else {
            continue;
        };
        let Some(new) = new else {
            d.edits
                .extend(old.links.iter().map(|at| unstamped::unlink(clone(at))));
            d.edits.push(Edit::Reap { ino });
            continue;
        };
        let keeps_one = old
            .links
            .iter()
            .any(|at| new.links.iter().any(|to| same(at, to)));
        if let (false, Some(first), false) = (keeps_one, old.links.first(), new.links.is_empty()) {
            let at = spare_at(first.dir, ino);
            d.edits.push(unstamped::link(ino, clone(&at)));
            held.insert(ino, at);
        }
        d.edits
            .extend(missing(old, new).map(|at| unstamped::unlink(clone(at))));
    }

    // Every edit above leaves its time on what it touches. The times the
    // nodes are to have go on last.
    let mut settled: Vec<StoredEdit> = Vec::new();
    let mut leaving: Vec<(usize, Ino, bool)> = Vec::new();
    for &(ino, old, new) in &changes {
        let (old, new) = (old.filter(|n| is_dir(n)), new.filter(|n| is_dir(n)));
        let Some(old) = old else {
            if new.is_some_and(|new| !new.links.is_empty()) {
                d.unplaced.insert(ino);
            }
            continue;
        };
        let Some(at) = old.links.first() else {
            if new.is_none() {
                leaving.push((0, ino, true));
            }
            continue;
        };
        match new.map(|new| new.links.first()) {
            Some(Some(to)) if same(at, to) => {}
            Some(Some(_)) => {
                d.park(ino, at);
                d.unplaced.insert(ino);
            }
            leaves => {
                d.park(ino, at);
                leaving.push((depth(was, ino), ino, leaves.is_none()));
            }
        }
    }
    let mut waiting: Vec<Ino> = d.unplaced.iter().copied().collect();
    waiting.sort_unstable();
    for ino in waiting {
        d.place(ino);
    }

    for &(ino, old, new) in &changes {
        let Some(new) = new else { continue };
        let old = old.filter(|old| is_dir(old) == is_dir(new));
        if let Body::File(file) = &new.body {
            match old {
                Some(old) => {
                    let gained = missing(new, old).map(|at| unstamped::link(ino, clone(at)));
                    d.edits.extend(gained);
                    d.edits.extend(held.remove(&ino).map(unstamped::unlink));
                }
                None => {
                    let orphan = home.map(|home| spare_at(home, ino));
                    let Some(first) = new.links.first().map(clone).or(orphan) else {
                        continue;
                    };
                    d.edits.push(Edit::Create {
                        at: clone(&first),
                        ino,
                        dir: false,
                        meta: new.meta,
                    });
                    let more = new
                        .links
                        .iter()
                        .skip(1)
                        .map(|at| unstamped::link(ino, clone(at)));
                    d.edits.extend(more);
                    if new.links.is_empty() {
                        d.edits.push(unstamped::unlink(first));
                    }
                }
            }
            let kept = old.is_some_and(|old| match &old.body {
                Body::File(old) => old.same(file),
                Body::Dir(_) => false,
            });
            if !kept {
                if old.is_some() {
                    d.edits.push(Edit::Truncate {
                        ino,
                        len: 0,
                        mtime: new.meta.mtime,
                    });
                }
                refill(&mut d.edits, ino, file, new.meta.mtime);
            }
        } else if let (None, true, Some(home)) = (old, new.links.is_empty(), home) {
            let at = spare_at(home, ino);
            d.edits.push(Edit::Create {
                at: clone(&at),
                ino,
                dir: true,
                meta: new.meta,
            });
            d.edits.push(unstamped::unlink(at));
        }
        restate(&mut d.edits, ino, old.map(|old| &old.xattrs), &new.xattrs);
        settled.push(Edit::SetMeta {
            ino,
            meta: new.meta,
        });
    }

    leaving.sort_unstable_by(|a, b| b.cmp(a));
    for (_, ino, gone) in leaving {
        d.edits.extend(d.parked_at(ino).map(unstamped::unlink));
        if gone {
            d.edits.push(Edit::Reap { ino });
        }
    }
    d.edits.extend(settled);
    d.edits
}

verus! {

#[verifier::external_body]
pub fn plan(vols: &Volumes) -> Vec<StoredOp> {
    let mut ops = Vec::new();
    for (vol, volume) in vols.iter() {
        if vol == SCRATCH {
            continue;
        }
        let Some(parent) = vols.volume(volume.parent) else { continue };
        ops.push(Op::Fork { from: volume.parent, to: vol });
        let edits = delta(&parent.fs, &volume.fs);
        ops.extend(edits.into_iter().map(|edit| Op::Edit { vol, edit }));
        if volume.sealed {
            ops.push(Op::Seal { vol });
        }
    }
    ops
}

} // verus!
