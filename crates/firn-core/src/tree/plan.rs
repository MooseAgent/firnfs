//! checkpoint planner. unverified: store replays its plan and compares

use super::blocks::Block;
use super::file::File;
use super::fs::Fs;
use super::node::{copy, same, Body, Node};
use super::volumes::{Volume, Volumes};
use super::xattrs::Xattrs;
use crate::disk::Extent;
use crate::model::{born, Edit, Ino, Link, Meta, Op, Vol, BLOCK, ROOT, SCRATCH};
use crate::stored::{Placed, StoredEdit, StoredOp};
use std::collections::{HashMap, HashSet};
use std::ops::ControlFlow;
use vstd::prelude::*;

/// times set last by SetMeta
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

/// starts with NUL: no lookup asks for it
fn spare(ino: Ino) -> Vec<u8> {
    let mut name = vec![0];
    name.extend_from_slice(&ino.to_le_bytes());
    name
}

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

/// most runs in one record
const RUNS: usize = 4096;

/// one write per stretch. hole or short block ends it. a block cut
/// short is written as it was and cut again: its sum is of all of it
fn writes(ino: Ino, time: u64, blocks: impl Iterator<Item = (usize, Block)>) -> Vec<StoredEdit> {
    let mut all: Vec<(u64, Placed, Option<u64>)> = Vec::new();
    let mut end = None;
    for (k, block) in blocks {
        let off = k as u64 * BLOCK;
        if block.len == 0 {
            continue;
        }
        let joins = end == Some(off);
        let (addr, len) = (block.addr, block.of as u64);
        end = (block.len as u64 == BLOCK).then_some(off + BLOCK);
        let cut = (block.len < block.of).then_some(off + block.len as u64);
        match all.last_mut() {
            Some((_, data, short)) if joins && data.runs.len() < RUNS => {
                match data.runs.last_mut() {
                    Some(run) if run.addr + run.len == addr => run.len += len,
                    _ => data.runs.push(Extent { addr, len }),
                }
                data.sums.push(block.crc);
                *short = cut;
            }
            _ => all.push((
                off,
                Placed {
                    runs: vec![Extent { addr, len }],
                    sums: vec![block.crc],
                },
                cut,
            )),
        }
    }
    let edits = |(off, data, cut): (u64, Placed, Option<u64>)| {
        let write = Edit::Write {
            ino,
            off,
            data,
            time,
        };
        let cut = cut.map(|len| Edit::Truncate { ino, len, time });
        [write].into_iter().chain(cut)
    };
    all.into_iter().flat_map(edits).collect()
}

fn end(edits: &[StoredEdit]) -> u64 {
    match edits.last() {
        Some(Edit::Write { off, data, .. }) => {
            off + data.runs.iter().map(|run| run.len).sum::<u64>()
        }
        Some(Edit::Truncate { len, .. }) => *len,
        _ => 0,
    }
}

/// blocks before `first` in place
fn refill(edits: &mut Vec<StoredEdit>, ino: Ino, file: &File, first: usize, size: u64, time: u64) {
    let mut blocks = Vec::new();
    file.each(first..usize::MAX, |k, block| {
        blocks.push((k, *block));
        ControlFlow::Continue(())
    });
    let rest = writes(ino, time, blocks.iter().copied());
    let size = size.max(end(&rest));
    edits.extend(rest);
    if file.len() != size {
        let len = file.len();
        edits.push(Edit::Truncate { ino, len, time });
    }
    let kept = blocks.iter().filter(|(_, block)| block.is_kept());
    edits.extend(reserves(ino, file, kept.map(|(k, _)| *k), time));
}

/// one per run of blocks. ends with the file at the latest
fn reserves(
    ino: Ino,
    file: &File,
    blocks: impl Iterator<Item = usize>,
    time: u64,
) -> Vec<StoredEdit> {
    let mut runs: Vec<(u64, u64)> = Vec::new();
    for k in blocks {
        let (start, end) = (k as u64 * BLOCK, (k as u64 + 1) * BLOCK);
        match runs.last_mut() {
            Some((_, last)) if *last == start => *last = end,
            _ => runs.push((start, end)),
        }
    }
    let edit = |(off, end): (u64, u64)| Edit::Reserve {
        ino,
        off,
        len: end.min(file.len()) - off,
        time,
    };
    runs.into_iter().map(edit).collect()
}

/// overwrite and punch changed blocks. else cut and refill from there
fn repoint(edits: &mut Vec<StoredEdit>, ino: Ino, old: &File, new: &File) {
    let whole = (old.len() / BLOCK) as usize;
    let mut cut = (new.len() < old.len()).then_some((new.len() / BLOCK) as usize);
    let (mut over, mut holes, mut kept) = (Vec::new(), Vec::<(u64, u64)>::new(), Vec::new());
    new.changed(old, 0..usize::MAX, |k, block| {
        if cut.is_some_and(|cut| k >= cut) {
            return ControlFlow::Break(());
        }
        if k >= whole || block.len > 0 && (block.of as u64) < BLOCK {
            cut = Some(k);
            return ControlFlow::Break(());
        }
        let (start, end) = (k as u64 * BLOCK, (k as u64 + 1) * BLOCK);
        let hole = start + block.len as u64;
        if block.is_kept() {
            kept.push(k);
        }
        if block.len > 0 {
            let len = block.of;
            over.push((k, Block { len, ..*block }));
        }
        match holes.last_mut() {
            _ if hole == end => {}
            Some((_, last)) if *last == hole => *last = end,
            _ => holes.push((hole, end)),
        }
        ControlFlow::Continue(())
    });
    edits.extend(writes(ino, 0, over.into_iter()));
    edits.extend(holes.into_iter().map(|(off, end)| Edit::Punch {
        ino,
        off,
        len: end - off,
        time: 0,
    }));
    edits.extend(reserves(ino, new, kept.into_iter(), 0));
    let Some(cut) = cut else {
        if new.len() != old.len() {
            let len = new.len();
            edits.push(Edit::Truncate { ino, len, time: 0 });
        }
        return;
    };
    let len = cut as u64 * BLOCK;
    if len < old.len() {
        edits.push(Edit::Truncate { ino, len, time: 0 });
    }
    refill(edits, ino, new, cut, len.min(old.len()), 0);
}

fn missing<'a>(a: &'a Node, b: &Node) -> impl Iterator<Item = &'a Link<Vec<u8>>> + use<'a> {
    let theirs: Vec<Link<Vec<u8>>> = b.links.iter().map(copy).collect();
    (a.links.iter()).filter(move |link| !theirs.iter().any(|other| same(link, other)))
}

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
    /// dirs waiting under spare name, by origin dir
    parked: HashMap<Ino, Ino>,
    unplaced: HashSet<Ino>,
}

impl Delta<'_> {
    fn park(&mut self, ino: Ino, at: &Link<Vec<u8>>) {
        self.parked.insert(ino, at.dir);
        let to = Link {
            dir: at.dir,
            name: spare(ino),
        };
        self.edits.push(unstamped::rename(copy(at), to));
    }

    fn parked_at(&self, ino: Ino) -> Option<Link<Vec<u8>>> {
        let dir = *self.parked.get(&ino)?;
        Some(Link {
            dir,
            name: spare(ino),
        })
    }

    /// parents first: never lands below itself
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
            let Some(to) = node.links.first().map(copy) else {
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

/// order: unlink, park dirs, place top down, link
fn delta(was: &Fs, now: &Fs) -> Vec<StoredEdit> {
    let changes = was.nodes().diff(now.nodes());
    let mut d = Delta {
        now,
        edits: Vec::new(),
        parked: HashMap::new(),
        unplaced: HashSet::new(),
    };
    // changed, named dir: place to make nameless nodes
    let home = changes.iter().find_map(|(ino, _, new)| {
        let new = (*new)?;
        (new.is_dir() && (!new.links.is_empty() || *ino == ROOT)).then_some(*ino)
    });
    let spare_at = |dir: Ino, ino: Ino| Link {
        dir,
        name: spare(ino),
    };

    // orphan cannot be linked: keep a spare name meanwhile
    let mut held: HashMap<Ino, Link<Vec<u8>>> = HashMap::new();
    for &(ino, old, new) in &changes {
        let Some(old) = old.filter(|old| !old.is_dir()) else {
            continue;
        };
        let Some(new) = new else {
            d.edits
                .extend(old.links.iter().map(|at| unstamped::unlink(copy(at))));
            d.edits.push(Edit::Reap { ino });
            continue;
        };
        let keeps_one = old
            .links
            .iter()
            .any(|at| new.links.iter().any(|to| same(at, to)));
        if let (false, Some(first), false) = (keeps_one, old.links.first(), new.links.is_empty()) {
            let at = spare_at(first.dir, ino);
            d.edits.push(unstamped::link(ino, copy(&at)));
            held.insert(ino, at);
        }
        d.edits
            .extend(missing(old, new).map(|at| unstamped::unlink(copy(at))));
    }

    // edits stamp times: real ones go last, where wrong
    let mut settled: Vec<StoredEdit> = Vec::new();
    let mut leaving: Vec<(usize, Ino, bool)> = Vec::new();
    for &(ino, old, new) in &changes {
        let (old, new) = (old.filter(|n| n.is_dir()), new.filter(|n| n.is_dir()));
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
        let old = old.filter(|old| old.is_dir() == new.is_dir());
        // lone Create already has its times. one stamp serves data
        let plain = old.is_none()
            && new.links.len() == 1
            && new.xattrs.iter().next().is_none()
            && born(new.meta, new.is_dir()) == new.meta;
        let stamp = (plain && new.meta.mtime == new.meta.ctime).then_some(new.meta.mtime);
        let mut timed = false;
        if let Body::File(file) = &new.body {
            match old {
                Some(old) => {
                    let gained = missing(new, old).map(|at| unstamped::link(ino, copy(at)));
                    d.edits.extend(gained);
                    d.edits.extend(held.remove(&ino).map(unstamped::unlink));
                }
                None => {
                    let orphan = home.map(|home| spare_at(home, ino));
                    let Some(first) = new.links.first().map(copy).or(orphan) else {
                        continue;
                    };
                    d.edits.push(Edit::Create {
                        at: copy(&first),
                        ino,
                        dir: false,
                        meta: new.meta,
                    });
                    let more = new
                        .links
                        .iter()
                        .skip(1)
                        .map(|at| unstamped::link(ino, copy(at)));
                    d.edits.extend(more);
                    if new.links.is_empty() {
                        d.edits.push(unstamped::unlink(first));
                    }
                }
            }
            let before = d.edits.len();
            match old.map(|old| &old.body) {
                Some(Body::File(old)) => repoint(&mut d.edits, ino, old, file),
                _ => refill(&mut d.edits, ino, file, 0, 0, stamp.unwrap_or(0)),
            }
            timed = plain && (stamp.is_some() || d.edits.len() == before);
        } else if let (None, true, Some(home)) = (old, new.links.is_empty(), home) {
            let at = spare_at(home, ino);
            d.edits.push(Edit::Create {
                at: copy(&at),
                ino,
                dir: true,
                meta: new.meta,
            });
            d.edits.push(unstamped::unlink(at));
        }
        restate(&mut d.edits, ino, old.map(|old| &old.xattrs), &new.xattrs);
        // new owner clears set-id: owner first, mode after
        let owner = |meta: &Meta| (meta.uid, meta.gid);
        let handed = old.is_some_and(|old| owner(&old.meta) != owner(&new.meta));
        let set = Edit::SetMeta {
            ino,
            meta: new.meta,
        };
        settled.extend(handed.then(|| set.clone()));
        settled.extend((!timed).then_some(set));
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

fn restated(vols: &Volumes) -> impl Iterator<Item = (Vol, &Volume)> {
    vols.iter().filter(|(vol, _)| *vol != SCRATCH)
}

verus! {

/// volumes a plan restates
#[verifier::external_body]
pub fn sections(vols: &Volumes) -> usize {
    restated(vols).count()
}

/// `k`th volume. one at a time bounds plan memory
#[verifier::external_body]
pub fn section(vols: &Volumes, k: usize) -> Vec<StoredOp> {
    let Some((vol, volume)) = restated(vols).nth(k) else {
        return Vec::new();
    };
    let Some(parent) = vols.volume(volume.parent) else {
        return Vec::new();
    };
    let mut ops = vec![Op::Fork { from: volume.parent, to: vol }];
    let edits = delta(&parent.fs, &volume.fs);
    ops.extend(edits.into_iter().map(|edit| Op::Edit { vol, edit }));
    if volume.sealed {
        ops.push(Op::Seal { vol });
    }
    ops
}

} // verus!
