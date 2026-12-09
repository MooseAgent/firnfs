//! Finds a short history that rebuilds a tree.
//!
//! Not verified, and it does not need to be: the store replays whatever
//! comes out of here and compares the result with the tree. A bug here can
//! make a checkpoint fail. It cannot make one wrong.

use super::fs::Fs;
use super::node::{Body, Node};
use crate::model::{Ino, Link, Op, ROOT};
use vstd::prelude::*;

/// Orphans are created under this name in the still-empty root, then
/// unlinked.
const SCRATCH: &[u8] = b"\0";

verus! {

pub enum Step {
    Root,
    Create { ino: Ino },
    Fill { ino: Ino },
    Orphan { ino: Ino },
    Detach,
}

#[verifier::external_body]
pub fn plan(fs: &Fs) -> Vec<Step> {
    let nodes = fs.nodes();
    let mut steps = Vec::new();
    let with_data = |steps: &mut Vec<Step>, ino: Ino, node: &Node| {
        if matches!(&node.body, Body::File(data) if !data.is_empty()) {
            steps.push(Step::Fill { ino });
        }
    };
    for (&ino, node) in nodes {
        if ino != ROOT && node.link.is_none() {
            steps.push(Step::Orphan { ino });
            with_data(&mut steps, ino, node);
            steps.push(Step::Detach);
        }
    }
    steps.push(Step::Root);
    let mut dirs = vec![ROOT];
    while let Some(dir) = dirs.pop() {
        let Some(Node { body: Body::Dir(names), .. }) = nodes.get(&dir) else { continue };
        for (_, ino) in names.iter() {
            let Some(node) = nodes.get(&ino) else { continue };
            steps.push(Step::Create { ino });
            with_data(&mut steps, ino, node);
            if matches!(node.body, Body::Dir(_)) {
                dirs.push(ino);
            }
        }
    }
    steps
}

#[verifier::external_body]
pub fn expand(fs: &Fs, step: &Step) -> Option<Op<Vec<u8>>> {
    let scratch = || Link { dir: ROOT, name: SCRATCH.to_vec() };
    let create = |ino: Ino, at: Link<Vec<u8>>| {
        let node = fs.nodes().get(&ino)?;
        Some(Op::Create { at, ino, dir: matches!(node.body, Body::Dir(_)), meta: node.meta })
    };
    match *step {
        Step::Root => Some(Op::SetMeta { ino: ROOT, meta: fs.nodes().get(&ROOT)?.meta }),
        Step::Create { ino } => {
            let link = fs.nodes().get(&ino)?.link.as_ref()?;
            create(ino, Link { dir: link.dir, name: link.name.clone() })
        },
        Step::Orphan { ino } => create(ino, scratch()),
        Step::Detach => Some(Op::Unlink { at: scratch() }),
        Step::Fill { ino } => {
            let node = fs.nodes().get(&ino)?;
            let Body::File(data) = &node.body else { return None };
            Some(Op::Write { ino, off: 0, data: data.clone(), mtime: node.meta.mtime })
        },
    }
}

} // verus!
