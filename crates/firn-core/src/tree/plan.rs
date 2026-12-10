//! Finds a short history that rebuilds a tree.
//!
//! Not verified, and it does not need to be: the store replays whatever
//! comes out of here and compares the result with the tree. A bug here can
//! make a checkpoint fail. It cannot make one wrong.

use super::file::File;
use super::fs::Fs;
use super::node::{Body, Node};
use crate::disk::Extent;
use crate::model::{Ino, Link, BLOCK, ROOT};
use crate::stored::StoredOp;
use vstd::prelude::*;

/// Orphans are created under this name in the still-empty root, then
/// unlinked.
const SCRATCH: &[u8] = b"\0";

/// Writes that point a fresh file at the blocks `file` already has. Whole
/// blocks that follow each other both in the file and on the device become
/// one write.
fn refill(ops: &mut Vec<StoredOp>, ino: Ino, file: &File, mtime: u64) {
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
    ops.extend(runs.into_iter().map(|(off, data)| StoredOp::Write {
        ino,
        off,
        data,
        mtime,
    }));
    if file.len() != stored {
        ops.push(StoredOp::Truncate {
            ino,
            len: file.len(),
            mtime,
        });
    }
}

fn create(ops: &mut Vec<StoredOp>, at: Link<Vec<u8>>, ino: Ino, node: &Node) {
    ops.push(StoredOp::Create {
        at,
        ino,
        dir: matches!(node.body, Body::Dir(_)),
        meta: node.meta,
    });
    if let Body::File(file) = &node.body {
        refill(ops, ino, file, node.meta.mtime);
    }
}

verus! {

#[verifier::external_body]
pub fn plan(fs: &Fs) -> Vec<StoredOp> {
    let nodes = fs.nodes();
    let mut ops = Vec::new();
    for (ino, node) in nodes.iter() {
        if ino != ROOT && node.link.is_none() {
            let scratch = || Link { dir: ROOT, name: SCRATCH.to_vec() };
            create(&mut ops, scratch(), ino, node);
            ops.push(StoredOp::Unlink { at: scratch() });
        }
    }
    if let Some(root) = nodes.get(ROOT) {
        ops.push(StoredOp::SetMeta { ino: ROOT, meta: root.meta });
    }
    let mut dirs = vec![ROOT];
    while let Some(dir) = dirs.pop() {
        let Some(Node { body: Body::Dir(names), .. }) = nodes.get(dir) else { continue };
        for (name, ino) in names.iter() {
            let Some(node) = nodes.get(ino) else { continue };
            create(&mut ops, Link { dir, name: name.to_vec() }, ino, node);
            if matches!(node.body, Body::Dir(_)) {
                dirs.push(ino);
            }
        }
    }
    ops
}

} // verus!
