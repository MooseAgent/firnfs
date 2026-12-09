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

/// Writes that point a fresh file at the blocks `file` already has. Runs of
/// whole blocks stored back to back become one write.
fn refill(ops: &mut Vec<StoredOp>, ino: Ino, file: &File, mtime: u64) {
    let mut run: Option<(u64, Extent)> = None;
    let mut end = 0;
    for (k, block) in file.extents().iter().enumerate() {
        let off = k as u64 * BLOCK;
        match &mut run {
            Some((_, at))
                if at.len % BLOCK == 0 && at.addr + at.len == block.addr && block.len > 0 =>
            {
                at.len += block.len;
            }
            _ => {
                if let Some((off, data)) = run.take() {
                    ops.push(StoredOp::Write {
                        ino,
                        off,
                        data,
                        mtime,
                    });
                }
                if block.len > 0 {
                    run = Some((off, *block));
                }
            }
        }
        if block.len > 0 {
            end = off + block.len;
        }
        // A hole ends the run: the next block does not follow in the file.
        if block.len == 0 {
            if let Some((off, data)) = run.take() {
                ops.push(StoredOp::Write {
                    ino,
                    off,
                    data,
                    mtime,
                });
            }
        }
    }
    if let Some((off, data)) = run {
        ops.push(StoredOp::Write {
            ino,
            off,
            data,
            mtime,
        });
    }
    if file.len() != end {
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
    for (&ino, node) in nodes {
        if ino != ROOT && node.link.is_none() {
            let scratch = || Link { dir: ROOT, name: SCRATCH.to_vec() };
            create(&mut ops, scratch(), ino, node);
            ops.push(StoredOp::Unlink { at: scratch() });
        }
    }
    if let Some(root) = nodes.get(&ROOT) {
        ops.push(StoredOp::SetMeta { ino: ROOT, meta: root.meta });
    }
    let mut dirs = vec![ROOT];
    while let Some(dir) = dirs.pop() {
        let Some(Node { body: Body::Dir(names), .. }) = nodes.get(&dir) else { continue };
        for (name, ino) in names.iter() {
            let Some(node) = nodes.get(&ino) else { continue };
            create(&mut ops, Link { dir, name: name.to_vec() }, ino, node);
            if matches!(node.body, Body::Dir(_)) {
                dirs.push(ino);
            }
        }
    }
    ops
}

} // verus!
