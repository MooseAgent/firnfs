//! puts a damaged log back from its second copy, before recovery.
//! unproved, and recovery does not rely on it: it writes only what
//! gives the log the digest its head names

use super::error::StoreError;
use super::layout::Layout;
use crate::disk::{read_vec, Disk};
use crate::hash::Hasher;
use crate::model::BLOCK;
use crate::wire::{get_head, put_head, Head};
use std::ops::Range;
use vstd::prelude::Ghost;

const SIZE: usize = BLOCK as usize;

/// damaged parts it tries both copies of
const PARTS: usize = 10;

/// what `heal` wrote
#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
pub struct Healed {
    pub log_bytes: u64,
    /// unreadable, now naming the commit the other names
    pub heads: u64,
}

/// a log half as the device has it. false: block not readable
struct Copy {
    bytes: Vec<u8>,
    readable: Vec<bool>,
}

impl Copy {
    fn read<D: Disk>(disk: &D, at: u64, len: usize) -> Copy {
        if let Ok(bytes) = read_vec(disk, at, len) {
            let readable = vec![true; len.div_ceil(SIZE)];
            return Copy { bytes, readable };
        }
        let mut bytes = Vec::with_capacity(len);
        let readable = (0..len)
            .step_by(SIZE)
            .map(|from| {
                let block = read_vec(disk, at + from as u64, SIZE.min(len - from));
                let readable = block.is_ok();
                bytes.extend(block.unwrap_or_else(|_| vec![0; SIZE.min(len - from)]));
                readable
            })
            .collect();
        Copy { bytes, readable }
    }

    fn block(&self, k: usize) -> &[u8] {
        let from = k * SIZE;
        &self.bytes[from..self.bytes.len().min(from + SIZE)]
    }
}

fn names(head: &Head, bytes: &[u8]) -> bool {
    let mut log = Hasher::new();
    log.feed(bytes);
    log.digest().same(&head.log)
}

/// blocks that differ
fn differing(ours: &Copy, other: &Copy) -> Vec<Range<usize>> {
    (0..ours.readable.len())
        .filter(|&k| !ours.readable[k] || !other.readable[k] || ours.block(k) != other.block(k))
        .map(|k| k..k + 1)
        .collect()
}

/// neighbours as one: damage comes in stretches
fn joined(blocks: &[Range<usize>]) -> Vec<Range<usize>> {
    let mut all: Vec<Range<usize>> = Vec::new();
    for block in blocks {
        match all.last_mut() {
            Some(last) if last.end == block.start => last.end = block.end,
            _ => all.push(block.clone()),
        }
    }
    all
}

/// which of `parts` to take from `other` to get what `head` names
fn mended(
    head: &Head,
    ours: &Copy,
    other: &Copy,
    parts: &[Range<usize>],
) -> Option<Vec<Range<usize>>> {
    if parts.len() > PARTS {
        return None;
    }
    // likeliest first: all of the damage is ours
    (1..1usize << parts.len()).rev().find_map(|taken| {
        let taken: Vec<Range<usize>> = (parts.iter().enumerate())
            .filter(|(k, _)| taken >> k & 1 == 1)
            .map(|(_, part)| part.clone())
            .collect();
        let mut mixed = ours.bytes.clone();
        for bytes in taken.iter().map(|part| in_bytes(part, ours.bytes.len())) {
            mixed[bytes.clone()].copy_from_slice(&other.bytes[bytes]);
        }
        names(head, &mixed).then_some(taken)
    })
}

fn in_bytes(blocks: &Range<usize>, len: usize) -> Range<usize> {
    blocks.start * SIZE..len.min(blocks.end * SIZE)
}

/// bytes put back. None: no mix of the two copies is the log
fn heal_log<D: Disk>(disk: &mut D, layout: Layout, head: &Head) -> Result<Option<u64>, StoreError> {
    let len = head.len as usize;
    let (at, copy_at) = match head.half {
        0 => (0, layout.room),
        _ => (layout.room, 0),
    };
    let ours = Copy::read(disk, at, len);
    if ours.readable.iter().all(|readable| *readable) && names(head, &ours.bytes) {
        return Ok(Some(0));
    }
    let other = Copy::read(disk, copy_at, len);
    let blocks = differing(&ours, &other);
    let taken = mended(head, &ours, &other, &joined(&blocks))
        .or_else(|| mended(head, &ours, &other, &blocks));
    let Some(taken) = taken else {
        return Ok(None);
    };
    let mut healed = 0;
    for bytes in taken.iter().map(|part| in_bytes(part, len)) {
        healed += bytes.len() as u64;
        let to = at + bytes.start as u64;
        (disk.write(to, &other.bytes[bytes], Ghost::assume_new())).map_err(|_| StoreError::Io)?;
    }
    disk.sync().map_err(|_| StoreError::Io)?;
    Ok(Some(healed))
}

/// for an image recovery refuses. what it writes, recovery judges
pub fn heal<D: Disk>(disk: &mut D) -> Result<Healed, StoreError> {
    let cap = disk.capacity();
    let layout = Layout::new(cap);
    let mut healed = Healed::default();
    let mut heads = Vec::new();
    let mut unreadable = Vec::new();
    for slot in 0..2 {
        match disk.read_head(slot) {
            Ok(bytes) => heads.extend(get_head(&bytes)),
            Err(_) => unreadable.push(slot),
        }
    }
    heads.retain(|head| {
        let fits = head.half <= 1 && head.safe <= head.len && head.len <= layout.room;
        head.size == cap && head.flags == 0 && fits
    });
    heads.sort_unstable_by_key(|head| std::cmp::Reverse(head.seq));
    let Some(newest) = heads.first() else {
        return Ok(healed);
    };
    for slot in unreadable {
        // a drive gives a bad sector a new place when it is written
        let below = Head {
            seq: newest.seq.saturating_sub(1),
            ..*newest
        };
        disk.write_head(slot, &put_head(&below), Ghost::assume_new())
            .and_then(|()| disk.sync())
            .map_err(|_| StoreError::Io)?;
        healed.heads += 1;
    }
    for head in &heads {
        if let Some(bytes) = heal_log(disk, layout, head)? {
            healed.log_bytes = bytes;
            break;
        }
    }
    Ok(healed)
}
