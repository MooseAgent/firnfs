//! every block of every file, read and compared with its checksum

use super::{Engine, State};
use firn_core::disk::{image_offset, Fault, Found, Piece};
use firn_core::model::{Ino, Vol, BLOCK, ROOT};
use firn_core::tree::{Block, Body, File};
use std::fmt::Write;
use std::ops::ControlFlow;
use std::ptr;

/// how far a check is
#[derive(Clone, Copy, Default)]
pub struct Place {
    pub vol: Vol,
    pub ino: Ino,
    pub block: u64,
}

/// what one step of it found
#[derive(Default)]
pub struct Checked {
    /// None: that was all
    pub next: Option<Place>,
    pub blocks: u64,
    pub damaged: u64,
    pub said: String,
}

/// blocks in one step. a checkpoint waits for them
const BLOCKS: usize = 256;

/// damaged blocks named in one step
const LINES: usize = 32;

/// files looked at in one step, with `state` held for reading
const FILES: usize = 4096;

impl Engine {
    pub fn check(&self, from: Place) -> Checked {
        let (next, wanted, epoch) = {
            let state = self.view();
            let (next, wanted) = state.blocks(from);
            // blocks stay whose they are
            (next, wanted, self.epoch.read())
        };
        let mut buf = vec![0; BLOCKS * BLOCK as usize];
        let mut damaged = Vec::new();
        if self.reader.fetch(&found(&wanted), &mut buf).is_err() {
            damaged = (wanted.iter())
                .filter_map(|one| {
                    let read = self
                        .reader
                        .fetch(&found(std::slice::from_ref(one)), &mut buf);
                    Some((*one, read.err()?))
                })
                .collect();
        }
        drop(epoch);
        let mut checked = Checked {
            next,
            blocks: wanted.len() as u64,
            damaged: damaged.len() as u64,
            said: String::new(),
        };
        let state = self.view();
        let more = damaged.len().saturating_sub(LINES);
        for ((place, block), fault) in damaged.into_iter().take(LINES) {
            let path = state.path(place.vol, place.ino);
            let _ = writeln!(
                checked.said,
                "volume {}, {path}: bytes from {}, at byte {} of the image, {}",
                place.vol,
                place.block * BLOCK,
                image_offset(block.addr),
                match fault {
                    Fault::Device => "cannot be read",
                    Fault::Damaged(_) => "do not match their checksum",
                }
            );
        }
        if more > 0 {
            let _ = writeln!(checked.said, "and {more} blocks after these");
        }
        checked
    }
}

/// neighbours on the device in one read
fn found(blocks: &[(Place, Block)]) -> Found {
    let mut pieces: Vec<Piece> = Vec::new();
    for (_, block) in blocks {
        match pieces.last_mut() {
            Some(Piece { at: Some(at), len }) if *at + *len == block.addr => *len += BLOCK,
            _ => pieces.push(Piece {
                at: Some(block.addr),
                len: BLOCK,
            }),
        }
    }
    Found {
        pieces,
        sums: blocks.iter().map(|(_, block)| block.sum()).collect(),
    }
}

impl State {
    /// blocks that are a volume's own, from `from` on: a parent's are
    /// found with the parent. and where the next ones begin
    fn blocks(&self, from: Place) -> (Option<Place>, Vec<(Place, Block)>) {
        let mut wanted = Vec::new();
        let mut files = 0;
        let volumes = self.store.vols().iter().filter(|(vol, _)| *vol >= from.vol);
        for (vol, volume) in volumes {
            let nodes = volume.fs.nodes();
            let above = self.volume(volume.parent).map(|parent| parent.fs.nodes());
            let begin = match vol == from.vol {
                true => from,
                false => Place {
                    vol,
                    ..Place::default()
                },
            };
            let mut at = begin;
            while let Some(ino) = nodes.next(at.ino) {
                if ino != at.ino {
                    (at.ino, at.block) = (ino, 0);
                }
                if files == FILES || wanted.len() == BLOCKS {
                    return (Some(at), wanted);
                }
                files += 1;
                let node = nodes.get(ino);
                let was = above
                    .filter(|_| volume.parent != vol)
                    .and_then(|nodes| nodes.get(ino));
                let shared = matches!((node, was), (Some(a), Some(b)) if ptr::eq(a, b));
                if let (Some(Body::File(file)), false) = (node.map(|node| &node.body), shared) {
                    let empty = File::new();
                    let was = match was.map(|was| &was.body) {
                        Some(Body::File(was)) => was,
                        _ => &empty,
                    };
                    let mut next = None;
                    file.changed(was, at.block as usize..usize::MAX, |k, block| {
                        let block_at = Place {
                            block: k as u64,
                            ..at
                        };
                        if wanted.len() == BLOCKS {
                            next = Some(block_at);
                            return ControlFlow::Break(());
                        }
                        if block.len > 0 {
                            wanted.push((block_at, *block));
                        }
                        ControlFlow::Continue(())
                    });
                    if next.is_some() {
                        return (next, wanted);
                    }
                }
                (at.ino, at.block) = (ino + 1, 0);
            }
        }
        (None, wanted)
    }

    /// one of its names, from the volume's root
    fn path(&self, vol: Vol, ino: Ino) -> String {
        let mut names = Vec::new();
        let mut at = ino;
        while at != ROOT {
            let Some(link) = self.node(vol, at).and_then(|node| node.links.first()) else {
                return format!("removed file, inode {ino}");
            };
            names.push(String::from_utf8_lossy(&link.name).into_owned());
            at = link.dir;
        }
        names.reverse();
        names.join("/")
    }
}
