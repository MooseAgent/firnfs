//! a device that loses power or breaks when asked, as a file: `img` in
//! a filesystem this process serves. what a flush did not cover may be
//! there after a power cut, or not, or be garbage, a sector at a time

use super::Rng;
use firn_fuse::abi::{Attr, AttrOut, EntryOut, InHeader, OpenOut, StatfsOut, WriteOut};
use firn_fuse::{Errno, Op, Out, Serve};
use std::collections::BTreeSet;
use std::ops::Range;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::{Arc, Mutex, MutexGuard};
use std::thread;

const SECTOR: usize = 512;
const ROOT: u64 = 1;
const IMAGE: u64 = 2;

/// what fails, with EIO
#[derive(Clone, Default)]
pub struct Broken {
    pub reads: Range<u64>,
    pub writes: bool,
    pub flushes: bool,
}

struct Medium {
    now: Vec<u8>,
    /// as of the last flush
    stable: Vec<u8>,
    /// sectors written since
    loose: BTreeSet<usize>,
    broken: Broken,
    flushes: u64,
}

pub struct Device(Mutex<Medium>);

impl Device {
    fn new(bytes: Vec<u8>) -> Device {
        Device(Mutex::new(Medium {
            stable: bytes.clone(),
            now: bytes,
            loose: BTreeSet::new(),
            broken: Broken::default(),
            flushes: 0,
        }))
    }

    fn medium(&self) -> MutexGuard<'_, Medium> {
        self.0.lock().unwrap()
    }

    /// what may be left were power to fail now
    pub fn cut(&self, rng: &mut Rng) -> Vec<u8> {
        let medium = self.medium();
        let mut left = medium.stable.clone();
        // how far the device got with them, this time
        let kept = rng.below(11);
        for sector in &medium.loose {
            let bytes = sector * SECTOR..(sector + 1) * SECTOR;
            if rng.below(50) == 0 {
                // torn. bytes the write did not change stay: drives and
                // databases call it power-safe overwrite
                for at in bytes.filter(|&at| medium.now[at] != medium.stable[at]) {
                    left[at] = rng.next() as u8;
                }
            } else if rng.below(10) < kept {
                left[bytes.clone()].copy_from_slice(&medium.now[bytes]);
            }
        }
        left
    }

    pub fn breaks(&self, broken: Broken) {
        self.medium().broken = broken;
    }

    pub fn flushes(&self) -> u64 {
        self.medium().flushes
    }
}

fn attr(node: u64, size: usize) -> Attr {
    Attr {
        ino: node,
        size: size as u64,
        blocks: size.div_ceil(SECTOR) as u64,
        mode: match node {
            ROOT => libc::S_IFDIR | 0o755,
            _ => libc::S_IFREG | 0o600,
        },
        nlink: 1,
        // SAFETY: cannot fail
        uid: unsafe { libc::geteuid() },
        // SAFETY: cannot fail
        gid: unsafe { libc::getegid() },
        blksize: 4096,
        ..Default::default()
    }
}

impl Serve for Device {
    fn serve(&self, header: &InHeader, op: Op<'_>, out: &mut Out<'_>) -> Result<(), Errno> {
        let mut medium = self.medium();
        let medium = &mut *medium;
        match op {
            Op::Lookup { name: b"img" } => out.put(&EntryOut {
                nodeid: IMAGE,
                entry_valid: 60,
                attr_valid: 60,
                attr: attr(IMAGE, medium.now.len()),
                ..Default::default()
            }),
            Op::Lookup { .. } => Err(libc::ENOENT),
            Op::Getattr(_) | Op::Setattr(_) => out.put(&AttrOut {
                attr_valid: 60,
                attr: attr(header.nodeid, medium.now.len()),
                ..Default::default()
            }),
            Op::Open(_) | Op::Opendir => out.put(&OpenOut::default()),
            Op::Read(args) => {
                let from = (args.offset as usize).min(medium.now.len());
                let to = (from + args.size as usize).min(medium.now.len());
                let broken = &medium.broken.reads;
                if (from as u64) < broken.end && broken.start < to as u64 {
                    return Err(libc::EIO);
                }
                out.bytes(&medium.now[from..to])
            }
            Op::Write { args, data } => {
                if medium.broken.writes {
                    return Err(libc::EIO);
                }
                let at = args.offset as usize;
                let there = medium.now.get_mut(at..at + data.len());
                there.ok_or(libc::ENOSPC)?.copy_from_slice(data);
                let sectors = at / SECTOR..(at + data.len()).div_ceil(SECTOR);
                medium.loose.extend(sectors);
                out.put(&WriteOut {
                    size: data.len() as u32,
                    padding: 0,
                })
            }
            Op::Fsync => {
                if medium.broken.flushes {
                    return Err(libc::EIO);
                }
                for sector in std::mem::take(&mut medium.loose) {
                    let bytes = sector * SECTOR..(sector + 1) * SECTOR;
                    medium.stable[bytes.clone()].copy_from_slice(&medium.now[bytes]);
                }
                medium.flushes += 1;
                Ok(())
            }
            Op::Statfs => out.put(&StatfsOut::default()),
            Op::Release | Op::Releasedir(_) => Ok(()),
            _ => Err(libc::ENOSYS),
        }
    }

    fn say(&self, _text: &str) {}
}

/// drop leaves it to whoever still uses the image
pub struct Attached {
    pub device: Arc<Device>,
    at: PathBuf,
}

impl Attached {
    pub fn new(bytes: Vec<u8>, at: &Path) -> Attached {
        std::fs::create_dir_all(at).unwrap();
        let device = Arc::new(Device::new(bytes));
        let served = device.clone();
        let fuse = firn_fuse::mount(&firn_fuse::Mount {
            at,
            source: Path::new("device"),
            subtype: "device",
            block: None,
            flags: &[],
        })
        .unwrap();
        thread::spawn(move || firn_fuse::serve(fuse, served, Default::default()).unwrap());
        Attached {
            device,
            at: at.to_path_buf(),
        }
    }

    pub fn image(&self) -> PathBuf {
        self.at.join("img")
    }
}

impl Drop for Attached {
    fn drop(&mut self) {
        let _ = Command::new("fusermount3")
            .args(["-u", "-z"])
            .arg(&self.at)
            .status();
    }
}
