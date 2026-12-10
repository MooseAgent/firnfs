mod attr;
mod engine;
mod fuse;
mod probe;

use engine::{Durability, Engine, Tuning, HOME};
use firn_core::disk::FileDisk;
use firn_core::model::{Edit, Meta, Op, ROOT, SCRATCH};
use firn_core::store::Store;
use std::path::Path;
use std::process::ExitCode;
use std::sync::Arc;
use std::time::Duration;

const USAGE: &str = "\
usage: firnfs mkfs <image> <size>[K|M|G] [--sparse]
       firnfs mount <image> <mountpoint> [options]
       firnfs probe <image>

mkfs   creates <image> holding an empty filesystem and writes every
       byte of it once; --sparse skips that and leaves writes slower
mount  serves <image> at <mountpoint> until it is unmounted
probe  measures the device that holds <image> and prints values for
       the tuning options; it writes a scratch file beside the image
       and removes it

--relaxed           fsync returns at once; a crash may lose one commit
                    interval of acknowledged work, never its ordering
--writeback-cache   let the kernel batch small writes; faster for many
                    small overwrites, slower for create, unlink and fsync
--io-uring          fail unless requests travel over io_uring

tuning, by what the device costs:
--commit-ms <n>     commit pending work every n milliseconds (default 50);
                    lower loses less under --relaxed and flushes more
--hash-budget <size>[K|M|G]
                    data a commit hashes to save a second flush (default
                    128K); raise it where a flush is slow, 0 where a
                    flush is free";

/// The kernel checks permissions, so the server never has to.
const MOUNT_OPTIONS: &str = "fsname=firnfs,subtype=firnfs,default_permissions,nosuid,nodev";

type Failure = Box<dyn std::error::Error>;

fn main() -> ExitCode {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let args: Vec<&str> = args.iter().map(String::as_str).collect();
    let done = match args.as_slice() {
        ["mkfs", image, size] => mkfs(Path::new(image), size, false),
        ["mkfs", image, size, "--sparse"] => mkfs(Path::new(image), size, true),
        ["mount", image, mountpoint, options @ ..] => {
            mount(Path::new(image), Path::new(mountpoint), options)
        }
        ["probe", image] => probe::run(Path::new(image)).map_err(Failure::from),
        _ => Err(USAGE.into()),
    };
    match done {
        Ok(()) => ExitCode::SUCCESS,
        Err(failure) => {
            eprintln!("{failure}");
            ExitCode::FAILURE
        }
    }
}

fn parse_size(text: &str) -> Result<u64, Failure> {
    let (digits, unit) = match text.as_bytes().last() {
        Some(b'K') => (&text[..text.len() - 1], 1 << 10),
        Some(b'M') => (&text[..text.len() - 1], 1 << 20),
        Some(b'G') => (&text[..text.len() - 1], 1 << 30),
        _ => (text, 1),
    };
    digits
        .parse::<u64>()
        .ok()
        .and_then(|n| n.checked_mul(unit))
        .ok_or_else(|| format!("bad size: {text}").into())
}

fn mkfs(image: &Path, size: &str, sparse: bool) -> Result<(), Failure> {
    let disk = FileDisk::create(image, parse_size(size)?, sparse)?;
    let mut store = Store::format(disk).map_err(|e| format!("format: {e:?}"))?;
    // The root starts owned by uid 0. Hand it to whoever made the image.
    let (uid, gid) = unsafe { (libc::getuid(), libc::getgid()) };
    let meta = Meta {
        mode: libc::S_IFDIR | 0o755,
        uid,
        gid,
        mtime: attr::now(),
    };
    let fork = Op::Fork {
        from: SCRATCH,
        to: HOME,
    };
    let own = Op::Edit {
        vol: HOME,
        edit: Edit::SetMeta { ino: ROOT, meta },
    };
    for op in [fork, own] {
        store.mutate(&op).map_err(|e| format!("format: {e:?}"))?;
    }
    store.commit().map_err(|e| format!("format: {e:?}"))?;
    Ok(())
}

fn mount(image: &Path, mountpoint: &Path, options: &[&str]) -> Result<(), Failure> {
    let mut tuning = Tuning::default();
    let mut durability = Durability::Strict;
    let mut transport = firn_fuse::Options::default();
    let mut options = options.iter();
    while let Some(option) = options.next() {
        match *option {
            "--relaxed" => durability = Durability::Relaxed,
            "--writeback-cache" => transport.writeback_cache = true,
            "--io-uring" => transport.require_io_uring = true,
            "--commit-ms" => {
                let millis = options.next().and_then(|n| n.parse().ok()).ok_or(USAGE)?;
                tuning.commit_every = Duration::from_millis(millis);
            }
            "--hash-budget" => tuning.hash_budget = parse_size(options.next().ok_or(USAGE)?)?,
            _ => return Err(USAGE.into()),
        }
    }
    let engine = Engine::open(FileDisk::open(image)?, durability, tuning)
        .map_err(|e| format!("recover: {e:?}"))?;
    let dev = firn_fuse::mount(mountpoint, MOUNT_OPTIONS)?;
    firn_fuse::serve(dev, Arc::new(fuse::Mount::new(engine.clone())), transport)?;
    engine
        .commit()
        .map_err(|e| format!("final commit: {e:?}"))?;
    Ok(())
}
