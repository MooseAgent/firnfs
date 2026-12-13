mod attr;
mod control;
mod engine;
mod fuse;
mod handles;
mod intake;
mod probe;
mod tally;
mod tar;

use engine::{Durability, Engine, Tuning};
use firn_core::disk::FileDisk;
use firn_core::model::{Edit, Meta, Op, Vol, ROOT, SCRATCH};
use firn_core::store::Store;
use std::path::Path;
use std::process::ExitCode;
use std::sync::Arc;
use std::time::Duration;

const USAGE: &str = "\
usage: firnfs mkfs <image> <size>[K|M|G] [--sparse]
       firnfs mount <image> <mountpoint> [options]
       firnfs fork <mountpoint> <volume> [<new volume>]
       firnfs seal <mountpoint> <volume>
       firnfs drop <mountpoint> <volume>
       firnfs apply <mountpoint> <volume> < layer.tar
       firnfs usage <mountpoint> <volume>
       firnfs stats <mountpoint>
       firnfs probe <image>

mkfs   creates <image> holding volume 1, empty, and writes every byte
       of the image once; --sparse skips that and leaves writes slower
mount  serves <image> at <mountpoint> until it is unmounted; each
       volume is a directory there, named by its number
fork   makes a new volume that starts as a copy of <volume>, which
       must be sealed, and prints its number; volume 0 is sealed and
       empty, so forking it makes an empty volume; <new volume> asks
       for a number, which must be free and above <volume>
seal   makes <volume> read-only for good
drop   removes <volume>; its forks have to go first
apply  unpacks a tar from standard input into <volume> as an image
       layer, whiteouts included, without a request per file; the
       volume answers nothing else until the stream ends
usage  prints how many files and directories <volume> made or changed
       since it was forked, and the bytes it wrote for them
stats  prints how many requests of each kind the mount has served and
       how long the server took over them
probe  measures the device that holds <image> and prints values for
       the tuning options; it writes a scratch file beside the image
       and removes it

--unshared          forks do not share cached pages, and opening a file
                    costs no round trip; for a filesystem that is not
                    forked
--relaxed           fsync returns at once; a crash may lose one commit
                    interval of acknowledged work, never its ordering
--io-uring          fail unless requests travel over io_uring

tuning, by what the device costs:
--commit-ms <n>     commit pending work every n milliseconds (default 50);
                    lower loses less under --relaxed and flushes more
--hash-budget <size>[K|M|G]
                    data a commit hashes to save a second flush (default
                    128K); raise it where a flush is slow, 0 where a
                    flush is free";

/// kernel checks permissions
const MOUNT_OPTIONS: &str = "fsname=firnfs,subtype=firnfs,default_permissions";

/// made by `mkfs`
const FIRST: Vol = 1;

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
        ["fork", mountpoint, vol] => fork(Path::new(mountpoint), vol, None),
        ["fork", mountpoint, vol, wanted] => fork(Path::new(mountpoint), vol, Some(wanted)),
        ["seal", mountpoint, vol] => {
            volume(vol).and_then(|vol| Ok(control::seal(Path::new(mountpoint), vol)?))
        }
        ["drop", mountpoint, vol] => {
            volume(vol).and_then(|vol| Ok(control::drop(Path::new(mountpoint), vol)?))
        }
        ["apply", mountpoint, vol] => volume(vol).and_then(|vol| {
            Ok(control::apply(
                Path::new(mountpoint),
                vol,
                std::io::stdin().lock(),
            )?)
        }),
        ["usage", mountpoint, vol] => volume(vol).and_then(|vol| {
            let (nodes, bytes) = control::usage(Path::new(mountpoint), vol)?;
            println!("{nodes} {bytes}");
            Ok(())
        }),
        ["stats", mountpoint] => stats(Path::new(mountpoint)),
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

fn volume(text: &str) -> Result<Vol, Failure> {
    text.parse()
        .map_err(|_| format!("bad volume: {text}").into())
}

fn fork(mountpoint: &Path, from: &str, wanted: Option<&str>) -> Result<(), Failure> {
    let wanted = wanted.map(volume).transpose()?;
    println!("{}", control::fork(mountpoint, volume(from)?, wanted)?);
    Ok(())
}

fn stats(mountpoint: &Path) -> Result<(), Failure> {
    print!("{}", tally::table(&control::stats(mountpoint)?));
    Ok(())
}

fn mkfs(image: &Path, size: &str, sparse: bool) -> Result<(), Failure> {
    let disk = FileDisk::create(image, parse_size(size)?, sparse)?;
    let mut store = Store::format(disk).map_err(|e| format!("format: {e:?}"))?;
    // root to whoever made the image
    let (uid, gid) = unsafe { (libc::getuid(), libc::getgid()) };
    let meta = Meta {
        mode: libc::S_IFDIR | 0o755,
        rdev: 0,
        uid,
        gid,
        mtime: attr::now(),
        ctime: attr::now(),
    };
    let fork = Op::Fork {
        from: SCRATCH,
        to: FIRST,
    };
    let own = Op::Edit {
        vol: FIRST,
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
    let mut shared = true;
    let mut transport = firn_fuse::Options::default();
    let mut options = options.iter();
    while let Some(option) = options.next() {
        match *option {
            "--relaxed" => durability = Durability::Relaxed,
            "--unshared" => shared = false,
            "--io-uring" => transport.require_io_uring = true,
            "--commit-ms" => {
                let millis = options.next().and_then(|n| n.parse().ok()).ok_or(USAGE)?;
                tuning.commit_every = Duration::from_millis(millis);
            }
            "--hash-budget" => tuning.hash_budget = parse_size(options.next().ok_or(USAGE)?)?,
            _ => return Err(USAGE.into()),
        }
    }
    let engine = Engine::open(FileDisk::open(image)?, durability, shared, tuning)
        .map_err(|e| format!("recover: {e:?}"))?;
    // root mount serves container roots. SAFETY: cannot fail
    let privileged = unsafe { libc::geteuid() } == 0;
    let rights = if privileged {
        ",allow_other,suid,dev"
    } else {
        ",nosuid,nodev"
    };
    let dev = firn_fuse::mount(mountpoint, &format!("{MOUNT_OPTIONS}{rights}"))?;
    firn_fuse::serve(dev, Arc::new(fuse::Mount::new(engine.clone())), transport)?;
    engine
        .commit()
        .map_err(|e| format!("final commit: {e:?}"))?;
    Ok(())
}
