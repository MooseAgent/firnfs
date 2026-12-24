mod attr;
mod claim;
mod control;
mod engine;
mod fuse;
mod handles;
mod handover;
mod intake;
mod log;
mod probe;
mod serve;
mod stale;
mod tally;
mod tar;

use claim::Claim;
use engine::check::{Checked, Place};
use firn_core::disk::FileDisk;
use firn_core::model::{Edit, Meta, Op, Vol, BLOCK, ROOT, SCRATCH};
use firn_core::store::Store;
use std::path::Path;
use std::process::ExitCode;

const USAGE: &str = "\
usage: firnfs mkfs <image> <size>[K|M|G] [--sparse]
       firnfs mkfs <device> [--force]
       firnfs mount <image> <mountpoint> [options]
       firnfs fork <mountpoint> <volume> [<new volume>]
       firnfs seal <mountpoint> <volume>
       firnfs drop <mountpoint> <volume>
       firnfs apply <mountpoint> <volume> < layer.tar
       firnfs usage <mountpoint> <volume>
       firnfs check <image or mountpoint>
       firnfs stats <mountpoint>
       firnfs upgrade <mountpoint>
       firnfs probe <image>
       firnfs version

mkfs   creates <image> holding volume 1, empty, and writes every byte
       of the image once; --sparse skips that and leaves writes slower;
       a block device is taken whole, and only with --force if there is
       data at its start
mount  serves <image> at <mountpoint> until it is unmounted; each
       volume is a directory there, named by its number; SIGTERM
       unmounts it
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
check  reads every block of every file and compares it with its
       checksum, names the files with damaged blocks, and fails if
       there are any; an image that is mounted is checked by its
       mountpoint, while it is in use
stats  prints how many requests of each kind the mount has served and
       how long the server took over them
upgrade
       puts the firnfs that is now where the running one was started from
       in its place, under the same mount; programs on it keep their
       files and wait for a moment
probe  measures the device that holds <image> and prints values for
       the tuning options; it writes a scratch file beside the image
       and removes it

options may also be given as -o name,name=value

--volume <n>        <mountpoint> is volume <n> itself, as an ordinary
                    filesystem
--background        return once the filesystem is mounted, and serve it
                    from a process of its own that logs to syslog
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

/// made by `mkfs`
const FIRST: Vol = 1;

type Failure = Box<dyn std::error::Error>;

fn main() -> ExitCode {
    let args: Vec<String> = std::env::args().collect();
    let args: Vec<&str> = args.iter().map(String::as_str).collect();
    let (name, args) = args.split_first().unwrap_or((&"firnfs", &[]));
    let done = match args {
        args if name.ends_with("mount.fuse.firnfs") => serve::helper(args),
        ["mkfs", device] => take(device, false),
        ["mkfs", device, "--force"] => take(device, true),
        ["mkfs", image, size] => create(image, size, false),
        ["mkfs", image, size, "--sparse"] => create(image, size, true),
        ["mount", image, mountpoint, options @ ..] => {
            serve::mount(Path::new(image), Path::new(mountpoint), options)
        }
        ["upgrade", mountpoint] => control::upgrade(Path::new(mountpoint)),
        // by a server, for itself
        ["resume", version, handover @ ..] => serve::resume(version, handover),
        ["knock", mountpoint] => fuse::knock(Path::new(mountpoint)),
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
        ["check", at] => check(Path::new(at)),
        ["stats", mountpoint] => stats(Path::new(mountpoint)),
        ["version"] => {
            println!("{}", env!("CARGO_PKG_VERSION"));
            Ok(())
        }
        _ => Err(USAGE.into()),
    };
    match done {
        Ok(()) => ExitCode::SUCCESS,
        Err(failure) => {
            eprintln!("firnfs: {failure}");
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

fn check(at: &Path) -> Result<(), Failure> {
    let mut step: Box<dyn FnMut(Place) -> Result<Checked, Failure>> = match at.is_dir() {
        true => Box::new(|from| Ok(control::check(at, from)?)),
        false => {
            let (engine, claim) = serve::engine(at)?;
            // the log and its second copy, by their digest
            engine.rest()?;
            Box::new(move |from| {
                let _held = &claim;
                Ok(engine.check(from))
            })
        }
    };
    let (mut next, mut blocks, mut damaged) = (Some(Place::default()), 0, 0);
    while let Some(from) = next {
        let checked = step(from)?;
        print!("{}", checked.said);
        next = checked.next;
        blocks += checked.blocks;
        damaged += checked.damaged;
    }
    println!("{blocks} blocks of {BLOCK} bytes read, {damaged} damaged");
    match damaged {
        0 => Ok(()),
        _ => Err("some files are damaged: restore them from elsewhere".into()),
    }
}

fn stats(mountpoint: &Path) -> Result<(), Failure> {
    print!("{}", tally::table(&control::stats(mountpoint)?));
    Ok(())
}

fn take(device: &str, force: bool) -> Result<(), Failure> {
    let at = Path::new(device);
    let claim = serve::released(|| Claim::on(at));
    let disk = match &claim {
        Ok(_) => serve::released(|| FileDisk::device(at, force)),
        Err(e) => Err(std::io::Error::new(e.kind(), e.to_string())),
    };
    mkfs(device, disk)
}

fn create(image: &str, size: &str, sparse: bool) -> Result<(), Failure> {
    let disk = FileDisk::create(Path::new(image), parse_size(size)?, sparse);
    mkfs(image, disk)
}

fn mkfs(image: &str, disk: std::io::Result<FileDisk>) -> Result<(), Failure> {
    let failed = |e: &dyn std::fmt::Display| format!("cannot format {image}: {e}");
    let mut store = Store::format(disk.map_err(|e| failed(&e))?).map_err(|e| failed(&e))?;
    // root to whoever made the image
    let (uid, gid) = unsafe { (libc::getuid(), libc::getgid()) };
    let now = attr::now();
    let meta = Meta {
        mode: libc::S_IFDIR | 0o755,
        rdev: 0,
        uid,
        gid,
        mtime: now,
        ctime: now,
        atime: now,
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
        store.mutate(&op).map_err(|e| failed(&e))?;
    }
    store.commit().map_err(|e| failed(&e))?;
    Ok(())
}
