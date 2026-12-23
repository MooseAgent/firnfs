//! real mount against a plain directory, same random ops,
//! across remount and `kill -9`. tests the unverified shell.
//! skipped without `/dev/fuse`

mod bench;

use bench::{Bench, Rng};
use std::ffi::CString;
use std::fs::{self, File, FileTimes, OpenOptions, Permissions};
use std::io::{self, ErrorKind, Write};
use std::os::fd::AsRawFd;
use std::os::unix::ffi::OsStrExt;
use std::os::unix::fs::{chown, symlink, FileExt, MetadataExt, OpenOptionsExt, PermissionsExt};
use std::os::unix::process::CommandExt;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::time::{Duration, Instant, UNIX_EPOCH};

/// outcome in a form both filesystems agree on
fn step(rng: &mut Rng, root: &Path) -> String {
    let mut path = || {
        let depth = 1 + rng.below(3);
        (0..depth).fold(root.to_path_buf(), |path, _| {
            path.join(format!("n{}", rng.below(4)))
        })
    };
    let (a, b) = (path(), path());
    let bytes: Vec<u8> = (0..rng.below(5000)).map(|_| rng.next() as u8).collect();
    let offset = rng.below(8000);
    let key = format!("user.k{}", rng.below(2));
    // owner bits kept: non-root run must still read all
    let outcome = match rng.below(13) {
        12 => remove_xattr(&a, &key),
        11 => set_xattr(&a, &key, &bytes[..bytes.len().min(40)], 0),
        10 => fs::set_permissions(&a, Permissions::from_mode(0o700 | rng.below(0o100) as u32)),
        9 => fs::hard_link(&a, &b),
        0 => fs::create_dir(&a),
        1 => File::create(&a).and_then(|mut file| file.write_all(&bytes)),
        2 => File::options()
            .write(true)
            .open(&a)
            .and_then(|file| file.write_all_at(&bytes, offset)),
        3 => File::options()
            .write(true)
            .open(&a)
            .and_then(|file| file.set_len(offset)),
        4 => fs::remove_file(&a),
        5 => fs::remove_dir(&a),
        6 => fs::rename(&a, &b),
        7 => symlink(format!("n{}", rng.below(4)), &a),
        _ => fs::read(&a).map(drop),
    };
    format!("{:?}", outcome.map_err(|e| e.kind()))
}

fn snapshot(root: &Path) -> Vec<(PathBuf, String)> {
    fn walk(root: &Path, dir: &Path, out: &mut Vec<(PathBuf, String)>) {
        let mut entries: Vec<_> = fs::read_dir(dir)
            .unwrap()
            .map(|entry| entry.unwrap().path())
            .collect();
        entries.sort();
        for path in entries {
            let meta = fs::symlink_metadata(&path).unwrap();
            let content = if meta.is_symlink() {
                format!("-> {:?}", fs::read_link(&path).unwrap())
            } else if meta.is_dir() {
                // dir link counts not compared
                out.push((
                    path.strip_prefix(root).unwrap().to_path_buf(),
                    format!("{:o} dir {:?}", meta.mode(), xattr_names(&path)),
                ));
                walk(root, &path, out);
                continue;
            } else {
                format!("{:?}", fs::read(&path).unwrap())
            };
            let named = |path: &Path| -> Vec<_> {
                let value = |name: String| (xattr(path, &name), name);
                xattr_names(path).into_iter().map(value).collect()
            };
            let content = match meta.is_symlink() {
                true => content,
                false => format!("{content} {:?}", named(&path)),
            };
            out.push((
                path.strip_prefix(root).unwrap().to_path_buf(),
                format!("{:o} {} {content}", meta.mode(), meta.nlink()),
            ));
            if meta.is_dir() {
                walk(root, &path, out);
            }
        }
    }
    let mut out = Vec::new();
    walk(root, root, &mut out);
    out
}

fn copy(from: &Path, to: &Path) {
    let done = Command::new("cp").arg("-a").arg(from).arg(to).status();
    assert!(done.unwrap().success());
}

fn sync(dir: &Path) {
    File::open(dir).unwrap().sync_all().unwrap();
}

#[test]
fn mount_agrees_with_a_plain_directory() {
    let Some(mut bench) = Bench::new("agree") else {
        return;
    };
    bench.mount();
    let (mut ours, mut theirs) = (Rng(42), Rng(42));
    for round in 0..3000 {
        assert_eq!(
            step(&mut ours, &bench.mnt()),
            step(&mut theirs, &bench.reference()),
            "round {round}"
        );
    }
    let expected = snapshot(&bench.reference());
    assert_eq!(snapshot(&bench.mnt()), expected);

    bench.unmount();
    bench.mount();
    assert_eq!(snapshot(&bench.mnt()), expected, "after remount");

    sync(&bench.mnt());
    bench.kill();
    bench.mount();
    assert_eq!(snapshot(&bench.mnt()), expected, "after kill");
}

#[test]
fn space_comes_back_after_overwrites() {
    let Some(mut bench) = Bench::new("space") else {
        return;
    };
    bench.mount();
    let block = vec![7u8; 4 << 20];
    // 32 MiB usable: forty rewrites need reclaim
    for _ in 0..40 {
        fs::write(bench.mnt().join("big"), &block).unwrap();
    }
    assert_eq!(fs::read(bench.mnt().join("big")).unwrap(), block);
}

/// cut inside a block with no block free: was cut at the block's
/// start, and the retry after reclaim zeroed what should have stayed
#[test]
fn a_cut_on_a_full_device_keeps_what_is_before_it() {
    let Some(mut bench) = Bench::new("full") else {
        return;
    };
    bench.mount();
    let kept: Vec<u8> = (0..10_000u32).map(|i| (i % 251) as u8).collect();
    let victim = bench.mnt().join("victim");
    fs::write(&victim, &kept).unwrap();
    let fill = File::create(bench.mnt().join("fill")).unwrap();
    let chunk = vec![0xaau8; 64 << 10];
    while fill
        .write_all_at(&chunk, fill.metadata().unwrap().len())
        .is_ok()
        && fill.sync_all().is_ok()
    {}
    drop(fill);
    for len in [6000u64, 4097, 100] {
        File::options()
            .write(true)
            .open(&victim)
            .unwrap()
            .set_len(len)
            .unwrap();
        bench.unmount();
        bench.mount();
        assert_eq!(
            fs::read(&victim).unwrap(),
            kept[..len as usize],
            "cut at {len}"
        );
    }
    // grown again: zeros, not what was cut
    File::options()
        .write(true)
        .open(&victim)
        .unwrap()
        .set_len(5000)
        .unwrap();
    bench.unmount();
    bench.mount();
    let grown = fs::read(&victim).unwrap();
    assert_eq!(grown[..100], kept[..100]);
    assert!(grown[100..].iter().all(|byte| *byte == 0));
}

/// forks match plain copies. sealed parent unchanged
#[test]
fn forks_agree_with_plain_copies() {
    forks_agree("forks", &[]);
}

#[test]
fn unshared_forks_agree_with_plain_copies() {
    forks_agree("unshared", &["--unshared"]);
}

fn forks_agree(name: &str, options: &'static [&'static str]) {
    let Some(mut bench) = Bench::new(name) else {
        return;
    };
    bench.options = options;
    bench.mount();
    let plain = |vol: u64| bench.reference().join(vol.to_string());
    fs::create_dir(plain(1)).unwrap();
    let (mut ours, mut theirs) = (Rng(7), Rng(7));
    let mut work = |vol: u64, rounds: usize| {
        for round in 0..rounds {
            assert_eq!(
                step(&mut ours, &bench.vol(vol)),
                step(&mut theirs, &plain(vol)),
                "volume {vol}, round {round}"
            );
        }
    };
    work(1, 600);
    bench.seal(1);
    let (a, b) = (bench.fork(1), bench.fork(1));
    copy(&plain(1), &plain(a));
    copy(&plain(1), &plain(b));
    work(a, 600);
    work(b, 600);
    bench.seal(a);
    let c = bench.fork(a);
    copy(&plain(a), &plain(c));
    work(c, 600);
    work(b, 300);

    let all = [1, a, b, c];
    let expected: Vec<_> = all.iter().map(|vol| snapshot(&plain(*vol))).collect();
    let check = |bench: &Bench, when: &str| {
        for (vol, expected) in all.iter().zip(&expected) {
            assert_eq!(&snapshot(&bench.vol(*vol)), expected, "volume {vol} {when}");
        }
    };
    check(&bench, "at once");
    bench.unmount();
    bench.mount();
    check(&bench, "after remount");
    sync(&bench.top());
    bench.kill();
    bench.mount();
    check(&bench, "after kill");
}

/// first page in page cache
fn cached(file: &File) -> bool {
    // SAFETY: maps one page read-only, unmaps it
    unsafe {
        let page = libc::mmap(
            std::ptr::null_mut(),
            4096,
            libc::PROT_READ,
            libc::MAP_SHARED,
            file.as_raw_fd(),
            0,
        );
        assert_ne!(page, libc::MAP_FAILED);
        let mut resident = 0u8;
        assert_eq!(libc::mincore(page, 4096, &mut resident), 0);
        libc::munmap(page, 4096);
        resident & 1 == 1
    }
}

/// unchanged file: one inode, cache filled once for all forks.
/// first change: fork gets its own, others untouched
#[test]
fn forks_share_cached_pages_until_one_writes() {
    let Some(mut bench) = Bench::new("share") else {
        return;
    };
    bench.mount();
    let text = vec![b'x'; 3 * 4096];
    fs::write(bench.mnt().join("lib"), &text).unwrap();
    bench.seal(1);
    let (a, b) = (bench.fork(1), bench.fork(1));
    // fresh mount: nothing cached
    bench.unmount();
    bench.mount();
    let (in_a, in_b) = (bench.vol(a).join("lib"), bench.vol(b).join("lib"));
    assert!(!cached(&File::open(&in_b).unwrap()));
    assert_eq!(fs::read(&in_a).unwrap(), text);
    assert!(cached(&File::open(&in_b).unwrap()), "pages are not shared");

    let mut file = File::options().append(true).open(&in_a).unwrap();
    file.write_all(b"mine").unwrap();
    drop(file);
    assert_eq!(fs::read(&in_a).unwrap().len(), text.len() + 4);
    assert_eq!(fs::read(&in_b).unwrap(), text);
    assert_eq!(fs::read(bench.mnt().join("lib")).unwrap(), text);
    // inode number stays
    let ino = |path: &Path| fs::metadata(path).unwrap().ino();
    assert_eq!(ino(&in_a), ino(&in_b));

    fs::set_permissions(&in_b, Permissions::from_mode(0o600)).unwrap();
    let mode = |path: &Path| fs::metadata(path).unwrap().mode() & 0o777;
    assert_eq!((mode(&in_b), mode(&in_a)), (0o600, 0o644));
    assert_eq!(mode(&bench.mnt().join("lib")), 0o644);
}

#[test]
fn a_sealed_volume_refuses_every_change() {
    let Some(mut bench) = Bench::new("sealed") else {
        return;
    };
    bench.mount();
    let file = bench.mnt().join("file");
    fs::write(&file, b"kept").unwrap();
    fs::create_dir(bench.mnt().join("dir")).unwrap();
    bench.seal(1);
    let refused = |done: std::io::Result<()>| {
        assert_eq!(done.unwrap_err().kind(), ErrorKind::ReadOnlyFilesystem);
    };
    refused(fs::write(&file, b"lost"));
    refused(File::options().append(true).open(&file).map(drop));
    refused(fs::write(bench.mnt().join("new"), b""));
    refused(fs::remove_file(&file));
    refused(fs::rename(&file, bench.mnt().join("moved")));
    refused(fs::set_permissions(&file, Permissions::from_mode(0o600)));
    refused(fs::set_permissions(
        bench.mnt().join("dir"),
        Permissions::from_mode(0o700),
    ));
    assert_eq!(fs::read(&file).unwrap(), b"kept");

    let fork = bench.fork(1);
    assert!(bench.control("drop", 1).is_err(), "dropped under a fork");
    bench.control("drop", fork).unwrap();
    bench.control("drop", 1).unwrap();
    assert!(!bench.vol(1).exists());
    assert!(
        bench.control("drop", 0).is_err(),
        "dropped the empty volume"
    );
}

/// two names stay one file after first write in fork
#[test]
fn hard_links_in_a_fork_stay_one_file() {
    let Some(mut bench) = Bench::new("links") else {
        return;
    };
    bench.mount();
    let (one, two) = (bench.mnt().join("one"), bench.mnt().join("two"));
    fs::write(&one, b"base").unwrap();
    fs::hard_link(&one, &two).unwrap();
    assert_eq!(fs::metadata(&one).unwrap().nlink(), 2);
    bench.seal(1);
    let fork = bench.fork(1);
    let (one, two) = (bench.vol(fork).join("one"), bench.vol(fork).join("two"));
    assert_eq!(fs::read(&two).unwrap(), b"base");
    assert_eq!(fs::read(&one).unwrap(), b"base");
    fs::write(&one, b"changed").unwrap();
    let deadline = Instant::now() + Duration::from_secs(5);
    while fs::read(&two).unwrap() != b"changed" {
        assert!(
            Instant::now() < deadline,
            "the other name kept the old file"
        );
        std::thread::sleep(Duration::from_millis(1));
    }
    fs::remove_file(&one).unwrap();
    assert_eq!(fs::metadata(&two).unwrap().nlink(), 1);
    assert_eq!(fs::read(bench.mnt().join("two")).unwrap(), b"base");

    let pipe = bench.vol(fork).join("pipe");
    let made = Command::new("mkfifo").arg(&pipe).status().unwrap();
    assert!(made.success());
    assert_eq!(
        fs::metadata(&pipe).unwrap().mode() & libc::S_IFMT,
        libc::S_IFIFO
    );
}

/// concurrent first changes: each fork gets only its own writes
#[test]
fn concurrent_first_writes_stay_in_their_forks() {
    let Some(mut bench) = Bench::new("race") else {
        return;
    };
    bench.mount();
    const FILES: usize = 40;
    for n in 0..FILES {
        fs::write(bench.mnt().join(format!("f{n}")), format!("base{n}")).unwrap();
    }
    bench.seal(1);
    let forks: Vec<u64> = (0..4).map(|_| bench.fork(1)).collect();
    // two writers per fork, alternate files
    std::thread::scope(|scope| {
        for (at, fork) in forks.iter().enumerate() {
            for half in 0..2 {
                let dir = bench.vol(*fork);
                scope.spawn(move || {
                    for n in (half..FILES).step_by(2) {
                        let path = dir.join(format!("f{n}"));
                        match (n + at) % 3 {
                            0 => {
                                let mut file = File::options().append(true).open(&path).unwrap();
                                file.write_all(format!("+{at}").as_bytes()).unwrap();
                            }
                            1 => fs::write(&path, format!("new{at}")).unwrap(),
                            _ => fs::set_permissions(&path, Permissions::from_mode(0o600)).unwrap(),
                        }
                    }
                });
            }
        }
    });
    let check = |bench: &Bench| {
        for n in 0..FILES {
            let name = format!("f{n}");
            assert_eq!(
                fs::read(bench.mnt().join(&name)).unwrap(),
                format!("base{n}").as_bytes()
            );
            for (at, fork) in forks.iter().enumerate() {
                let path = bench.vol(*fork).join(&name);
                let (text, mode) = match (n + at) % 3 {
                    0 => (format!("base{n}+{at}"), 0o644),
                    1 => (format!("new{at}"), 0o644),
                    _ => (format!("base{n}"), 0o600),
                };
                assert_eq!(fs::read(&path).unwrap(), text.as_bytes(), "{path:?}");
                assert_eq!(
                    fs::metadata(&path).unwrap().mode() & 0o777,
                    mode,
                    "{path:?}"
                );
            }
        }
    };
    check(&bench);
    bench.unmount();
    bench.mount();
    check(&bench);
}

fn c_str(bytes: &[u8]) -> CString {
    CString::new(bytes).unwrap()
}

fn set_xattr(path: &Path, name: &str, value: &[u8], flags: i32) -> io::Result<()> {
    let (path, name) = (c_str(path.as_os_str().as_bytes()), c_str(name.as_bytes()));
    // SAFETY: NUL-terminated, `value` length as stated
    let done = unsafe {
        libc::setxattr(
            path.as_ptr(),
            name.as_ptr(),
            value.as_ptr().cast(),
            value.len(),
            flags,
        )
    };
    (done == 0)
        .then_some(())
        .ok_or_else(io::Error::last_os_error)
}

fn remove_xattr(path: &Path, name: &str) -> io::Result<()> {
    let (path, name) = (c_str(path.as_os_str().as_bytes()), c_str(name.as_bytes()));
    // SAFETY: NUL-terminated
    let done = unsafe { libc::removexattr(path.as_ptr(), name.as_ptr()) };
    (done == 0)
        .then_some(())
        .ok_or_else(io::Error::last_os_error)
}

fn xattr(path: &Path, name: &str) -> Option<Vec<u8>> {
    let (path, name) = (c_str(path.as_os_str().as_bytes()), c_str(name.as_bytes()));
    let mut value = vec![0u8; 1 << 16];
    // SAFETY: NUL-terminated, `value` length as stated
    let len = unsafe {
        libc::getxattr(
            path.as_ptr(),
            name.as_ptr(),
            value.as_mut_ptr().cast(),
            value.len(),
        )
    };
    value.truncate(usize::try_from(len).ok()?);
    Some(value)
}

fn xattr_names(path: &Path) -> Vec<String> {
    let path = c_str(path.as_os_str().as_bytes());
    let mut list = vec![0u8; 1 << 16];
    // SAFETY: NUL-terminated, `list` length as stated
    let len = unsafe { libc::listxattr(path.as_ptr(), list.as_mut_ptr().cast(), list.len()) };
    list.truncate(usize::try_from(len).unwrap());
    let mut names: Vec<String> = list
        .split(|byte| *byte == 0)
        .filter(|name| !name.is_empty())
        .map(|name| String::from_utf8_lossy(name).into_owned())
        .collect();
    names.sort();
    names
}

fn errno(done: io::Result<()>) -> Option<i32> {
    done.err().and_then(|e| e.raw_os_error())
}

#[test]
fn extended_attributes_follow_their_file() {
    extended_attributes("xattr", &[]);
}

#[test]
fn unshared_extended_attributes_follow_their_file() {
    extended_attributes("xattr-unshared", &["--unshared"]);
}

fn extended_attributes(name: &str, options: &'static [&'static str]) {
    let Some(mut bench) = Bench::new(name) else {
        return;
    };
    bench.options = options;
    bench.mount();
    let (file, dir) = (bench.mnt().join("f"), bench.mnt().join("d"));
    fs::write(&file, "data").unwrap();
    fs::create_dir(&dir).unwrap();
    let big = vec![7u8; 1 << 16];

    set_xattr(&file, "user.a", b"1", 0).unwrap();
    set_xattr(&file, "user.big", &big, libc::XATTR_CREATE).unwrap();
    set_xattr(&dir, "user.b", b"2", 0).unwrap();
    assert_eq!(
        errno(set_xattr(&file, "user.a", b"x", libc::XATTR_CREATE)),
        Some(libc::EEXIST)
    );
    assert_eq!(
        errno(set_xattr(&file, "user.no", b"x", libc::XATTR_REPLACE)),
        Some(libc::ENODATA)
    );
    assert_eq!(errno(remove_xattr(&file, "user.no")), Some(libc::ENODATA));
    assert!(set_xattr(&file, "system.posix_acl_access", b"x", 0).is_err());
    set_xattr(&file, "user.a", b"one", libc::XATTR_REPLACE).unwrap();
    set_xattr(&file, "user.gone", b"", 0).unwrap();
    assert_eq!(xattr(&file, "user.gone").unwrap(), b"");
    remove_xattr(&file, "user.gone").unwrap();

    bench.seal(1);
    let fork = bench.fork(1);
    let (forked, forked_dir) = (bench.vol(fork).join("f"), bench.vol(fork).join("d"));
    assert_eq!(
        errno(set_xattr(&file, "user.a", b"x", 0)),
        Some(libc::EROFS)
    );
    assert_eq!(xattr(&forked, "user.a").unwrap(), b"one");
    set_xattr(&forked, "user.a", b"forked", 0).unwrap();
    set_xattr(&forked, "user.new", b"3", 0).unwrap();
    remove_xattr(&forked_dir, "user.b").unwrap();
    fs::write(bench.vol(fork).join("g"), "g").unwrap();
    set_xattr(&bench.vol(fork).join("g"), "user.g", b"4", 0).unwrap();

    let check = |bench: &Bench| {
        assert_eq!(xattr_names(&file), ["user.a", "user.big"]);
        assert_eq!(xattr(&file, "user.a").unwrap(), b"one");
        assert_eq!(xattr(&file, "user.big").unwrap(), big);
        assert_eq!(xattr(&file, "user.no"), None);
        assert_eq!(xattr(&dir, "user.b").unwrap(), b"2");
        assert_eq!(xattr_names(&forked), ["user.a", "user.big", "user.new"]);
        assert_eq!(xattr(&forked, "user.a").unwrap(), b"forked");
        assert_eq!(xattr(&forked, "user.big").unwrap(), big);
        assert_eq!(fs::read(&forked).unwrap(), b"data");
        assert!(xattr_names(&forked_dir).is_empty());
        assert_eq!(xattr(&bench.vol(fork).join("g"), "user.g").unwrap(), b"4");
        assert!(xattr_names(&bench.top()).is_empty());
    };
    check(&bench);
    bench.unmount();
    bench.mount();
    check(&bench);
}

/// set-id bytes and bits change together or not at all
#[test]
fn a_set_id_file_keeps_its_bytes_from_plain_callers() {
    let Some(mut bench) = Bench::new("setid") else {
        return;
    };
    bench.mount();
    // SAFETY: cannot fail
    let root = unsafe { libc::geteuid() } == 0;
    let mode = |file: &Path| fs::metadata(file).unwrap().mode() & 0o7777;
    let chmod =
        |file: &Path, mode| fs::set_permissions(file, Permissions::from_mode(mode)).unwrap();
    // as an unprivileged caller
    let plainly = |line: &str, file: &Path| {
        let mut shell = Command::new("sh");
        shell.args(["-c", line, "sh"]).arg(file);
        if root {
            shell.uid(1000).gid(1000);
        }
        shell.output().unwrap()
    };

    let file = bench.mnt().join("tool");
    let made = File::options()
        .write(true)
        .create_new(true)
        .mode(0o6755)
        .open(&file);
    made.unwrap().write_all(b"vouched").unwrap();
    assert_eq!(mode(&file), 0o755, "a new file lends an identity");

    chmod(&file, 0o6777);
    for line in [
        r#"printf x >> "$1""#,
        r#": > "$1""#,
        r#"truncate -s 1 "$1""#,
    ] {
        assert!(
            !plainly(line, &file).status.success(),
            "{line} changed a set-id file"
        );
    }
    assert_eq!(fs::read(&file).unwrap(), b"vouched");
    assert_eq!(mode(&file), 0o6777);
    if !root {
        let refused = File::options()
            .append(true)
            .open(&file)
            .unwrap()
            .write_all(b"x");
        assert_eq!(refused.unwrap_err().raw_os_error(), Some(libc::ETXTBSY));
    }

    chmod(&file, 0o777);
    assert!(plainly(r#"printf x >> "$1""#, &file).status.success());
    assert_eq!(fs::read(&file).unwrap(), b"vouchedx");

    if root {
        // what runs as the owner is what the owner left
        let tool = bench.mnt().join("id");
        fs::copy("/usr/bin/id", &tool).unwrap();
        chmod(&tool, 0o4777);
        let before = fs::read(&tool).unwrap();
        assert!(!plainly(r#"printf x >> "$1""#, &tool).status.success());
        assert_eq!(fs::read(&tool).unwrap(), before);
        let ran = plainly(r#""$1" -u"#, &tool);
        assert_eq!(String::from_utf8_lossy(&ran.stdout).trim(), "0");

        // trusted caller: bytes change, bits stay
        chmod(&file, 0o6755);
        File::options()
            .append(true)
            .open(&file)
            .unwrap()
            .write_all(b"+")
            .unwrap();
        assert_eq!(mode(&file), 0o6755);

        // kernel removes capabilities itself
        let caps = [0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0];
        let grant = |file: &Path| set_xattr(file, "security.capability", &caps, 0).unwrap();
        let granted = |file: &Path| xattr(file, "security.capability").is_some();
        grant(&file);
        File::options()
            .append(true)
            .open(&file)
            .unwrap()
            .write_all(b"+")
            .unwrap();
        assert!(!granted(&file), "a write keeps capabilities");
        grant(&file);
        File::options()
            .write(true)
            .open(&file)
            .unwrap()
            .set_len(1)
            .unwrap();
        assert!(!granted(&file), "a truncate keeps capabilities");
        grant(&file);
        chown(&file, Some(1), Some(1)).unwrap();
        assert!(!granted(&file), "a new owner keeps capabilities");
        assert_eq!(mode(&file), 0o755, "a new owner keeps set-id bits");

        // setgid dir hands group down
        let dir = bench.mnt().join("shared");
        fs::create_dir(&dir).unwrap();
        chown(&dir, None, Some(7)).unwrap();
        chmod(&dir, 0o2775);
        fs::write(dir.join("f"), "").unwrap();
        fs::create_dir(dir.join("d")).unwrap();
        assert_eq!(fs::metadata(dir.join("f")).unwrap().gid(), 7);
        assert_eq!(fs::metadata(dir.join("d")).unwrap().gid(), 7);
        assert_eq!(mode(&dir.join("d")) & 0o2000, 0o2000);
    }
    let kept = mode(&file);
    bench.unmount();
    bench.mount();
    assert_eq!(mode(&file), kept);
}

/// root only
#[test]
fn a_device_node_keeps_its_number() {
    // SAFETY: cannot fail
    if unsafe { libc::geteuid() } != 0 {
        eprintln!("skipped: not root");
        return;
    }
    let Some(mut bench) = Bench::new("device") else {
        return;
    };
    bench.mount();
    let null = bench.mnt().join("null");
    let number = libc::makedev(1, 3);
    let path = c_str(null.as_os_str().as_bytes());
    // SAFETY: NUL-terminated
    assert_eq!(
        unsafe { libc::mknod(path.as_ptr(), libc::S_IFCHR | 0o666, number) },
        0
    );
    bench.seal(1);
    let fork = bench.fork(1);
    let check = |bench: &Bench| {
        for node in [&null, &bench.vol(fork).join("null")] {
            let meta = fs::metadata(node).unwrap();
            assert_eq!(meta.mode() & libc::S_IFMT, libc::S_IFCHR);
            assert_eq!(meta.rdev(), number);
            assert_eq!(fs::read(node).unwrap(), b"");
        }
    };
    check(&bench);
    bench.unmount();
    bench.mount();
    check(&bench);
}

/// writeback cache: kernel stamps, on a coarse clock
const TICK: Duration = Duration::from_millis(20);

#[test]
fn times_follow_changes() {
    let Some(mut bench) = Bench::new("times") else {
        return;
    };
    bench.mount();
    let (dir, file) = (bench.mnt().join("d"), bench.mnt().join("d/f"));
    fs::create_dir(&dir).unwrap();
    let times = |path: &Path| {
        let meta = fs::symlink_metadata(path).unwrap();
        let nanos = |secs: i64, nsec: i64| secs * 1_000_000_000 + nsec;
        (
            nanos(meta.mtime(), meta.mtime_nsec()),
            nanos(meta.ctime(), meta.ctime_nsec()),
        )
    };
    // which of (mtime, ctime) moved
    let moved = |path: &Path, change: &dyn Fn()| {
        let before = times(path);
        std::thread::sleep(TICK);
        change();
        let after = times(path);
        (after.0 > before.0, after.1 > before.1)
    };
    let other = bench.mnt().join("d/g");
    assert_eq!(
        moved(&dir, &|| fs::write(&file, "x").unwrap()),
        (true, true)
    );
    assert_eq!(
        moved(&dir, &|| fs::write(&file, "y").unwrap()),
        (false, false)
    );
    assert_eq!(
        moved(&file, &|| fs::write(&file, "z").unwrap()),
        (true, true)
    );
    let chmod = || fs::set_permissions(&file, Permissions::from_mode(0o600)).unwrap();
    assert_eq!(moved(&file, &chmod), (false, true));
    assert_eq!(
        moved(&file, &|| set_xattr(&file, "user.a", b"1", 0).unwrap()),
        (false, true)
    );
    assert_eq!(
        moved(&file, &|| fs::hard_link(&file, &other).unwrap()),
        (false, true)
    );
    assert_eq!(
        moved(&dir, &|| fs::remove_file(&other).unwrap()),
        (true, true)
    );
    let before = times(&file);
    std::thread::sleep(TICK);
    fs::rename(&file, &other).unwrap();
    let after = times(&other);
    assert!(
        after.0 == before.0 && after.1 > before.1,
        "a rename moves ctime alone"
    );
    assert_eq!(
        moved(&dir, &|| fs::rename(&other, &file).unwrap()),
        (true, true)
    );
    assert_eq!(
        moved(&dir, &|| fs::create_dir(dir.join("sub")).unwrap()),
        (true, true)
    );
    assert_eq!(
        moved(&dir, &|| fs::remove_dir(dir.join("sub")).unwrap()),
        (true, true)
    );

    bench.seal(1);
    let fork = bench.fork(1);
    let (forked_dir, forked) = (bench.vol(fork).join("d"), bench.vol(fork).join("d/f"));
    assert_eq!(times(&forked_dir), times(&dir));
    assert_eq!(times(&forked), times(&file));
    let (kept_dir, kept) = (times(&dir), times(&file));
    assert_eq!(
        moved(&forked_dir, &|| fs::write(forked_dir.join("new"), "")
            .unwrap()),
        (true, true)
    );
    let chmod = || fs::set_permissions(&forked, Permissions::from_mode(0o644)).unwrap();
    assert_eq!(moved(&forked, &chmod), (false, true));
    let now = (times(&forked_dir), times(&forked));
    bench.unmount();
    bench.mount();
    assert_eq!((times(&dir), times(&file)), (kept_dir, kept));
    assert_eq!((times(&forked_dir), times(&forked)), now);
}

/// reading does not move it, as on a noatime mount
#[test]
fn an_access_time_stays_as_set() {
    let Some(mut bench) = Bench::new("atime") else {
        return;
    };
    bench.mount();
    let path = bench.mnt().join("f");
    fs::write(&path, "x").unwrap();
    let (read, changed) = (
        UNIX_EPOCH + Duration::new(1_000_000_000, 5),
        UNIX_EPOCH + Duration::new(1_100_000_000, 7),
    );
    let set = FileTimes::new().set_accessed(read).set_modified(changed);
    let file = File::options().write(true).open(&path).unwrap();
    file.set_times(set).unwrap();
    drop(file);
    let kept = || {
        assert_eq!(fs::read_to_string(&path).unwrap(), "x");
        let meta = fs::metadata(&path).unwrap();
        assert_eq!(meta.accessed().unwrap(), read);
        assert_eq!(meta.modified().unwrap(), changed);
    };
    kept();
    bench.unmount();
    bench.mount();
    kept();
}

fn served(bench: &Bench, kind: &str) -> u64 {
    let stats = Command::new(env!("CARGO_BIN_EXE_firnfs"))
        .arg("stats")
        .arg(bench.top())
        .output()
        .unwrap();
    assert!(stats.status.success());
    let table = String::from_utf8(stats.stdout).unwrap();
    let line = table.lines().find(|line| line.starts_with(kind));
    line.map_or(0, |line| {
        line.split_whitespace().nth(1).unwrap().parse().unwrap()
    })
}

/// the kernel keeps a file's times. what it shows has to be what is stored
#[test]
fn times_of_direct_writes_stay_after_a_remount() {
    let Some(mut bench) = Bench::new("direct-times") else {
        return;
    };
    bench.mount();
    #[repr(align(4096))]
    struct Page([u8; 4096]);
    let path = |i: usize| bench_file(&bench, i);
    for i in 0..4000 {
        let file = OpenOptions::new()
            .create(true)
            .truncate(true)
            .write(true)
            .custom_flags(libc::O_DIRECT)
            .open(path(i))
            .unwrap();
        file.write_all_at(&Page([1; 4096]).0, 0).unwrap();
        file.write_all_at(&Page([2; 4096]).0, 0).unwrap();
    }
    let times = |bench: &Bench| -> Vec<(i64, i64, i64)> {
        (0..4000)
            .map(|i| fs::metadata(bench_file(bench, i)).unwrap())
            .map(|meta| (meta.mtime(), meta.mtime_nsec(), meta.ctime_nsec()))
            .collect()
    };
    let shown = times(&bench);
    bench.unmount();
    bench.mount();
    let stored = times(&bench);
    let moved = shown.iter().zip(&stored).filter(|(a, b)| a != b).count();
    assert_eq!(moved, 0);
}

fn bench_file(bench: &Bench, i: usize) -> PathBuf {
    bench.mnt().join(format!("f{i}"))
}

/// any user can make one, by accident too
#[test]
fn a_long_file_costs_the_server_what_it_holds() {
    let Some(mut bench) = Bench::new("long") else {
        return;
    };
    bench.mount();
    let path = bench.mnt().join("f");
    let file = File::create_new(&path).unwrap();
    let ends: Vec<u64> = (13..=43).map(|bits| (1 << bits) - 1).collect();
    for end in &ends {
        file.write_all_at(b"x", *end).unwrap();
    }
    file.sync_all().unwrap();
    let small = |bench: &Bench| {
        let pid = bench.server.as_ref().unwrap().id();
        let status = fs::read_to_string(format!("/proc/{pid}/status")).unwrap();
        let line = status.lines().find(|line| line.starts_with("VmHWM"));
        let peak = line.unwrap().split_whitespace().nth(1).unwrap();
        assert!(peak.parse::<u64>().unwrap() < 64 << 10, "{peak} KiB");
    };
    small(&bench);
    drop(file);
    bench.unmount();
    bench.mount();
    let file = File::open(&path).unwrap();
    assert_eq!(file.metadata().unwrap().len(), 1 << 43);
    for end in &ends {
        let mut there = [0; 2];
        file.read_exact_at(&mut there, end - 1).unwrap();
        assert_eq!(&there, b"\0x");
    }
    small(&bench);
}

#[test]
fn fallocate_moves_the_end_of_a_file() {
    let Some(mut bench) = Bench::new("fallocate") else {
        return;
    };
    bench.mount();
    let path = bench.mnt().join("f");
    fs::write(&path, "abc").unwrap();
    let file = OpenOptions::new().write(true).open(&path).unwrap();
    let shape = || {
        let meta = fs::metadata(&path).unwrap();
        (meta.len(), meta.blocks() / 8)
    };

    allocate(&file, libc::FALLOC_FL_KEEP_SIZE, 0, 1 << 20).unwrap();
    assert_eq!(shape(), (3, 1));
    // libc's way. refused, it writes a byte per block
    let writes = served(&bench, "write");
    // SAFETY: open descriptor
    let done = unsafe { libc::posix_fallocate(file.as_raw_fd(), 0, 1 << 20) };
    assert_eq!(done, 0);
    assert_eq!(served(&bench, "write"), writes);
    assert_eq!(shape(), (1 << 20, 256));
    let mut expected = vec![0u8; 1 << 20];
    expected[..3].copy_from_slice(b"abc");
    assert_eq!(fs::read(&path).unwrap(), expected);
    allocate(&file, 0, 4096, 4096).unwrap();
    assert_eq!(shape(), (1 << 20, 256));
    let shift = allocate(&file, libc::FALLOC_FL_COLLAPSE_RANGE, 0, 4096);
    assert_eq!(shift.unwrap_err().raw_os_error(), Some(libc::EOPNOTSUPP));
    assert_eq!(fs::read(&path).unwrap(), expected);
}

fn allocate(file: &File, mode: i32, from: u64, len: u64) -> io::Result<()> {
    // SAFETY: open descriptor
    match unsafe { libc::fallocate(file.as_raw_fd(), mode, from as i64, len as i64) } {
        0 => Ok(()),
        _ => Err(io::Error::last_os_error()),
    }
}

#[test]
fn punched_ranges_read_zero_and_hold_no_blocks() {
    let Some(mut bench) = Bench::new("punch") else {
        return;
    };
    bench.mount();
    let path = bench.mnt().join("f");
    let mut expected: Vec<u8> = (0..40_000u32).map(|i| (i % 251) as u8 + 1).collect();
    fs::write(&path, &expected).unwrap();
    let held = |path: &Path| fs::metadata(path).unwrap().blocks() / 8;
    assert_eq!(held(&path), 10);
    bench.seal(1);
    let copy = bench.vol(bench.fork(1)).join("f");
    let file = OpenOptions::new().write(true).open(&copy).unwrap();
    let zero = |mode, from: usize, to: usize, expected: &mut Vec<u8>| {
        allocate(&file, mode, from as u64, (to - from) as u64).unwrap();
        if mode & libc::FALLOC_FL_KEEP_SIZE == 0 && to > expected.len() {
            expected.resize(to, 0);
        }
        let end = to.min(expected.len());
        expected[from.min(end)..end].fill(0);
        assert!(fs::read(&copy).unwrap() == *expected, "{from}..{to}");
    };
    let punch = libc::FALLOC_FL_PUNCH_HOLE | libc::FALLOC_FL_KEEP_SIZE;
    // whole blocks, inside one, across edges, over the end
    zero(punch, 4096, 12288, &mut expected);
    assert_eq!(held(&copy), 8);
    zero(punch, 13000, 13100, &mut expected);
    assert_eq!(held(&copy), 8);
    zero(punch, 17000, 25000, &mut expected);
    assert_eq!(held(&copy), 7);
    zero(punch, 36000, 50_000, &mut expected);
    assert_eq!(held(&copy), 6);
    // zeroed, and room kept for all of it
    zero(libc::FALLOC_FL_ZERO_RANGE, 30_000, 60_000, &mut expected);
    assert_eq!(held(&copy), 12);
    // parent keeps its data
    assert_eq!(held(&path), 10);
    drop(file);
    bench.unmount();
    bench.mount();
    assert!(fs::read(&copy).unwrap() == expected);
    assert_eq!(held(&copy), 12);
}

/// kernel caches listings: every change must show
#[test]
fn a_listing_follows_its_directory() {
    let Some(mut bench) = Bench::new("listing") else {
        return;
    };
    bench.mount();
    let names = |dir: &Path| {
        let mut names: Vec<String> = (fs::read_dir(dir).unwrap())
            .map(|entry| entry.unwrap().file_name().into_string().unwrap())
            .collect();
        names.sort();
        names
    };
    let dir = bench.mnt().join("d");
    fs::create_dir(&dir).unwrap();
    for name in ["a", "b"] {
        fs::write(dir.join(name), name).unwrap();
    }
    for _ in 0..2 {
        assert_eq!(names(&dir), ["a", "b"]);
    }
    let listed = served(&bench, "readdir");
    assert_eq!(names(&dir), ["a", "b"]);
    assert_eq!(
        served(&bench, "readdir"),
        listed,
        "the listing was asked for again"
    );

    fs::write(dir.join("c"), "c").unwrap();
    assert_eq!(names(&dir), ["a", "b", "c"]);
    fs::rename(dir.join("a"), dir.join("z")).unwrap();
    assert_eq!(names(&dir), ["b", "c", "z"]);
    fs::remove_file(dir.join("b")).unwrap();
    assert_eq!(names(&dir), ["c", "z"]);
    fs::create_dir(dir.join("sub")).unwrap();
    fs::rename(dir.join("z"), dir.join("sub/z")).unwrap();
    assert_eq!(names(&dir), ["c", "sub"]);
    assert_eq!(names(&dir.join("sub")), ["z"]);

    bench.seal(1);
    for _ in 0..2 {
        assert_eq!(names(&bench.top()), ["0", "1"]);
    }
    let (one, two) = (bench.fork(1), bench.fork(1));
    let in_fork = |vol: u64| bench.vol(vol).join("d");
    assert_eq!(names(&in_fork(one)), ["c", "sub"]);
    assert_eq!(names(&in_fork(two)), ["c", "sub"]);
    fs::write(in_fork(one).join("mine"), "1").unwrap();
    fs::remove_file(in_fork(two).join("c")).unwrap();
    assert_eq!(names(&in_fork(one)), ["c", "mine", "sub"]);
    assert_eq!(names(&in_fork(two)), ["sub"]);
    assert_eq!(names(&dir), ["c", "sub"]);
    assert_eq!(names(&bench.top()), ["0", "1", "2", "3"]);
    bench.control("drop", two).unwrap();
    assert_eq!(names(&bench.top()), ["0", "1", "2"]);
    assert!(
        !bench.vol(two).exists(),
        "a dropped volume's name still leads somewhere"
    );
    // kernel may still cache what was under the name
    let reused = Command::new(env!("CARGO_BIN_EXE_firnfs"))
        .args(["fork", bench.top().to_str().unwrap(), "1", &two.to_string()])
        .output()
        .unwrap();
    assert!(
        !reused.status.success(),
        "a dropped volume's number came back"
    );
    assert!(served(&bench, "opendir") <= 1, "listings were opened");
}

/// a walk that looks at every entry asks per listing, not per entry
#[test]
fn a_cold_walk_does_not_look_up_each_name() {
    let Some(mut bench) = Bench::new("walk") else {
        return;
    };
    bench.mount();
    let dir = bench.mnt().join("d");
    fs::create_dir(&dir).unwrap();
    for n in 0..500 {
        fs::write(dir.join(format!("f{n}")), "x").unwrap();
    }
    fs::hard_link(dir.join("f0"), dir.join("again")).unwrap();
    bench.unmount();
    bench.mount();
    let before = served(&bench, "lookup");
    let sizes: u64 = (fs::read_dir(&dir).unwrap())
        .map(|entry| entry.unwrap().metadata().unwrap().len())
        .sum();
    assert_eq!(sizes, 501);
    assert!(
        served(&bench, "lookup") - before < 20,
        "names were looked up one by one"
    );
    // what the listing handed out is held and let go like a lookup's
    for n in 0..500 {
        fs::remove_file(dir.join(format!("f{n}"))).unwrap();
    }
    assert_eq!(fs::read(dir.join("again")).unwrap(), b"x");
    assert_eq!(fs::read_dir(&dir).unwrap().count(), 1);
}

/// kernel drops a link from the inode it saw unlinked: forks share that inode
#[test]
fn a_forks_unlink_leaves_other_link_counts() {
    let Some(mut bench) = Bench::new("counts") else {
        return;
    };
    bench.mount();
    fs::write(bench.mnt().join("f"), "x").unwrap();
    fs::hard_link(bench.mnt().join("f"), bench.mnt().join("g")).unwrap();
    bench.seal(1);
    let (one, two) = (bench.fork(1), bench.fork(1));
    let links = |vol: u64| fs::metadata(bench.vol(vol).join("f")).unwrap().nlink();
    // kernel is told a moment after the call returns
    let settles = |counts: [u64; 3]| {
        let deadline = Instant::now() + Duration::from_secs(5);
        while [links(1), links(one), links(two)] != counts {
            assert!(
                Instant::now() < deadline,
                "link counts did not settle at {counts:?}"
            );
            std::thread::sleep(Duration::from_millis(1));
        }
    };
    settles([2, 2, 2]);
    fs::remove_file(bench.vol(one).join("g")).unwrap();
    settles([2, 1, 2]);
    fs::write(bench.vol(two).join("h"), "y").unwrap();
    fs::rename(bench.vol(two).join("h"), bench.vol(two).join("g")).unwrap();
    settles([2, 1, 1]);
    let file = File::open(bench.vol(1).join("f")).unwrap();
    file.sync_all().expect("the kernel's stamp was refused");
}

/// a listing in many replies, with the directory changing between them:
/// what stays is listed once, and removing while listing empties it
#[test]
fn a_long_listing_survives_changes() {
    let Some(mut bench) = Bench::new("paging") else {
        return;
    };
    bench.mount();
    let dir = bench.mnt().join("d");
    fs::create_dir(&dir).unwrap();
    let name = |n: usize| format!("file-with-a-longer-name-{n:05}");
    for n in 0..3000 {
        fs::write(dir.join(name(n)), "").unwrap();
    }
    let mut seen = Vec::new();
    for (step, entry) in fs::read_dir(&dir).unwrap().enumerate() {
        let entry = entry.unwrap().file_name().into_string().unwrap();
        if entry.starts_with("file") {
            seen.push(entry);
        }
        // every third step a name comes, and one of the first hundred goes
        if step % 3 == 0 {
            fs::write(dir.join(format!("new-{step}")), "").unwrap();
            let _ = fs::remove_file(dir.join(name(step % 100)));
        }
    }
    seen.sort();
    seen.dedup_by(|a, b| a == b);
    let stayed: Vec<String> = (100..3000).map(name).collect();
    let kept: Vec<String> = (seen.iter().filter(|name| stayed.contains(name)).cloned()).collect();
    assert_eq!(kept, stayed);
    assert_eq!(
        seen.len(),
        seen.iter().collect::<std::collections::HashSet<_>>().len()
    );

    for entry in fs::read_dir(&dir).unwrap() {
        fs::remove_file(entry.unwrap().path()).unwrap();
    }
    assert_eq!(fs::read_dir(&dir).unwrap().count(), 0);
    fs::remove_dir(&dir).unwrap();
}

#[test]
fn usage_is_what_a_volume_changed() {
    let Some(mut bench) = Bench::new("usage") else {
        return;
    };
    bench.mount();
    let usage = |vol: u64| bench.control("usage", vol).unwrap();
    fs::create_dir(bench.mnt().join("d")).unwrap();
    fs::write(bench.mnt().join("d/big"), vec![1u8; 1 << 20]).unwrap();
    fs::write(bench.mnt().join("small"), "x").unwrap();
    // root, dir, two files: 256 blocks and one
    assert_eq!(usage(1), format!("4 {}", 257 * 4096));
    bench.seal(1);
    let fork = bench.fork(1);
    assert_eq!(usage(fork), "0 0");

    let big = OpenOptions::new()
        .write(true)
        .open(bench.vol(fork).join("d/big"))
        .unwrap();
    for block in [0, 7, 200] {
        big.write_all_at(&[2u8; 4096], block * 4096).unwrap();
    }
    assert_eq!(usage(fork), format!("1 {}", 3 * 4096));
    // new file, and its directory
    fs::write(bench.vol(fork).join("d/new"), vec![3u8; 5000]).unwrap();
    assert_eq!(usage(fork), format!("3 {}", 5 * 4096));
    // removed file: no bytes, directory changed
    fs::remove_file(bench.vol(fork).join("small")).unwrap();
    assert_eq!(usage(fork), format!("4 {}", 5 * 4096));
    assert_eq!(usage(1), format!("4 {}", 257 * 4096));
    assert!(bench.control("usage", 9).is_err());
}

/// ustar record: owner 5:6, mtime 1000, device 1,3. `data` padded
fn tar_entry(path: &str, flag: u8, mode: u32, link: &str, data: &[u8]) -> Vec<u8> {
    let mut block = vec![0u8; 512];
    block[..path.len()].copy_from_slice(path.as_bytes());
    block[100..108].copy_from_slice(format!("{mode:07o}\0").as_bytes());
    block[108..116].copy_from_slice(b"0000005\0");
    block[116..124].copy_from_slice(b"0000006\0");
    block[124..136].copy_from_slice(format!("{:011o}\0", data.len()).as_bytes());
    block[136..148].copy_from_slice(format!("{:011o}\0", 1000).as_bytes());
    block[148..156].copy_from_slice(b"        ");
    block[156] = flag;
    block[157..157 + link.len()].copy_from_slice(link.as_bytes());
    block[257..263].copy_from_slice(b"ustar\0");
    block[329..337].copy_from_slice(b"0000001\0");
    block[337..345].copy_from_slice(b"0000003\0");
    let sum: u32 = block.iter().map(|b| *b as u32).sum();
    block[148..156].copy_from_slice(format!("{sum:06o}\0 ").as_bytes());
    block.extend_from_slice(data);
    block.resize(block.len().next_multiple_of(512), 0);
    block
}

fn apply(bench: &Bench, vol: u64, tar: &[u8]) -> bool {
    let mut child = Command::new(env!("CARGO_BIN_EXE_firnfs"))
        .arg("apply")
        .arg(bench.top())
        .arg(vol.to_string())
        .stdin(Stdio::piped())
        .spawn()
        .unwrap();
    // a refused stream closes the pipe early
    let _ = child.stdin.take().unwrap().write_all(tar);
    child.wait().unwrap().success()
}

/// a layer over a sealed parent, as an image unpack sends it
#[test]
fn a_tar_stream_becomes_a_layer() {
    let Some(mut bench) = Bench::new("apply") else {
        return;
    };
    bench.mount();
    let lower = bench.mnt();
    for dir in ["keep", "gone", "opaque/below", "swap/inner"] {
        fs::create_dir_all(lower.join(dir)).unwrap();
    }
    for file in ["gone/x", "opaque/old", "opaque/below/old", "swap/inner/x"] {
        fs::write(lower.join(file), b"lower").unwrap();
    }
    symlink("keep", lower.join("lnk")).unwrap();
    bench.seal(1);

    let pax = b"25 SCHILY.xattr.user.k=v\n";
    let layer = [
        tar_entry("new/", b'5', 0o755, "", b""),
        tar_entry("new/file", b'0', 0o644, "", b"hello"),
        tar_entry("new/suid", b'0', 0o4755, "", &[7; 5000]),
        tar_entry("./new/hard", b'1', 0o644, "new/file", b""),
        tar_entry("new/sym", b'2', 0o777, "file", b""),
        tar_entry("new/sym2", b'1', 0o777, "new/sym", b""),
        tar_entry("new/dev", b'3', 0o600, "", b""),
        tar_entry("pax", b'x', 0o644, "", pax),
        tar_entry("new/tagged", b'0', 0o644, "", b""),
        tar_entry("lnk/through", b'0', 0o644, "", b"via symlink"),
        tar_entry(".wh.gone", b'0', 0o644, "", b""),
        tar_entry("opaque/early", b'0', 0o644, "", b""),
        tar_entry("opaque/.wh..wh..opq", b'0', 0o644, "", b""),
        tar_entry("opaque/fresh", b'0', 0o644, "", b""),
        tar_entry("swap", b'0', 0o644, "", b"now a file"),
        tar_entry("deep/made/by/../f", b'0', 0o644, "", b""),
        // neither a path nor a symlink leads out of the volume
        tar_entry("../../outside", b'0', 0o644, "", b"in"),
        tar_entry("up", b'2', 0o777, "../../..", b""),
        tar_entry("up/over", b'0', 0o644, "", b"in"),
        tar_entry("abs", b'2', 0o777, "/keep", b""),
        tar_entry("abs/rooted", b'0', 0o644, "", b"in"),
        vec![0; 1024],
    ]
    .concat();

    let upper = bench.fork(1);
    let at = bench.vol(upper);
    // kernel caches the miss: the stream has to undo it
    assert!(!at.join("new").exists());
    assert!(apply(&bench, upper, &layer));
    let deadline = Instant::now() + Duration::from_secs(5);
    while !at.join("new").exists() {
        assert!(Instant::now() < deadline, "kernel kept a stale miss");
        std::thread::sleep(Duration::from_millis(10));
    }

    let meta = |path: &str| fs::symlink_metadata(at.join(path)).unwrap();
    let new = meta("new");
    assert_eq!((new.uid(), new.gid(), new.mtime()), (5, 6, 1000));
    assert_eq!(new.mode() & 0o7777, 0o755);
    assert_eq!(fs::read(at.join("new/file")).unwrap(), b"hello");
    assert_eq!(
        (meta("new/file").nlink(), meta("new/file").mtime()),
        (2, 1000)
    );
    assert_eq!(meta("new/file").ino(), meta("new/hard").ino());
    assert_eq!(meta("new/suid").mode() & 0o7777, 0o4755);
    assert_eq!(fs::read(at.join("new/suid")).unwrap(), [7; 5000]);
    assert_eq!(
        fs::read_link(at.join("new/sym")).unwrap(),
        Path::new("file")
    );
    assert_eq!(meta("new/sym").mtime(), 1000);
    // a second name for the symlink, not for what it points at
    assert!(meta("new/sym2").is_symlink() && meta("new/sym").nlink() == 2);
    assert_eq!(meta("new/file").nlink(), 2);
    assert_eq!(meta("new/dev").rdev(), libc::makedev(1, 3));
    assert_eq!(meta("new/dev").mode() & libc::S_IFMT, libc::S_IFCHR);
    assert_eq!(xattr(&at.join("new/tagged"), "user.k").unwrap(), b"v");
    assert_eq!(fs::read(at.join("keep/through")).unwrap(), b"via symlink");
    assert!(!at.join("gone").exists() && lower.join("gone/x").exists());
    let left: Vec<_> = snapshot(&at.join("opaque"))
        .into_iter()
        .map(|e| e.0)
        .collect();
    assert_eq!(left, [Path::new("early"), Path::new("fresh")]);
    assert_eq!(fs::read(at.join("swap")).unwrap(), b"now a file");
    assert!(lower.join("swap/inner/x").exists());
    assert!(meta("deep/made/f").is_file() && meta("deep").uid() == 0);
    for inside in ["outside", "over", "keep/rooted"] {
        assert_eq!(fs::read(at.join(inside)).unwrap(), b"in", "{inside}");
    }
    assert!(!bench.top().join("outside").exists() && !bench.root.join("outside").exists());

    // survives a remount as any other change
    bench.unmount();
    bench.mount();
    assert_eq!(fs::read(at.join("new/suid")).unwrap(), [7; 5000]);
    assert_eq!(meta("new").mtime(), 1000);
}

#[test]
fn a_volume_taking_a_stream_answers_nothing_else() {
    let Some(mut bench) = Bench::new("intake") else {
        return;
    };
    bench.mount();
    fs::create_dir(bench.mnt().join("dir")).unwrap();
    bench.seal(1);
    let layer = [
        tar_entry("a", b'0', 0o644, "", &[1; 3000]),
        tar_entry("b", b'0', 0o644, "", b"b"),
        vec![0; 1024],
    ]
    .concat();
    let busy = |done: io::Result<fs::Metadata>| done.err().and_then(|e| e.raw_os_error());

    let vol = bench.fork(1);
    let direct = || {
        (OpenOptions::new().write(true))
            .custom_flags(libc::O_DIRECT)
            .open(bench.top().join(format!("{vol}.tar")))
            .unwrap()
    };
    let intake = direct();
    intake.write_all_at(&layer[..1000], 0).unwrap();
    assert_eq!(
        busy(fs::metadata(bench.vol(vol).join("dir"))),
        Some(libc::EBUSY)
    );
    assert!(bench.control("seal", vol).is_err(), "sealed half a layer");
    // out of order, then cut short
    assert!(intake.write_all_at(&layer[2000..], 2000).is_err());
    assert!(intake.sync_all().is_err(), "half a layer passed for whole");

    // offset 0 starts over
    let intake = direct();
    intake.write_all_at(&layer[..1000], 0).unwrap();
    intake.write_all_at(&layer[1000..], 1000).unwrap();
    intake.sync_all().unwrap();
    assert_eq!(fs::read(bench.vol(vol).join("a")).unwrap(), [1; 3000]);
    assert_eq!(fs::read(bench.vol(vol).join("b")).unwrap(), b"b");
    assert!(bench.vol(vol).join("dir").is_dir());

    // kernel holds a directory of it: what it cached there could go stale
    assert!(!apply(&bench, vol, &layer));
    bench.seal(vol);
    assert!(!apply(&bench, vol, &layer), "a sealed volume took a layer");
    assert!(!bench.top().join("99.tar").exists());
    let listed = fs::read_dir(bench.top()).unwrap().count();
    assert_eq!(listed, 3, "an intake showed in the listing");
}

/// GNU tar writes the stream, so reader and tar writer are checked against each other.
/// seeds 11, 12 and 17 found hard links to symlinks linking the target
#[test]
fn a_tar_of_a_random_tree_applies_as_the_tree() {
    let Some(mut bench) = Bench::new("tarred") else {
        return;
    };
    bench.mount();
    for seed in [7, 11, 12, 17, 23] {
        let tree = bench.reference().join(seed.to_string());
        fs::create_dir(&tree).unwrap();
        let mut rng = Rng(seed);
        for _ in 0..2000 {
            step(&mut rng, &tree);
        }
        let packed = Command::new("tar")
            .args([
                "--format=pax",
                "--xattrs",
                "--xattrs-include=user.*",
                "-cf",
                "-",
                "-C",
            ])
            .arg(&tree)
            .arg(".")
            .output();
        let Some(packed) = (packed.ok().map(|tar| tar.stdout)).filter(|tar| !tar.is_empty()) else {
            eprintln!("skipped: no tar");
            return;
        };
        let vol = bench.fork(0);
        assert!(apply(&bench, vol, &packed), "seed {seed}");
        let expected = snapshot(&tree);
        assert!(
            expected.len() > 20,
            "seed {seed}: the tree is too small to say much"
        );
        assert_eq!(snapshot(&bench.vol(vol)), expected, "seed {seed}");
    }
}
