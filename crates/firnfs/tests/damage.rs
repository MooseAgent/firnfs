//! the image changes under the filesystem, as a failing device does it

mod bench;

use bench::Bench;
use std::fs::{self, File, OpenOptions};
use std::io;
use std::os::unix::fs::FileExt;
use std::process::Command;

/// where in the image `pattern` is
fn places(image: &File, pattern: &[u8]) -> Vec<u64> {
    let mut bytes = vec![0; image.metadata().unwrap().len() as usize];
    image.read_exact_at(&mut bytes, 0).unwrap();
    (bytes.chunks(pattern.len()).enumerate())
        .filter(|(_, block)| *block == pattern)
        .map(|(k, _)| (k * pattern.len()) as u64)
        .collect()
}

#[test]
fn a_damaged_block_fails_its_reads_and_nothing_else() {
    let Some(mut bench) = Bench::new("damage") else {
        return;
    };
    let block: Vec<u8> = (0..4096u32).map(|i| (i * i % 251) as u8).collect();
    bench.mount();
    let (hurt, fine) = (bench.mnt().join("hurt"), bench.mnt().join("fine"));
    let whole = [&[1; 4096][..], &block, &[2; 4096]].concat();
    fs::write(&hurt, &whole).unwrap();
    fs::write(&fine, "fine").unwrap();
    bench.unmount();

    let image = (OpenOptions::new().read(true).write(true))
        .open(bench.root.join("img"))
        .unwrap();
    let at = places(&image, &block);
    assert_eq!(at.len(), 1);
    image.write_all_at(&[!block[77]], at[0] + 77).unwrap();

    bench.mount();
    let file = (OpenOptions::new().read(true).write(true))
        .open(&hurt)
        .unwrap();
    let mut read = [0; 4096];
    let refused = file.read_exact_at(&mut read, 4096).unwrap_err();
    assert_eq!(refused.raw_os_error(), Some(libc::EIO));
    for (k, byte) in [(0, 1), (2, 2)] {
        file.read_exact_at(&mut read, k * 4096).unwrap();
        assert_eq!(read, [byte; 4096]);
    }
    assert_eq!(fs::read_to_string(&fine).unwrap(), "fine");
    // named, with its place, whichever way it is asked
    let check = |at: &std::path::Path| {
        let done = Command::new(env!("CARGO_BIN_EXE_firnfs"))
            .arg("check")
            .arg(at)
            .output()
            .unwrap();
        let said = String::from_utf8(done.stdout).unwrap();
        (done.status.success(), said)
    };
    let (sound, said) = check(&bench.top());
    assert!(!sound);
    let named = format!(
        "volume 1, hurt: bytes from 4096, at byte {} of the image, do not match",
        at[0]
    );
    assert!(said.starts_with(&named), "{said}");
    assert!(
        said.ends_with("4 blocks of 4096 bytes read, 1 damaged\n"),
        "{said}"
    );
    // part of it would need the rest. all of it does not
    let part: io::Result<()> = file.write_all_at(b"x", 5000).and_then(|()| file.sync_all());
    assert!(part.is_err());
    file.write_all_at(&block, 4096).unwrap();
    file.sync_all().unwrap();
    drop(file);
    bench.unmount();
    let healed = (true, "4 blocks of 4096 bytes read, 0 damaged\n".to_string());
    assert_eq!(check(&bench.root.join("img")), healed);
    bench.mount();
    assert_eq!(check(&bench.top()), healed);
    assert_eq!(fs::read(&hurt).unwrap(), whole);
}

/// what a server said is kept beside the image
fn said(bench: &Bench) -> String {
    fs::read_to_string(bench.root.join("said")).unwrap()
}

fn image(bench: &Bench) -> File {
    (OpenOptions::new().read(true).write(true))
        .open(bench.root.join("img"))
        .unwrap()
}

/// log halves start after the two head blocks. 1 MiB each on a small image
const HALVES: [u64; 2] = [8192, 8192 + (1 << 20)];

#[test]
fn a_damaged_metadata_log_is_put_back_at_mount() {
    let Some(mut bench) = Bench::new("log") else {
        return;
    };
    bench.mount();
    for i in 0..500 {
        fs::write(bench.mnt().join(format!("f{i}")), i.to_string()).unwrap();
    }
    bench.unmount();
    let zeros = [0; 16384];
    for half in HALVES {
        // sixteen kilobytes gone, where there is log
        let mut was = [0; 16384];
        image(&bench).read_exact_at(&mut was, half + 8192).unwrap();
        assert!(was.iter().any(|byte| *byte != 0));
        image(&bench).write_all_at(&zeros, half + 8192).unwrap();
        bench.mount();
        for i in 0..500 {
            let kept = fs::read_to_string(bench.mnt().join(format!("f{i}"))).unwrap();
            assert_eq!(kept, i.to_string());
        }
        bench.unmount();
        let mut now = [0; 16384];
        image(&bench).read_exact_at(&mut now, half + 8192).unwrap();
        assert!(now == was, "both copies are whole after an unmount");
    }
    assert!(said(&bench).contains("16384 bytes of the metadata log were damaged"));
}

/// a sealed head of an older commit is there: the newest still counts
#[test]
fn a_damaged_head_block_loses_nothing_after_an_unmount() {
    let Some(mut bench) = Bench::new("head") else {
        return;
    };
    for slot in 0..2 {
        bench.mount();
        fs::write(bench.mnt().join(format!("f{slot}")), "kept").unwrap();
        bench.unmount();
        image(&bench).write_all_at(&[7; 4096], slot * 4096).unwrap();
        bench.mount();
        for slot in 0..=slot {
            let kept = fs::read_to_string(bench.mnt().join(format!("f{slot}")));
            assert_eq!(kept.unwrap(), "kept");
        }
        bench.unmount();
    }
}

#[test]
fn a_metadata_log_damaged_under_a_mount_is_written_anew() {
    let Some(mut bench) = Bench::new("live") else {
        return;
    };
    bench.mount();
    for i in 0..500 {
        fs::write(bench.mnt().join(format!("f{i}")), "kept").unwrap();
    }
    File::open(bench.mnt()).unwrap().sync_all().unwrap();
    for half in HALVES {
        image(&bench).write_all_at(&[0; 4096], half + 4096).unwrap();
    }
    bench.unmount();
    bench.mount();
    for i in 0..500 {
        let kept = fs::read_to_string(bench.mnt().join(format!("f{i}")));
        assert_eq!(kept.unwrap(), "kept");
    }
    assert!(said(&bench).contains("writing it anew from memory"));
}
