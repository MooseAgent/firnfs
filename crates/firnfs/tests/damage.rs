//! the image changes under the filesystem, as a failing device does it

mod bench;

use bench::Bench;
use std::fs::{self, File, OpenOptions};
use std::io;
use std::os::unix::fs::FileExt;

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
    // part of it would need the rest. all of it does not
    let part: io::Result<()> = file.write_all_at(b"x", 5000).and_then(|()| file.sync_all());
    assert!(part.is_err());
    file.write_all_at(&block, 4096).unwrap();
    file.sync_all().unwrap();
    drop(file);
    bench.unmount();
    bench.mount();
    assert_eq!(fs::read(&hurt).unwrap(), whole);
}
