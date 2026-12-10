//! Measures what the tunable options depend on, on the device that holds
//! an image, and prints values for them.

use firn_core::hash::Hasher;
use firn_core::store::HASH_BUDGET;
use std::alloc::{alloc_zeroed, dealloc, Layout};
use std::fs::{File, OpenOptions};
use std::io;
use std::os::unix::fs::{FileExt, OpenOptionsExt};
use std::path::{Path, PathBuf};
use std::time::{Duration, Instant};

const BLOCK: usize = 4096;
const SPAN: u64 = 4 << 20;
const ROUNDS: usize = 400;

/// A scratch file next to the image, removed when dropped.
struct Scratch {
    path: PathBuf,
    file: File,
}

impl Scratch {
    fn beside(image: &Path) -> io::Result<Scratch> {
        let mut name = image.as_os_str().to_owned();
        name.push(".probe");
        let path = PathBuf::from(name);
        let file = OpenOptions::new()
            .read(true)
            .write(true)
            .create_new(true)
            .custom_flags(libc::O_DIRECT)
            .open(&path)?;
        Ok(Scratch { path, file })
    }
}

impl Drop for Scratch {
    fn drop(&mut self) {
        let _ = std::fs::remove_file(&self.path);
    }
}

/// One block of memory aligned for direct I/O.
struct Aligned(*mut u8);

impl Aligned {
    const LAYOUT: Layout = match Layout::from_size_align(BLOCK, BLOCK) {
        Ok(layout) => layout,
        Err(_) => panic!("a block is a valid layout"),
    };

    fn new() -> Aligned {
        // SAFETY: the layout has a nonzero size.
        let at = unsafe { alloc_zeroed(Self::LAYOUT) };
        assert!(!at.is_null(), "out of memory");
        Aligned(at)
    }

    fn bytes(&self) -> &[u8] {
        // SAFETY: `self.0` is a live allocation of `BLOCK` zeroed bytes.
        unsafe { std::slice::from_raw_parts(self.0, BLOCK) }
    }
}

impl Drop for Aligned {
    fn drop(&mut self) {
        // SAFETY: allocated in `new` with the same layout.
        unsafe { dealloc(self.0, Self::LAYOUT) }
    }
}

fn median(mut times: Vec<Duration>) -> Duration {
    times.sort();
    times[times.len() / 2]
}

/// Bytes one core hashes per second, on inputs the size a batch hashes.
fn hash_rate() -> f64 {
    let input = vec![0x5au8; 64 << 10];
    let rounds = 2000;
    let start = Instant::now();
    for _ in 0..rounds {
        let mut hasher = Hasher::new();
        hasher.feed(&input);
        std::hint::black_box(hasher.digest());
    }
    (input.len() * rounds) as f64 / start.elapsed().as_secs_f64()
}

pub fn run(image: &Path) -> io::Result<()> {
    let scratch = Scratch::beside(image)?;
    let block = Aligned::new();
    for at in (0..SPAN).step_by(BLOCK) {
        scratch.file.write_all_at(block.bytes(), at)?;
    }
    scratch.file.sync_all()?;
    let (mut writes, mut flushes) = (Vec::new(), Vec::new());
    for round in 0..ROUNDS {
        // A fixed stride that visits the blocks out of order.
        let at = (round as u64 * 7919 * BLOCK as u64) % SPAN;
        let start = Instant::now();
        scratch.file.write_all_at(block.bytes(), at)?;
        let written = Instant::now();
        scratch.file.sync_data()?;
        writes.push(written - start);
        flushes.push(written.elapsed());
    }
    let (write, flush) = (median(writes), median(flushes));
    let rate = hash_rate();
    // Hashing a batch's data saves one more wave of writes and its flush.
    let wave = (write + flush).as_secs_f64();
    let budget = ((rate * wave) as u64 / BLOCK as u64 * BLOCK as u64).min(64 << 20);
    println!(
        "write, one 4 KiB block   {:>8.0} us",
        write.as_secs_f64() * 1e6
    );
    println!(
        "flush after it           {:>8.0} us",
        flush.as_secs_f64() * 1e6
    );
    println!(
        "hashing, one core        {:>8.1} GiB/s",
        rate / (1u64 << 30) as f64
    );
    println!();
    println!("suggested: --hash-budget {}K", budget >> 10);
    println!("(default:  --hash-budget {}K)", HASH_BUDGET >> 10);
    Ok(())
}
