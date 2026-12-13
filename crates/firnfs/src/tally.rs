//! per-opcode count and handler time.
//! excludes kernel and transport time

use firn_fuse::abi::opcode_name;
use std::array;
use std::fmt::Write;
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::Duration;

/// higher opcodes share last slot
pub const OPCODES: usize = 64;

/// no request has opcode 0: the slot counts checkpoints
pub const CHECKPOINTS: usize = 0;

/// count, nanoseconds
pub type Counts = [[u64; 2]; OPCODES];

pub struct Tally([[AtomicU64; 2]; OPCODES]);

impl Default for Tally {
    fn default() -> Tally {
        Tally(array::from_fn(|_| array::from_fn(|_| AtomicU64::new(0))))
    }
}

impl Tally {
    pub fn add(&self, opcode: u32, took: Duration) {
        let [count, nanos] = &self.0[(opcode as usize).min(OPCODES - 1)];
        count.fetch_add(1, Ordering::Relaxed);
        nanos.fetch_add(took.as_nanos() as u64, Ordering::Relaxed);
    }

    pub fn counts(&self) -> Counts {
        array::from_fn(|opcode| {
            array::from_fn(|field| self.0[opcode][field].load(Ordering::Relaxed))
        })
    }
}

/// longest total first
pub fn table(counts: &Counts) -> String {
    let mut seen: Vec<(usize, [u64; 2])> = (counts.iter().copied().enumerate())
        .filter(|(_, [count, _])| *count > 0)
        .collect();
    seen.sort_by_key(|(_, [_, nanos])| std::cmp::Reverse(*nanos));
    let mut text = format!(
        "{:<16}{:>12}{:>12}{:>10}\n",
        "request", "count", "total ms", "mean us"
    );
    for (opcode, [count, nanos]) in seen {
        let name = match opcode_name(opcode as u32) {
            _ if opcode == CHECKPOINTS => "checkpoint".to_string(),
            Some(name) => name.to_string(),
            None => format!("opcode {opcode}"),
        };
        let (total, mean) = (nanos as f64 / 1e6, nanos as f64 / 1e3 / count as f64);
        let _ = writeln!(text, "{name:<16}{count:>12}{total:>12.1}{mean:>10.1}");
    }
    text
}
