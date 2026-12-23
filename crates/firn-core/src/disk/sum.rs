//! CRC-32C of what was written to a block, to tell damage from data. it catches any change
//! of up to three bits, any burst of up to 32, and misses one in four
//! billion of the rest. nothing proved rests on it: a wrong sum fails a
//! read, it never changes one

use crate::model::BLOCK;
use vstd::prelude::*;

const SIZE: usize = BLOCK as usize;

/// reflected Castagnoli
const POLYNOMIAL: u32 = 0x82f6_3b78;

/// three streams of this many bytes run side by side in a block
const LANE: usize = 1360;

const fn table() -> [[u32; 256]; 8] {
    let mut tables = [[0u32; 256]; 8];
    let mut n = 0;
    while n < 256 {
        let mut crc = n as u32;
        let mut bit = 0;
        while bit < 8 {
            crc = (crc >> 1) ^ (POLYNOMIAL & (crc & 1).wrapping_neg());
            bit += 1;
        }
        tables[0][n] = crc;
        n += 1;
    }
    let mut k = 1;
    while k < 8 {
        let mut n = 0;
        while n < 256 {
            let below = tables[k - 1][n];
            tables[k][n] = tables[0][(below & 0xff) as usize] ^ (below >> 8);
            n += 1;
        }
        k += 1;
    }
    tables
}

static TABLE: [[u32; 256]; 8] = table();

/// `crc` after `LANE` zero bytes, a byte of it at a time
const fn skip() -> [[u32; 256]; 4] {
    // what each bit of `crc` becomes
    let mut bits = [0u32; 32];
    let mut bit = 0;
    while bit < 32 {
        let mut crc = 1u32 << bit;
        let mut n = 0;
        while n < LANE {
            let mut step = 0;
            while step < 8 {
                crc = (crc >> 1) ^ (POLYNOMIAL & (crc & 1).wrapping_neg());
                step += 1;
            }
            n += 1;
        }
        bits[bit] = crc;
        bit += 1;
    }
    let mut tables = [[0u32; 256]; 4];
    let mut k = 0;
    while k < 4 {
        let mut n = 0;
        while n < 256 {
            let mut bit = 0;
            while bit < 8 {
                if n & (1 << bit) != 0 {
                    tables[k][n] ^= bits[8 * k + bit];
                }
                bit += 1;
            }
            n += 1;
        }
        k += 1;
    }
    tables
}

static SKIP: [[u32; 256]; 4] = skip();

fn skipped(crc: u32) -> u32 {
    let b = crc.to_le_bytes();
    SKIP[0][b[0] as usize]
        ^ SKIP[1][b[1] as usize]
        ^ SKIP[2][b[2] as usize]
        ^ SKIP[3][b[3] as usize]
}

fn word(bytes: &[u8], at: usize) -> u64 {
    u64::from_le_bytes(bytes[at..at + 8].try_into().expect("eight bytes"))
}

/// one stream, any length
#[inline(always)]
fn in_order(bytes: &[u8], step: impl Fn(u32, u64) -> u32) -> u32 {
    let (words, rest) = bytes.split_at(bytes.len() & !7);
    let crc = (0..words.len())
        .step_by(8)
        .fold(!0, |crc, at| step(crc, word(words, at)));
    !rest.iter().fold(crc, |crc, byte| {
        TABLE[0][((crc ^ *byte as u32) & 0xff) as usize] ^ (crc >> 8)
    })
}

fn by_table(bytes: &[u8]) -> u32 {
    in_order(bytes, |crc, word| {
        let b = (word ^ crc as u64).to_le_bytes();
        (0..8).fold(0, |crc, k| crc ^ TABLE[7 - k][b[k] as usize])
    })
}

/// a whole block in three streams, less in one
#[inline(always)]
fn stepped(bytes: &[u8], step: impl Fn(u32, u64) -> u32) -> u32 {
    match bytes.try_into() {
        Ok(block) => in_lanes(block, step),
        Err(_) => in_order(bytes, step),
    }
}

/// `step`: the processor's own instruction, eight bytes. it starts one
/// each cycle and ends it three later: three streams keep it busy
#[inline(always)]
fn in_lanes(block: &[u8; SIZE], step: impl Fn(u32, u64) -> u32) -> u32 {
    let (mut a, mut b, mut c) = (!0u32, 0, 0);
    for at in (0..LANE).step_by(8) {
        a = step(a, word(block, at));
        b = step(b, word(block, LANE + at));
        c = step(c, word(block, 2 * LANE + at));
    }
    let crc = skipped(skipped(a) ^ b) ^ c;
    !((3 * LANE..SIZE).step_by(8)).fold(crc, |crc, at| step(crc, word(block, at)))
}

#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "sse4.2")]
fn by_processor(bytes: &[u8]) -> u32 {
    use std::arch::x86_64::_mm_crc32_u64;
    stepped(bytes, |crc, word| _mm_crc32_u64(crc as u64, word) as u32)
}

#[cfg(target_arch = "aarch64")]
#[target_feature(enable = "crc")]
fn by_processor(bytes: &[u8]) -> u32 {
    use std::arch::aarch64::__crc32cd;
    stepped(bytes, |crc, word| __crc32cd(crc, word))
}

fn sum(bytes: &[u8]) -> u32 {
    #[cfg(target_arch = "x86_64")]
    if std::arch::is_x86_feature_detected!("sse4.2") {
        // SAFETY: just asked
        return unsafe { by_processor(bytes) };
    }
    #[cfg(target_arch = "aarch64")]
    if std::arch::is_aarch64_feature_detected!("crc") {
        // SAFETY: just asked
        return unsafe { by_processor(bytes) };
    }
    by_table(bytes)
}

impl Sum {
    /// `block`: all of it, as read
    pub(super) fn fits(&self, block: &[u8]) -> bool {
        (block.get(..self.of as usize)).is_some_and(|written| sum(written) == self.crc)
    }
}

verus! {

/// `crc` of a block's first `of` bytes. the rest is padding, which a
/// power loss may leave as anything
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Sum {
    pub of: u16,
    pub crc: u32,
}

/// one for each block `data` begins
#[verifier::external_body]
pub fn sums_of(data: &[u8]) -> Vec<u32> {
    data.chunks(SIZE).map(sum).collect()
}

} // verus!
#[cfg(test)]
mod tests {
    use super::*;

    fn block(seed: u32) -> [u8; SIZE] {
        let mut x = seed;
        std::array::from_fn(|_| {
            x = x.wrapping_mul(1664525).wrapping_add(1013904223);
            (x >> 24) as u8
        })
    }

    #[test]
    fn every_way_to_compute_it_agrees() {
        // RFC 3720, B.4: 32 bytes of zeros, of ones, and counting up
        let plain = |bytes: &[u8]| {
            !bytes.iter().fold(!0u32, |crc, byte| {
                TABLE[0][((crc ^ *byte as u32) & 0xff) as usize] ^ (crc >> 8)
            })
        };
        assert_eq!(plain(&[0; 32]), 0x8a91_36aa);
        assert_eq!(plain(&[0xff; 32]), 0x62a8_ab43);
        assert_eq!(
            plain(&std::array::from_fn::<u8, 32, _>(|i| i as u8)),
            0x46dd_794e
        );
        for seed in 0..50 {
            let block = block(seed);
            let expected = plain(&block);
            assert_eq!(by_table(&block), expected);
            assert_eq!(sum(&block), expected);
            let in_software = in_lanes(&block, |crc, word| {
                word.to_le_bytes().iter().fold(crc, |crc, byte| {
                    TABLE[0][((crc ^ *byte as u32) & 0xff) as usize] ^ (crc >> 8)
                })
            });
            assert_eq!(in_software, expected);
        }
    }

    #[test]
    fn a_flipped_bit_changes_it() {
        let whole = block(7);
        let was = sum(&whole);
        for bit in 0..8 * SIZE {
            let mut hurt = whole;
            hurt[bit / 8] ^= 1 << (bit % 8);
            assert_ne!(sum(&hurt), was);
        }
    }

    #[test]
    fn a_short_block_is_summed_as_far_as_it_was_written() {
        let whole = block(3);
        for of in [1, 7, 8, 100, 4095, 4096] {
            let crc = sums_of(&whole[..of])[0];
            assert_eq!(crc, by_table(&whole[..of]));
            let sum = Sum { of: of as u16, crc };
            let mut found = whole;
            found[of..].fill(0xa5);
            assert!(sum.fits(&found));
            found[of - 1] ^= 1;
            assert!(!sum.fits(&found));
        }
        assert_eq!(sums_of(&[9; SIZE + 1]).len(), 2);
    }
}
