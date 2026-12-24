//! keyed hash of names. trusted: deterministic within one process

use std::hash::{BuildHasher, RandomState};
use std::sync::OnceLock;
use vstd::prelude::*;

/// one per mount: names cannot aim at one bucket. listings go on by
/// hash, so a server that follows another keeps its key
static KEY: OnceLock<[u64; 2]> = OnceLock::new();

pub fn key() -> [u64; 2] {
    *KEY.get_or_init(|| [0u64, 1].map(|n| RandomState::new().hash_one(n)))
}

/// before the first name is hashed
pub fn set_key(key: [u64; 2]) {
    let kept = *KEY.get_or_init(|| key);
    assert!(kept == key, "names were hashed with another key");
}

/// SipHash-1-3, which std has without a way to choose the key
fn sip(key: [u64; 2], bytes: &[u8]) -> u64 {
    let mut v = [
        key[0] ^ 0x736f_6d65_7073_6575,
        key[1] ^ 0x646f_7261_6e64_6f6d,
        key[0] ^ 0x6c79_6765_6e65_7261,
        key[1] ^ 0x7465_6462_7974_6573,
    ];
    let round = |v: &mut [u64; 4]| {
        v[0] = v[0].wrapping_add(v[1]);
        v[2] = v[2].wrapping_add(v[3]);
        v[1] = v[1].rotate_left(13) ^ v[0];
        v[3] = v[3].rotate_left(16) ^ v[2];
        v[0] = v[0].rotate_left(32);
        v[2] = v[2].wrapping_add(v[1]);
        v[0] = v[0].wrapping_add(v[3]);
        v[1] = v[1].rotate_left(17) ^ v[2];
        v[3] = v[3].rotate_left(21) ^ v[0];
        v[2] = v[2].rotate_left(32);
    };
    let (words, rest) = bytes.as_chunks::<8>();
    let mut last = [0; 8];
    last[..rest.len()].copy_from_slice(rest);
    last[7] = bytes.len() as u8;
    for word in words.iter().chain([&last]) {
        let word = u64::from_le_bytes(*word);
        v[3] ^= word;
        round(&mut v);
        v[0] ^= word;
    }
    v[2] ^= 0xff;
    (0..3).for_each(|_| round(&mut v));
    v[0] ^ v[1] ^ v[2] ^ v[3]
}

verus! {

pub uninterp spec fn digest(bytes: Seq<u8>) -> u64;

#[verifier::external_body]
pub fn hash(bytes: &[u8]) -> (h: u64)
    ensures
        h == digest(bytes@),
{
    // top bit clear: `h + 3` is a readdir offset
    sip(key(), bytes) >> 1
}

} // verus!

#[cfg(test)]
mod tests {
    use super::*;
    use std::hash::{DefaultHasher, Hasher};

    #[test]
    fn it_is_the_hash_std_has() {
        let bytes: Vec<u8> = (0..100).collect();
        for len in 0..bytes.len() {
            let mut std = DefaultHasher::new();
            std.write(&bytes[..len]);
            assert_eq!(sip([0, 0], &bytes[..len]), std.finish());
        }
    }
}
