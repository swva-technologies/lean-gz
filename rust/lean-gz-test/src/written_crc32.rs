// SPDX-License-Identifier: MIT
//! The same CRC-32 written directly in safe Rust, with the same algorithm, for comparing instruction
//! counts. Nothing else may use it.

/// Eight steps of CRC-32, one for each bit.
#[inline(always)]
fn byte_step(mut x: u64) -> u64 {
    for _ in 0..8 {
        x = (x >> 1) ^ (0xedb8_8320 & (x & 1).wrapping_neg());
    }
    x
}

/// Takes a word away, and adds it at the four places that it moves to.
#[inline(always)]
fn fold([a, b, d, e, f]: [u64; 5], word: &[u8; 8]) -> [u64; 5] {
    let v = a ^ u64::from_le_bytes(*word);
    [
        b,
        d ^ (v << 17) ^ (v << 55),
        e ^ (v >> 47) ^ (v >> 9) ^ (v << 19),
        f ^ (v >> 45) ^ (v << 44),
        v >> 20,
    ]
}

/// Goes on from the CRC-32 of some bytes to that of those and `more` after them.
#[inline(never)]
pub(crate) fn update(crc: u32, more: &[u8]) -> u32 {
    let mut state = [u64::from(!crc), 0, 0, 0, 0];
    // Five words more must be left after those that move.
    let moved = more.len().saturating_sub(40) & !31;
    let (front, rest) = more.split_at_checked(moved).unwrap_or((&[], more));
    for round in front.as_chunks::<32>().0 {
        let ([w0, w1, w2, w3], []) = round.as_chunks::<8>() else {
            return 0;
        };
        state = fold(fold(fold(fold(state, w0), w1), w2), w3);
    }
    let (words, bytes) = rest.as_chunks::<8>();
    for word in words {
        let [mut x, b, d, e, f] = state;
        x ^= u64::from_le_bytes(*word);
        for _ in 0..8 {
            x = byte_step(x);
        }
        state = [b ^ x, d, e, f, 0];
    }
    let [mut last, ..] = state;
    for byte in bytes {
        last = byte_step(last ^ u64::from(*byte));
    }
    let [a, b, c, d, ..] = last.to_le_bytes();
    !u32::from_le_bytes([a, b, c, d])
}
