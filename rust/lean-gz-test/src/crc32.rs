// SPDX-License-Identifier: MIT
//! CRC-32: replays the specification's answers, and counts instructions.

use core::fmt::Write;

use crate::replay::{BYTES, Failure, Words};
use crate::{LINKED, WRITTEN, written_crc32 as written};

/// The vectors, as words with white space between them.
const VECTORS: &str = include_str!(concat!(env!("OUT_DIR"), "/crc32.vectors"));
/// The fewest checksums that must be compared.
const FEWEST: usize = 4000;

/// A CRC-32 to test: it goes on from the checksum of some bytes to that of those and more after them.
type Update = fn(u32, &[u8]) -> u32;

/// Compares checksums with the specification's, each over bytes that come in pieces. Returns how
/// many agreed.
fn replay(update: Update, vectors: &str) -> Result<usize, Failure> {
    let mut vectors = Words::new(vectors);
    let mut agreed: usize = 0;
    let mut source = [0; BYTES];
    for case in 0..vectors.number::<usize>()? {
        // Every alignment of the input comes up.
        let mut left = vectors.bytes(source.get_mut(case % 8..).ok_or(Failure::Malformed)?)?;
        let mut crc = 0;
        for _ in 0..vectors.number::<usize>()? {
            let (piece, rest) = left
                .split_at_checked(vectors.number()?)
                .ok_or(Failure::Malformed)?;
            left = rest;
            crc = update(crc, piece);
            if crc != vectors.number::<u32>()? {
                return Err(Failure::Differs(agreed));
            }
            agreed = agreed.saturating_add(1);
        }
        if !left.is_empty() {
            return Err(Failure::Malformed);
        }
    }
    if agreed < FEWEST || !vectors.at_end() {
        return Err(Failure::Malformed);
    }
    Ok(agreed)
}

/// Replays with one CRC-32, and says how that went.
fn replayed(name: &str, update: Update, out: &mut impl Write) -> bool {
    match replay(update, VECTORS) {
        Ok(checksums) => writeln!(
            out,
            "CRC-32, {name}: {checksums} answers agree with the specification"
        )
        .is_ok(),
        Err(why) => {
            // The result is false whether or not this can be printed.
            let _ = writeln!(out, "CRC-32, {name}: {why}");
            false
        }
    }
}

/// Replays with the linked core and with the one written in Rust.
pub(crate) fn replay_all(out: &mut impl Write) -> bool {
    replayed(LINKED, lean_gz_crc32::update, out) & replayed(WRITTEN, written::update, out)
}

/// Counts the instructions of checksums over inputs of some sizes.
#[cfg(target_os = "none")]
pub(crate) mod measure {
    use core::fmt::Write;
    use core::hint::black_box;

    use super::written;
    use crate::measure::{count, stack_fits};

    /// What is measured: a name and the bytes of input.
    const CASES: [(&str, usize); 5] = [
        ("1 MiB", 1 << 20),
        ("a GPT partition array of 16 KiB", 16 << 10),
        ("a GPT header of 92 bytes", 92),
        ("7 bytes", 7),
        ("no bytes", 0),
    ];

    /// Measures everything. `None` if the two differ or the core takes too much stack.
    pub(crate) fn measure(input: &[u8], out: &mut impl Write) -> Option<()> {
        for (name, size) in CASES {
            let input = input.get(..size)?;
            let (a, lean_spent, stack) = count(|| lean_gz_crc32::update(0, black_box(input)))?;
            let (b, rust_spent, _) = count(|| written::update(0, black_box(input)))?;
            writeln!(
                out,
                "CRC-32 of {name}: instructions {lean_spent} compiled from Lean, {rust_spent} \
                 written in Rust; {stack} bytes of stack"
            )
            .ok()?;
            stack_fits(stack, out)?;
            if a != b {
                return None;
            }
        }
        Some(())
    }
}
