// SPDX-License-Identifier: MIT
//! CRC-32: replays the specification's answers, and counts instructions.

use core::fmt::Write;

use lean_gz_crc32::{Tables, WORK_WORDS};

use crate::replay::{BYTES, Failure, GUARD_WORD, Words};
use crate::written_crc32 as written;

/// The vectors, as words with white space between them.
const VECTORS: &str = include_str!(concat!(env!("OUT_DIR"), "/crc32.vectors"));
/// The fewest checksums that must be compared.
const FEWEST: usize = 4000;

/// A CRC-32 to test, with its tables filled.
pub(crate) trait Checksum<'a>: Copy {
    /// What it is called.
    const NAME: &'static str;
    /// Fills the tables.
    fn prepare(work: &'a mut [u64; WORK_WORDS]) -> Self;
    /// Goes on from the CRC-32 of some bytes to that of those and `more` after them.
    fn update(self, crc: u32, more: &[u8]) -> u32;
}

impl<'a> Checksum<'a> for Tables<'a> {
    const NAME: &'static str = "compiled from Lean";

    fn prepare(work: &'a mut [u64; WORK_WORDS]) -> Self {
        Self::prepare(work)
    }

    fn update(self, crc: u32, more: &[u8]) -> u32 {
        self.update(crc, more)
    }
}

/// Compares checksums with the specification's, each over bytes that come in pieces. Returns how
/// many agreed.
fn replay<'a, C: Checksum<'a>>(
    work: &'a mut [u64; WORK_WORDS],
    vectors: &'static str,
) -> Result<usize, Failure> {
    // What the work area held before must not matter.
    work.fill(GUARD_WORD);
    let checksum = C::prepare(work);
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
            crc = checksum.update(crc, piece);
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
fn replayed<'a, C: Checksum<'a>>(
    memory: &'a mut [u64; WORK_WORDS + 2],
    out: &mut impl Write,
) -> bool {
    *memory = [GUARD_WORD; WORK_WORDS + 2];
    let [_, work @ .., _] = memory;
    match replay::<C>(work, VECTORS) {
        Ok(checksums) => writeln!(
            out,
            "CRC-32, {}: {checksums} answers agree with the specification",
            C::NAME
        )
        .is_ok(),
        Err(why) => {
            // The result is false whether or not this can be printed.
            let _ = writeln!(out, "CRC-32, {}: {why}", C::NAME);
            false
        }
    }
}

/// Whether the words around the tables are as they were.
fn guarded(memory: &[u64; WORK_WORDS + 2], out: &mut impl Write) -> bool {
    let [low, .., high] = memory;
    let same = *low == GUARD_WORD && *high == GUARD_WORD;
    if !same {
        // The result is false whether or not this can be printed.
        let _ = writeln!(out, "CRC-32: a store outside the tables");
    }
    same
}

/// Replays with the linked core and with the one written in Rust.
pub(crate) fn replay_all(out: &mut impl Write) -> bool {
    let mut memory = [0; WORK_WORDS + 2];
    let linked = replayed::<Tables<'_>>(&mut memory, out) & guarded(&memory, out);
    let direct = replayed::<written::Tables<'_>>(&mut memory, out) & guarded(&memory, out);
    linked & direct
}

/// Counts the instructions of filling the tables and of checksums over inputs of some sizes.
#[cfg(target_os = "none")]
pub(crate) mod measure {
    use core::fmt::Write;
    use core::hint::black_box;

    use super::{Checksum, Tables, WORK_WORDS, written};
    use crate::bare_metal::{retired, stack_of};
    use crate::measure::stack_fits;

    /// What is measured: a name and the bytes of input.
    const CASES: [(&str, usize); 5] = [
        ("1 MiB", 1 << 20),
        ("a GPT partition array of 16 KiB", 16 << 10),
        ("a GPT header of 92 bytes", 92),
        ("7 bytes", 7),
        ("no bytes", 0),
    ];

    /// Runs something, and gives its answer, its instructions and its stack.
    fn count<T>(mut call: impl FnMut() -> T) -> Option<(T, u64, usize)> {
        let mut answer = None;
        let mut spent = 0;
        let stack = stack_of(&mut || {
            let start = retired();
            let given = call();
            spent = retired().wrapping_sub(start);
            answer = Some(given);
        });
        // A count of 0 means that nothing was counted.
        (spent != 0).then_some((answer?, spent, stack))
    }

    /// Measures everything. `None` if the two differ or the core takes too much stack.
    pub(crate) fn measure(input: &[u8], out: &mut impl Write) -> Option<()> {
        let (mut lean, mut rust) = ([0; WORK_WORDS], [0; WORK_WORDS]);
        let ((), lean_spent, stack) = count(|| {
            let _ = black_box(Tables::prepare(black_box(&mut lean)));
        })?;
        let ((), rust_spent, _) = count(|| {
            let _ = black_box(written::Tables::prepare(black_box(&mut rust)));
        })?;
        writeln!(
            out,
            "CRC-32, filling the tables: instructions {lean_spent} compiled from Lean, \
             {rust_spent} written in Rust; {stack} bytes of stack"
        )
        .ok()?;
        stack_fits(stack, out)?;
        if lean != rust {
            return None;
        }
        let lean = <Tables<'_> as Checksum<'_>>::prepare(&mut lean);
        let rust = written::Tables::prepare(&mut rust);
        for (name, size) in CASES {
            let input = input.get(..size)?;
            let (a, lean_spent, stack) = count(|| lean.update(0, black_box(input)))?;
            let (b, rust_spent, _) = count(|| rust.update(0, black_box(input)))?;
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
