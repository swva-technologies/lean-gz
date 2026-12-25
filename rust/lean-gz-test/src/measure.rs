// SPDX-License-Identifier: MIT
//! Counts the instructions of decoding, beside the same algorithm written in Rust.

use core::fmt::Write;
use core::hint::black_box;

use lean_gz_stored::{Answer, WORK_WORDS};

use crate::bare_metal::{INPUT, OUTPUT, retired, stack_of, with_memory};
use crate::{Calls, Decoder, Linked, Written, codes, crc32};

/// The most stack that a call may take, its Rust face and the function around it included.
const STACK: usize = 512;

/// What is measured: a name, the bytes in each block, how many blocks, and the limit of a call.
const CASES: [(&str, u16, usize, u64); 7] = [
    ("1 MiB in blocks of 65,535 bytes", 65_535, 16, u64::MAX),
    ("the same, 4,096 bytes a call", 65_535, 16, 4096),
    ("blocks of 1,000 bytes", 1000, 1000, u64::MAX),
    ("blocks of 64 bytes", 64, 10_000, u64::MAX),
    ("blocks of 8 bytes", 8, 100_000, u64::MAX),
    ("blocks of 7 bytes", 7, 100_000, u64::MAX),
    ("empty blocks", 0, 100_000, u64::MAX),
];

/// Measures every core. `None` if one answers wrongly or takes too much stack.
pub(crate) fn measure(out: &mut impl Write) -> Option<()> {
    with_memory(|input, output| {
        for case in &CASES {
            measure_one(case, input, output, out)?;
        }
        crc32::measure::measure(input, out)?;
        codes::measure::measure(out)
    })
}

/// Measures one case with each decoder.
fn measure_one(
    &(name, size, blocks, limit): &(&str, u16, usize, u64),
    input: &mut [u8; INPUT],
    output: &mut [u8; OUTPUT],
    out: &mut impl Write,
) -> Option<()> {
    let input = fill(input, size, blocks)?;
    let output = output.get_mut(..usize::from(size).checked_mul(blocks)?)?;
    let (lean, stack) = decoded::<Linked>(input, output, limit)?;
    let (rust, _) = decoded::<Written<false>>(input, output, limit)?;
    let (library, _) = decoded::<Written<true>>(input, output, limit)?;
    writeln!(
        out,
        "{name}: {} bytes in, {} out; instructions {lean} compiled from Lean, {rust} written \
         in Rust, {library} with the library's copy; {stack} bytes of stack",
        input.len(),
        output.len()
    )
    .ok()?;
    stack_fits(stack, out)
}

/// `None`, and a word on why, if a call took too much stack.
pub(crate) fn stack_fits(stack: usize, out: &mut impl Write) -> Option<()> {
    if stack > STACK {
        // The result is a failure whether or not this can be printed.
        let _ = writeln!(out, "{stack} bytes of stack is too much");
        return None;
    }
    Some(())
}

/// Runs something, and gives its answer, its instructions and its stack.
pub(crate) fn count<T>(mut call: impl FnMut() -> T) -> Option<(T, u64, usize)> {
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

/// Writes a stream of blocks of one size.
fn fill(memory: &mut [u8; INPUT], size: u16, blocks: usize) -> Option<&[u8]> {
    let each = usize::from(size).checked_add(5)?;
    let input = memory.get_mut(..each.checked_mul(blocks)?)?;
    let mut value: u8 = 0;
    for (at, block) in input.chunks_exact_mut(each).enumerate() {
        let (header, bytes) = block.split_first_chunk_mut()?;
        let ([a, b], [c, d]) = (size.to_le_bytes(), (!size).to_le_bytes());
        *header = [u8::from(at.checked_add(1)? == blocks), a, b, c, d];
        for byte in bytes {
            value = value.wrapping_mul(5).wrapping_add(1);
            *byte = value;
        }
    }
    Some(input)
}

/// The instructions and the stack of decoding an input whole, in calls of at most `limit` bytes.
fn decoded<D: Decoder>(input: &[u8], output: &mut [u8], limit: u64) -> Option<(u64, usize)> {
    let mut work = [0; WORK_WORDS];
    output.fill(0);
    let mut answer = None;
    let mut spent = 0;
    let stack = stack_of(&mut || {
        let mut calls = D::Calls::new(black_box(input), output, &mut work);
        let start = retired();
        let last = loop {
            let answer = calls.decode(black_box(limit));
            if !matches!(answer, Answer::More { .. }) {
                break answer;
            }
        };
        spent = retired().wrapping_sub(start);
        answer = Some(last);
    });
    let whole = Answer::Done {
        consumed: input.len() as u64,
        written: output.len() as u64,
    };
    // A count of 0 means that nothing was counted.
    if answer != Some(whole) || spent == 0 {
        return None;
    }
    let blocks = input.chunks_exact(input.len().checked_div(blocks_in(input)?)?);
    let mut expected = blocks.flat_map(|block| block.iter().skip(5));
    output
        .iter()
        .all(|byte| expected.next() == Some(byte))
        .then_some((spent, stack))
}

/// How many blocks a stream that [`fill`] wrote has.
fn blocks_in(input: &[u8]) -> Option<usize> {
    let &[_, a, b, ..] = input.first_chunk::<5>()?;
    let each = usize::from(u16::from_le_bytes([a, b])).checked_add(5)?;
    input.len().checked_div(each)
}
