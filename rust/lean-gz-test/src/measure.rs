// SPDX-License-Identifier: MIT
//! Counts the instructions of decoding, beside the same algorithm written in Rust. The inputs come
//! from a file that `scripts/inputs.py` writes. Before that it replays the vectors of another file.

use core::ffi::CStr;
use core::fmt::Write;
use core::hint::black_box;

use lean_gz::{Answer, WORK_WORDS};

use crate::bare_metal::{
    File, INPUT, OUTPUT, counter_overflowed, restart_counter, retired, stack_of, with_memory,
};
use crate::{
    Calls, Decoder, Gzip, Inflate, WrittenGzip, WrittenInflate, crc32, replay_changed_members,
    replay_changed_streams,
};

/// The most stack that a call may take, its Rust face and the function around it included.
const STACK: usize = 1024;

/// Replays changed files and measures every core. `None` if one answers wrongly or takes too much stack.
pub(crate) fn measure(out: &mut impl Write) -> Option<()> {
    with_memory(|input, output| {
        if !replay_changed_streams(text_of(c"inflate-changed", input)?, out)
            || !replay_changed_members(text_of(c"gzip-changed", input)?, out)
        {
            return None;
        }
        let mut file = File::open(c"inputs")?;
        while let Some(case) = Case::next(&mut file, input) {
            if case.is_gzip {
                measure_one::<Gzip, WrittenGzip>(&case, input, output, out)?;
            } else {
                measure_one::<Inflate, WrittenInflate>(&case, input, output, out)?;
            }
        }
        crc32::measure::measure(input, out)
    })
}

/// Reads a file of vectors to the front of `input`.
fn text_of<'a>(name: &CStr, input: &'a mut [u8; INPUT]) -> Option<&'a str> {
    let mut file = File::open(name)?;
    let text = input.get_mut(..file.length()?)?;
    file.read(text)?;
    str::from_utf8(text).ok()
}

/// One input to measure, as the file holds it.
struct Case {
    /// Its name, with zeros after it.
    name: [u8; 64],
    /// Whether it is a gzip member, and not a DEFLATE stream.
    is_gzip: bool,
    /// The limit of a call.
    limit: u64,
    /// How many bytes it has.
    length: usize,
    /// How many bytes are in it.
    plain: usize,
    /// The CRC-32 of those.
    checksum: u64,
}

impl Case {
    /// Reads the next one, and its bytes to the front of `input`. `None` at the end of the file.
    fn next(file: &mut File, input: &mut [u8; INPUT]) -> Option<Self> {
        let mut name = [0; 64];
        file.read(&mut name)?;
        let mut number = || {
            let mut bytes = [0; 8];
            file.read(&mut bytes)?;
            Some(u64::from_le_bytes(bytes))
        };
        let is_gzip = number()? != 0;
        let limit = number()?;
        let length = usize::try_from(number()?).ok()?;
        let plain = usize::try_from(number()?).ok()?;
        let checksum = number()?;
        file.read(input.get_mut(..length)?)?;
        Some(Self {
            name,
            is_gzip,
            limit,
            length,
            plain,
            checksum,
        })
    }
}

/// Measures one case with the linked core and with the one written in Rust.
fn measure_one<Linked: Decoder, Written: Decoder>(
    case: &Case,
    input: &[u8; INPUT],
    output: &mut [u8; OUTPUT],
    out: &mut impl Write,
) -> Option<()> {
    let input = input.get(..case.length)?;
    let output = output.get_mut(..case.plain)?;
    let name = str::from_utf8(&case.name).ok()?.trim_end_matches('\0');
    let Some((lean, stack)) = decoded::<Linked>(input, output, case) else {
        // The result is a failure whether or not this can be printed.
        let _ = writeln!(out, "{name}: wrong answer");
        return None;
    };
    let (rust, _) = decoded::<Written>(input, output, case)?;
    writeln!(
        out,
        "{name}: {} bytes in, {} out; instructions {lean} compiled from Lean, {rust} written \
         in Rust; {stack} bytes of stack",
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

/// Runs something, and gives its answer, its instructions and its stack. `None` if they were not
/// counted, or were too many for the counter.
pub(crate) fn count<T>(mut call: impl FnMut() -> T) -> Option<(T, u64, usize)> {
    let mut answer = None;
    let mut spent = 0;
    let stack = stack_of(&mut || {
        restart_counter();
        let start = retired();
        let given = call();
        let end = retired();
        // The counter has 32 bits. A count that wrapped round would make a slow core look fast.
        spent = if counter_overflowed() {
            0
        } else {
            end.saturating_sub(start)
        };
        answer = Some(given);
    });
    // A count of 0 means that nothing was counted, or too much.
    (spent != 0).then_some((answer?, spent, stack))
}

/// The instructions and the stack of decoding an input whole, in calls of at most the case's limit.
fn decoded<D: Decoder>(input: &[u8], output: &mut [u8], case: &Case) -> Option<(u64, usize)> {
    let mut work = [0; WORK_WORDS];
    output.fill(0);
    let (last, spent, stack) = count(|| {
        let mut calls = D::Calls::new(black_box(input), output, &mut work)?;
        loop {
            let answer = calls.decode(black_box(case.limit));
            if !matches!(answer, Answer::More { .. }) {
                break Some(answer);
            }
        }
    })?;
    let whole = Answer::Done {
        consumed: input.len() as u64,
        written: output.len() as u64,
    };
    let checksum = lean_gz_crc32::checksum(output);
    (last == Some(whole) && u64::from(checksum) == case.checksum).then_some((spent, stack))
}
