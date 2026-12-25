// SPDX-License-Identifier: MIT
//! Test program for the linked cores. It is never part of a product.
//!
//! It replays what a core's specification answers against the linked core, on the host and
//! as a bare-metal program on an emulated Cortex-A76. There it also counts
//! instructions, beside the same algorithm written directly in Rust.

#![cfg_attr(target_os = "none", no_std, no_main)]
// Without this the compiler turns the copy written in Rust into a call of the library's.
#![no_builtins]

#[cfg(target_os = "none")]
mod bare_metal;
mod crc32;
#[cfg(target_os = "none")]
mod measure;
mod replay;
mod written;
mod written_codes;
mod written_crc32;
mod written_gzip;

use lean_gz::{Answer, Refusal};

/// One input on its way to being decoded, as a caller sees it.
trait Calls<'a>: Sized {
    /// Gets ready to decode. `None` if the work area is too short.
    fn new(input: &'a [u8], output: &'a mut [u8], work: &'a mut [u64]) -> Option<Self>;
    /// Writes at most `limit` more bytes.
    fn decode(&mut self, limit: u64) -> Answer;
}

/// A decoder to test.
trait Decoder {
    /// What it is called.
    const NAME: &str;
    /// How many words it works in.
    const WORDS: usize;
    /// Its calls.
    type Calls<'a>: Calls<'a>;
}

/// What the linked cores and those written in Rust are called.
const LINKED: &str = "compiled from Lean";
const WRITTEN: &str = "written in Rust";

/// The linked core for DEFLATE.
struct Inflate;

impl Decoder for Inflate {
    const NAME: &str = LINKED;
    const WORDS: usize = lean_gz_inflate::WORK_WORDS;
    type Calls<'a> = lean_gz_inflate::Decoder<'a>;
}

impl<'a> Calls<'a> for lean_gz_inflate::Decoder<'a> {
    fn new(input: &'a [u8], output: &'a mut [u8], work: &'a mut [u64]) -> Option<Self> {
        Some(Self::new(input, output, work.first_chunk_mut()?))
    }

    fn decode(&mut self, limit: u64) -> Answer {
        use lean_gz_inflate as inflate;
        match self.decode(limit) {
            inflate::Answer::Done { consumed, written } => Answer::Done { consumed, written },
            inflate::Answer::More { written } => Answer::More { written },
            inflate::Answer::Refused(why) => Answer::Refused(match why {
                inflate::Refusal::Truncated => Refusal::Truncated,
                inflate::Refusal::BadBlockType => Refusal::BadBlockType,
                inflate::Refusal::BadStoredLength => Refusal::BadStoredLength,
                inflate::Refusal::BadCodeLengths => Refusal::BadCodeLengths,
                inflate::Refusal::BadSymbol => Refusal::BadSymbol,
                inflate::Refusal::DistanceTooFar => Refusal::DistanceTooFar,
                inflate::Refusal::OutputFull => Refusal::OutputFull,
            }),
        }
    }
}

/// The one for DEFLATE written in Rust.
struct WrittenInflate;

impl Decoder for WrittenInflate {
    const NAME: &str = WRITTEN;
    const WORDS: usize = lean_gz_inflate::WORK_WORDS;
    type Calls<'a> = written::Decoder<'a>;
}

/// The linked core for gzip.
struct Gzip;

impl Decoder for Gzip {
    const NAME: &str = LINKED;
    const WORDS: usize = lean_gz::WORK_WORDS;
    type Calls<'a> = lean_gz::Decoder<'a>;
}

impl<'a> Calls<'a> for lean_gz::Decoder<'a> {
    fn new(input: &'a [u8], output: &'a mut [u8], work: &'a mut [u64]) -> Option<Self> {
        Some(Self::new(input, output, work.first_chunk_mut()?))
    }

    fn decode(&mut self, limit: u64) -> Answer {
        self.decode(limit)
    }
}

/// The one for gzip written in Rust.
struct WrittenGzip;

impl Decoder for WrittenGzip {
    const NAME: &str = WRITTEN;
    const WORDS: usize = lean_gz::WORK_WORDS;
    type Calls<'a> = written_gzip::Decoder<'a>;
}

/// Replays with one decoder, and says how that went.
fn replayed<D: Decoder>(vectors: &str, what: &str, out: &mut impl core::fmt::Write) -> bool {
    match replay::replay::<D>(vectors) {
        Ok(calls) => writeln!(
            out,
            "{what}, {}: {calls} answers agree with the specification",
            D::NAME
        )
        .is_ok(),
        Err(why) => {
            // The result is false whether or not this can be printed.
            let _ = writeln!(out, "{what}, {}: {why}", D::NAME);
            false
        }
    }
}

/// Replays the vectors that are built in.
fn replay_all(out: &mut impl core::fmt::Write) -> bool {
    replayed::<Inflate>(replay::INFLATE, "inflate", out)
        & replayed::<WrittenInflate>(replay::INFLATE, "inflate", out)
        & replayed::<Gzip>(replay::GZIP, "gzip", out)
        & replayed::<WrittenGzip>(replay::GZIP, "gzip", out)
        & crc32::replay_all(out)
}

/// Replays streams of real files with changes in them, from the text of a file.
fn replay_changed_streams(vectors: &str, out: &mut impl core::fmt::Write) -> bool {
    replayed::<Inflate>(vectors, "inflate, changed files", out)
        & replayed::<WrittenInflate>(vectors, "inflate, changed files", out)
}

/// The same for gzip members.
fn replay_changed_members(vectors: &str, out: &mut impl core::fmt::Write) -> bool {
    replayed::<Gzip>(vectors, "gzip, changed files", out)
        & replayed::<WrittenGzip>(vectors, "gzip, changed files", out)
}

/// Whether the linked core unpacks a whole file to what is expected, in calls of some size.
#[cfg(not(target_os = "none"))]
fn unpacks(member: &[u8], expected: &[u8], limit: u64) -> bool {
    // One byte more than it needs, which must stay as it is.
    let mut output = vec![0xa5; expected.len().saturating_add(1)];
    let mut work = vec![0; lean_gz::WORK_WORDS];
    let Some(mut calls) = <lean_gz::Decoder<'_> as Calls<'_>>::new(member, &mut output, &mut work)
    else {
        return false;
    };
    let whole = Answer::Done {
        consumed: member.len() as u64,
        written: expected.len() as u64,
    };
    while matches!(calls.decode(limit), Answer::More { .. }) {}
    calls.decode(limit) == whole && output.split_last() == Some((&0xa5, expected))
}

/// Beside what is built in, `scripts/test_cores.py` names four files: vectors of changed streams, vectors
/// of changed members, a gzip file, and what is in it.
#[cfg(not(target_os = "none"))]
fn main() -> std::process::ExitCode {
    let mut said = String::new();
    let mut good = replay_all(&mut said);
    let names: Vec<_> = std::env::args_os().skip(1).collect();
    let read = |name| std::fs::read(name).unwrap_or_default();
    match names.as_slice() {
        [] => {}
        [streams, members, file, expected] => {
            let (streams, members) = (read(streams), read(members));
            good &= replay_changed_streams(&String::from_utf8_lossy(&streams), &mut said);
            good &= replay_changed_members(&String::from_utf8_lossy(&members), &mut said);
            let (file, expected) = (read(file), read(expected));
            for limit in [u64::MAX, 65_536] {
                let right = !expected.is_empty() && unpacks(&file, &expected, limit);
                good &= right;
                let word = if right { "right" } else { "wrong" };
                said.push_str(&format!(
                    "a real file, at most {limit} bytes a call: {word}, {} bytes from {}\n",
                    expected.len(),
                    file.len()
                ));
            }
        }
        _ => good = false,
    }
    print!("{said}");
    std::process::ExitCode::from(u8::from(!good))
}
