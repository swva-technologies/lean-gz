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

use lean_gz_inflate::{Answer, WORK_WORDS};

/// One input on its way to being decoded, as a caller sees it.
trait Calls<'a> {
    /// Gets ready to decode.
    fn new(input: &'a [u8], output: &'a mut [u8], work: &'a mut [u64; WORK_WORDS]) -> Self;
    /// Writes at most `limit` more bytes.
    fn decode(&mut self, limit: u64) -> Answer;
}

/// A decoder to test.
trait Decoder {
    /// What it is called.
    const NAME: &str;
    /// Its calls.
    type Calls<'a>: Calls<'a>;
}

/// The linked core.
struct Linked;

impl Decoder for Linked {
    const NAME: &str = "compiled from Lean";
    type Calls<'a> = lean_gz_inflate::Decoder<'a>;
}

impl<'a> Calls<'a> for lean_gz_inflate::Decoder<'a> {
    fn new(input: &'a [u8], output: &'a mut [u8], work: &'a mut [u64; WORK_WORDS]) -> Self {
        Self::new(input, output, work)
    }

    fn decode(&mut self, limit: u64) -> Answer {
        self.decode(limit)
    }
}

/// The one written in Rust.
struct Written;

impl Decoder for Written {
    const NAME: &str = "written in Rust";
    type Calls<'a> = written::Decoder<'a>;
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
    replayed::<Linked>(replay::VECTORS, "inflate", out)
        & replayed::<Written>(replay::VECTORS, "inflate", out)
        & crc32::replay_all(out)
}

/// Replays streams of real files with changes in them, from the text of a file.
fn replay_mutated(vectors: &str, out: &mut impl core::fmt::Write) -> bool {
    replayed::<Linked>(vectors, "inflate, changed files", out)
        & replayed::<Written>(vectors, "inflate, changed files", out)
}

#[cfg(not(target_os = "none"))]
fn main() -> std::process::ExitCode {
    let mut said = String::new();
    let mut good = replay_all(&mut said);
    // Beside that, `scripts/test_cores.py` names a file of vectors.
    for name in std::env::args_os().skip(1) {
        good &= std::fs::read_to_string(name).is_ok_and(|text| replay_mutated(&text, &mut said));
    }
    print!("{said}");
    std::process::ExitCode::from(u8::from(!good))
}
