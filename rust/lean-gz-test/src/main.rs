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
#[cfg(target_os = "none")]
mod measure;
mod replay;
mod trial;
mod written;

use lean_gz_stored::{Answer, WORK_WORDS};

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
    type Calls<'a> = lean_gz_stored::Decoder<'a>;
}

impl<'a> Calls<'a> for lean_gz_stored::Decoder<'a> {
    fn new(input: &'a [u8], output: &'a mut [u8], work: &'a mut [u64; WORK_WORDS]) -> Self {
        Self::new(input, output, work)
    }

    fn decode(&mut self, limit: u64) -> Answer {
        self.decode(limit)
    }
}

/// The one written in Rust. It copies as the core does (0), with the library's routine (1) or
/// with the proved one of the Aeneas trial (2).
struct Written<const COPY: u8>;

impl<const COPY: u8> Decoder for Written<COPY> {
    const NAME: &str = match COPY {
        0 => "written in Rust",
        1 => "written in Rust, library copy",
        _ => "written in Rust, proved copy",
    };
    type Calls<'a> = written::Decoder<'a, COPY>;
}

/// The decoder of the Aeneas trial, around the proved copy.
struct Trial;

impl Decoder for Trial {
    const NAME: &str = "Aeneas trial";
    type Calls<'a> = trial::Decoder<'a>;
}

/// Replays with one decoder, and says how that went.
fn replayed<D: Decoder>(out: &mut impl core::fmt::Write) -> bool {
    match replay::replay::<D>() {
        Ok(calls) => writeln!(
            out,
            "stored blocks, {}: {calls} answers agree with the specification",
            D::NAME
        )
        .is_ok(),
        Err(why) => {
            // The result is false whether or not this can be printed.
            let _ = writeln!(out, "stored blocks, {}: {why}", D::NAME);
            false
        }
    }
}

/// Replays with every decoder.
fn replay_all(out: &mut impl core::fmt::Write) -> bool {
    replayed::<Linked>(out)
        & replayed::<Written<0>>(out)
        & replayed::<Written<1>>(out)
        & replayed::<Written<2>>(out)
        & replayed::<Trial>(out)
}

#[cfg(not(target_os = "none"))]
fn main() -> std::process::ExitCode {
    let mut said = String::new();
    let good = replay_all(&mut said);
    print!("{said}");
    std::process::ExitCode::from(u8::from(!good))
}
