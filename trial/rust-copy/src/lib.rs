// SPDX-License-Identifier: MIT
//! The copy inside a stored block, in safe Rust, for the trial of proving Rust through Aeneas.
//!
//! `trial/lean` holds its translation to Lean and the proof about it.

#![no_std]
#![forbid(unsafe_code)]
// Without this the compiler turns the byte loop into a call of the library's copy.
#![no_builtins]

/// Copies `count` bytes of `input` from `from` to `output` from `to`, eight at a time as far as
/// that goes. It refuses, and writes nothing, if they are not all there or do not fit.
#[inline]
pub fn copy(input: &[u8], output: &mut [u8], from: usize, to: usize, count: usize) -> bool {
    if from > input.len() || count > input.len() - from {
        return false;
    }
    if to > output.len() || count > output.len() - to {
        return false;
    }
    let source = &input[from..][..count];
    let target = &mut output[to..][..count];
    let mut at = 0;
    while count - at >= 8 {
        target[at..at + 8].copy_from_slice(&source[at..at + 8]);
        at += 8;
    }
    while at < count {
        target[at] = source[at];
        at += 1;
    }
    true
}
