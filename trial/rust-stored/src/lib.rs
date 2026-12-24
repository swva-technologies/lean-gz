// SPDX-License-Identifier: MIT
//! A stored-block decoder around the proved copy. **Nothing is proved about this file.** It
//! is here to count the copy's instructions in the same place as the pilot's, and to see
//! whether Aeneas translates a whole decoder.

#![no_std]
#![forbid(unsafe_code)]
#![no_builtins]

use rust_copy::copy;

/// Why an input is refused.
#[derive(Clone, Copy)]
pub enum Refusal {
    /// It ends before the format says it may.
    Truncated,
    /// A block is not a stored one.
    BadBlockType,
    /// A stored block's length and the complement of it disagree.
    BadStoredLength,
    /// The next block does not fit in the output.
    OutputFull,
}

/// What a call answers.
#[derive(Clone, Copy)]
pub enum Answer {
    /// The input was accepted.
    Done {
        /// How many bytes of the input the stream took.
        consumed: usize,
        /// How many bytes of the output are written.
        written: usize,
    },
    /// The limit is reached, and there is more to write.
    More {
        /// How many bytes of the output are written, counted from the first call.
        written: usize,
    },
    /// The input was refused.
    Refused(Refusal),
}

/// Where the decoder is between two calls.
#[derive(Clone, Copy)]
pub struct State {
    /// How much of the input is used.
    pub used: usize,
    /// How much of the output is written.
    pub written: usize,
    /// What is left of the block.
    pub left: usize,
    /// Whether the block is the last one.
    pub last: bool,
}

/// The smaller one. It is a function because Aeneas writes what follows a branch once for each
/// arm.
fn least(a: usize, b: usize) -> usize {
    if a < b { a } else { b }
}

/// Decodes from `state` until at most `limit` more bytes are written.
#[inline(never)]
pub fn decode(input: &[u8], output: &mut [u8], limit: usize, state: &mut State) -> Answer {
    if state.written > output.len() {
        return Answer::Refused(Refusal::OutputFull);
    }
    let room = output.len() - state.written;
    let stop = state.written + least(limit, room);
    let mut used = state.used;
    let mut written = state.written;
    let mut left = state.left;
    let mut last = state.last;
    loop {
        let room = stop - written;
        let count = least(room, left);
        if !copy(input, output, used, written, count) {
            return Answer::Refused(Refusal::Truncated);
        }
        used += count;
        written += count;
        left -= count;
        if left != 0 {
            *state = State { used, written, left, last };
            return Answer::More { written };
        }
        if last {
            *state = State { used, written, left, last };
            return Answer::Done { consumed: used, written };
        }
        let rest = &input[used..];
        if rest.is_empty() {
            return Answer::Refused(Refusal::Truncated);
        }
        let header = rest[0];
        if (header >> 1) & 3 != 0 {
            return Answer::Refused(Refusal::BadBlockType);
        }
        if rest.len() < 5 {
            return Answer::Refused(Refusal::Truncated);
        }
        let length = rest[1] as usize | (rest[2] as usize) << 8;
        let check = rest[3] as usize | (rest[4] as usize) << 8;
        if length + check != 0xffff {
            return Answer::Refused(Refusal::BadStoredLength);
        }
        if rest.len() - 5 < length {
            return Answer::Refused(Refusal::Truncated);
        }
        if output.len() - written < length {
            return Answer::Refused(Refusal::OutputFull);
        }
        used += 5;
        left = length;
        last = header & 1 != 0;
    }
}
