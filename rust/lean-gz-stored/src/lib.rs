// SPDX-License-Identifier: MIT
//! Decodes a DEFLATE stream of stored blocks, and refuses the two compressed kinds.
//!
//! It is the pilot for the inflate decoder, and goes when that is there. The decoder is Lean
//! code, `LeanGz.Core.Stored`, that `build.rs` compiles and links. It is proved to do what
//! `LeanGz.Spec.Stored` says, on every input, inside the memory it is given and in a
//! bounded amount of work. This crate decides nothing: it hands memory to the decoder and gives
//! its answer a type.
//!
//! On AArch64 the decoder loads and stores eight bytes at any address. So its memory must be
//! normal memory, and the MMU must be on.

#![no_std]
#![allow(unsafe_code)]

/// The linked decoder, declared by `build.rs`.
mod linked {
    include!(concat!(env!("OUT_DIR"), "/calls.rs"));
}

/// How many 64-bit words the decoder works in.
pub const WORK_WORDS: usize = 5;

/// Why an input is refused.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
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
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Answer {
    /// The input was accepted.
    Done {
        /// How many bytes of the input the stream took.
        consumed: u64,
        /// How many bytes of the output are written.
        written: u64,
    },
    /// The limit is reached, and there is more to write.
    More {
        /// How many bytes of the output are written, counted from the first call.
        written: u64,
    },
    /// The input was refused. What is in the output means nothing.
    Refused(Refusal),
}

/// One input on its way to being decoded. It holds on to its memory, so nothing else can
/// change it between two calls.
#[derive(Debug)]
pub struct Decoder<'a> {
    input: &'a [u8],
    output: &'a mut [u8],
    work: &'a mut [u64; WORK_WORDS],
    /// The last answer, if there was a call.
    last: Option<Answer>,
}

impl<'a> Decoder<'a> {
    /// Gets ready to decode. The three pieces of memory may hold anything.
    #[must_use]
    pub fn new(input: &'a [u8], output: &'a mut [u8], work: &'a mut [u64; WORK_WORDS]) -> Self {
        Self {
            input,
            output,
            work,
            last: None,
        }
    }

    /// Decodes until at most `limit` more bytes are written. A limit of `u64::MAX` decodes
    /// everything. After an answer other than [`Answer::More`], it gives that one again.
    pub fn decode(&mut self, limit: u64) -> Answer {
        let first = match self.last {
            None => 1,
            Some(Answer::More { .. }) => 0,
            Some(ended) => return ended,
        };
        // SAFETY: the pointers and lengths are those of three live slices. This has the
        // output and the work area to itself, and the input does not change. The decoder is
        // proved to stay inside them, and keeps no pointer.
        unsafe {
            linked::lean_gz_stored(
                self.input.len() as u64,
                self.output.len() as u64,
                first,
                limit,
                self.input.as_ptr(),
                self.output.as_mut_ptr(),
                self.work.as_mut_ptr(),
            )
        };
        let [status, consumed, written, ..] = *self.work;
        let answer = match status {
            0 => Answer::Done { consumed, written },
            1 => Answer::More { written },
            4 => Answer::Refused(Refusal::BadBlockType),
            5 => Answer::Refused(Refusal::BadStoredLength),
            9 => Answer::Refused(Refusal::OutputFull),
            // The decoder answers nothing else. If it did, refusing would be right.
            _ => Answer::Refused(Refusal::Truncated),
        };
        self.last = Some(answer);
        answer
    }
}
