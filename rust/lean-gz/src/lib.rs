// SPDX-License-Identifier: MIT
//! Unpacks a gzip member (RFC 1952) into memory that the caller supplies.
//!
//! The decoder is Lean code, `LeanGz.Core.Gzip`, that `build.rs` compiles and links. It is proved
//! to do what `LeanGz.Spec.Gzip` says, on every input, inside the memory it is given and in a
//! bounded amount of work. So [`Answer::Done`] means that the checksum and the length at the end of
//! the member are those of the bytes in the output. This crate decides nothing: it hands memory to the decoder and gives
//! its answer a type.
//!
//! On AArch64 the decoder loads and stores several bytes at any address. So its memory must be
//! normal memory, and the MMU must be on.

#![no_std]
#![allow(unsafe_code)]

/// The linked decoder, declared by `build.rs`.
mod linked {
    include!(concat!(env!("OUT_DIR"), "/calls.rs"));
}

/// How many 64-bit words the decoder works in: 33,216 bytes.
pub const WORK_WORDS: usize = 4152;
/// Where the decoder leaves its answer.
const ANSWER: usize = 4144;

/// Why an input is refused.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Refusal {
    /// It ends before the format says it may.
    Truncated,
    /// The header is not one of a gzip member, or its own checksum is wrong.
    BadHeader,
    /// A block has the type that the format reserves.
    BadBlockType,
    /// A stored block's length and the complement of it disagree.
    BadStoredLength,
    /// Code lengths make no acceptable set of codes.
    BadCodeLengths,
    /// Bits are no code word, or a symbol has no meaning.
    BadSymbol,
    /// A match starts before the first byte of the output.
    DistanceTooFar,
    /// The next bytes do not fit in the output.
    OutputFull,
    /// The checksum at the end is not that of what came out.
    WrongChecksum,
    /// The length at the end is not that of what came out.
    WrongLength,
}

/// What a call answers.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Answer {
    /// The whole member was accepted.
    Done {
        /// How many bytes of the input the member took. There may be more after them.
        consumed: u64,
        /// How many bytes of the output are written.
        written: u64,
    },
    /// The limit is reached, and there is more to do. What is written so far is not checked yet.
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
            linked::lean_gz_gunzip(
                self.input.len() as u64,
                self.output.len() as u64,
                first,
                limit,
                self.input.as_ptr(),
                self.output.as_mut_ptr(),
                self.work.as_mut_ptr(),
            )
        };
        let (_, answer) = self.work.split_at(ANSWER);
        let (status, consumed, written) = match answer {
            [status, consumed, written, ..] => (*status, *consumed, *written),
            // Not so: the work area is longer.
            _ => (2, 0, 0),
        };
        let answer = match status {
            0 => Answer::Done { consumed, written },
            1 => Answer::More { written },
            3 => Answer::Refused(Refusal::BadHeader),
            4 => Answer::Refused(Refusal::BadBlockType),
            5 => Answer::Refused(Refusal::BadStoredLength),
            6 => Answer::Refused(Refusal::BadCodeLengths),
            7 => Answer::Refused(Refusal::BadSymbol),
            8 => Answer::Refused(Refusal::DistanceTooFar),
            9 => Answer::Refused(Refusal::OutputFull),
            10 => Answer::Refused(Refusal::WrongChecksum),
            11 => Answer::Refused(Refusal::WrongLength),
            // The decoder answers nothing else. If it did, refusing would be right.
            _ => Answer::Refused(Refusal::Truncated),
        };
        self.last = Some(answer);
        answer
    }
}
