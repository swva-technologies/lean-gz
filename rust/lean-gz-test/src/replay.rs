// SPDX-License-Identifier: MIT
//! Replays the vectors that `lean/Vectors.lean` prints for inflate and gzip: inputs, corrupted ones, and
//! the specification's answers. Guard bytes around both memories show a store outside them.

use core::fmt;
use core::str::SplitAsciiWhitespace;

use lean_gz::{Answer, Refusal, WORK_WORDS};

use crate::{Calls, Decoder};

/// The vectors that are built in, as words with white space between them.
pub(crate) const INFLATE: &str = include_str!(concat!(env!("OUT_DIR"), "/inflate.vectors"));
/// Those for gzip.
pub(crate) const GZIP: &str = include_str!(concat!(env!("OUT_DIR"), "/gzip.vectors"));
/// The fewest answers that must be compared.
const FEWEST: usize = 20_000;
/// The longest input or output, with its guards.
pub(crate) const BYTES: usize = 8192;
/// What guard bytes and unwritten bytes hold.
const GUARD: u8 = 0xa5;
/// The same for the work area.
pub(crate) const GUARD_WORD: u64 = 0x5a5a_5a5a_5a5a_5a5a;

/// Why a replay failed.
#[derive(Debug)]
pub(crate) enum Failure {
    /// The vectors are not in their format, or too few.
    Malformed,
    /// The answer that follows this many is not the specification's.
    Differs(usize),
    /// After this many answers, the bytes are not the specification's.
    WrongBytes(usize),
    /// After this many answers, a byte that should not have changed did.
    Outside(usize),
}

impl fmt::Display for Failure {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Malformed => f.write_str("the vectors are not in their format"),
            Self::Differs(agreed) => write!(f, "after {agreed} answers, one differs"),
            Self::WrongBytes(agreed) => write!(f, "after {agreed} answers, a wrong byte"),
            Self::Outside(agreed) => write!(f, "after {agreed} answers, a store outside"),
        }
    }
}

/// The words that are left.
pub(crate) struct Words<'a>(SplitAsciiWhitespace<'a>);

impl<'a> Words<'a> {
    /// All the words of some vectors.
    pub(crate) fn new(vectors: &'a str) -> Self {
        Self(vectors.split_ascii_whitespace())
    }

    /// Whether none is left.
    pub(crate) fn at_end(mut self) -> bool {
        self.0.next().is_none()
    }

    /// The next word.
    fn word(&mut self) -> Result<&'a str, Failure> {
        self.0.next().ok_or(Failure::Malformed)
    }

    /// The next number.
    pub(crate) fn number<N: TryFrom<u64>>(&mut self) -> Result<N, Failure> {
        let number: u64 = self.word()?.parse().map_err(|_| Failure::Malformed)?;
        N::try_from(number).map_err(|_| Failure::Malformed)
    }

    /// The next bytes, written to the front of `to`.
    pub(crate) fn bytes<'b>(&mut self, to: &'b mut [u8]) -> Result<&'b [u8], Failure> {
        let text = self.word()?;
        let digits = if text == "-" { "" } else { text };
        let (pairs, []) = digits.as_bytes().as_chunks::<2>() else {
            return Err(Failure::Malformed);
        };
        let to = to.get_mut(..pairs.len()).ok_or(Failure::Malformed)?;
        for (byte, pair) in to.iter_mut().zip(pairs) {
            let pair = str::from_utf8(pair).map_err(|_| Failure::Malformed)?;
            *byte = u8::from_str_radix(pair, 16).map_err(|_| Failure::Malformed)?;
        }
        Ok(to)
    }

    /// The next answer.
    fn answer(&mut self) -> Result<Answer, Failure> {
        Ok(match self.word()? {
            "0" => Answer::Done {
                consumed: self.number()?,
                written: self.number()?,
            },
            "1" => Answer::More {
                written: self.number()?,
            },
            "2" => Answer::Refused(match self.word()? {
                "truncated" => Refusal::Truncated,
                "header" => Refusal::BadHeader,
                "checksum" => Refusal::WrongChecksum,
                "size" => Refusal::WrongLength,
                "type" => Refusal::BadBlockType,
                "length" => Refusal::BadStoredLength,
                "codes" => Refusal::BadCodeLengths,
                "symbol" => Refusal::BadSymbol,
                "distance" => Refusal::DistanceTooFar,
                "full" => Refusal::OutputFull,
                _ => return Err(Failure::Malformed),
            }),
            _ => return Err(Failure::Malformed),
        })
    }
}

/// Compares a decoder's answers with the specification's. Returns how many agreed.
pub(crate) fn replay<D: Decoder>(vectors: &str) -> Result<usize, Failure> {
    let mut vectors = Words::new(vectors);
    let mut agreed: usize = 0;
    let (mut source, mut expected, mut region) = ([0; BYTES], [0; BYTES], [GUARD; BYTES]);
    for case in 0..vectors.number::<usize>()? {
        // Every pair of alignments of the input and the output comes up.
        let (skew, before) = (case % 8, (case / 8) % 8);
        let input = vectors.bytes(source.get_mut(skew..).ok_or(Failure::Malformed)?)?;
        let capacity: usize = vectors.number()?;
        let expected = vectors.bytes(&mut expected)?;
        region.fill(GUARD);
        // What the work area held before must not matter.
        let mut work = [GUARD_WORD; WORK_WORDS + 2];
        let (low, rest) = region.split_at_mut(before.saturating_add(8));
        let (output, high) = rest
            .split_at_mut_checked(capacity)
            .ok_or(Failure::Malformed)?;
        let (work_low, rest) = work.split_at_mut(1);
        let (words, work_high) = rest
            .split_at_mut_checked(D::WORDS)
            .ok_or(Failure::Malformed)?;
        let mut answer = None;
        {
            let mut calls = D::Calls::new(input, output, words).ok_or(Failure::Malformed)?;
            for _ in 0..vectors.number::<usize>()? {
                let given = calls.decode(vectors.number()?);
                if given != vectors.answer()? {
                    return Err(Failure::Differs(agreed));
                }
                answer = Some(given);
                agreed = agreed.saturating_add(1);
            }
        }
        let mut same = low.iter().chain(high.iter()).all(|byte| *byte == GUARD);
        same &= work_low
            .iter()
            .chain(work_high.iter())
            .all(|word| *word == GUARD_WORD);
        if let Some(Answer::Done { written, .. } | Answer::More { written }) = answer {
            let written = usize::try_from(written).map_err(|_| Failure::Malformed)?;
            let (held, free) = output.split_at_checked(written).ok_or(Failure::Malformed)?;
            if expected.get(..written) != Some(held) {
                return Err(Failure::WrongBytes(agreed));
            }
            same &= free.iter().all(|byte| *byte == GUARD);
        }
        if !same {
            return Err(Failure::Outside(agreed));
        }
    }
    if agreed < FEWEST || !vectors.at_end() {
        return Err(Failure::Malformed);
    }
    Ok(agreed)
}
