// SPDX-License-Identifier: MIT
//! The same gzip decoder written directly in safe Rust, with the same algorithm, for comparing
//! instruction counts. Nothing else may use it.

use lean_gz::{Answer, Refusal};

use crate::Calls;
use crate::crc32::Checksum;
use crate::written;
use crate::written_crc32::Tables;

/// The words that the DEFLATE decoder works in, and those of the tables for the checksum.
const INFLATE: usize = lean_gz_inflate::WORK_WORDS;
const TABLES: usize = lean_gz_crc32::WORK_WORDS;

/// One input on its way to being decoded, like the linked core's face.
pub(crate) struct Decoder<'a> {
    input: &'a [u8],
    output: &'a mut [u8],
    inflate: &'a mut [u64; INFLATE],
    tables: &'a mut [u64; TABLES],
    /// The length of the header, how much is written, and its checksum.
    state: &'a mut [u64; 3],
    last: Option<Answer>,
}

impl<'a> Calls<'a> for Decoder<'a> {
    fn new(input: &'a [u8], output: &'a mut [u8], work: &'a mut [u64]) -> Option<Self> {
        let (inflate, rest) = work.split_first_chunk_mut()?;
        let (tables, rest) = rest.split_first_chunk_mut()?;
        Some(Self {
            input,
            output,
            inflate,
            tables,
            state: rest.first_chunk_mut()?,
            last: None,
        })
    }

    fn decode(&mut self, limit: u64) -> Answer {
        if let Some(ended @ (Answer::Done { .. } | Answer::Refused(_))) = self.last {
            return ended;
        }
        let answer = self.go_on(limit).unwrap_or_else(Answer::Refused);
        self.last = Some(answer);
        answer
    }
}

impl Decoder<'_> {
    /// One call.
    fn go_on(&mut self, limit: u64) -> Result<Answer, Refusal> {
        let first = self.last.is_none();
        let tables = if first {
            let tables = Tables::prepare(self.tables);
            *self.state = [header(self.input, tables)? as u64, 0, 0];
            tables
        } else {
            Tables::prepared(self.tables)
        };
        let [start, old, crc] = *self.state;
        let start = usize::try_from(start).map_err(|_| Refusal::Truncated)?;
        let body = self.input.get(start..).ok_or(Refusal::Truncated)?;
        let answer = written::decode(first, body, self.output, limit, self.inflate);
        let (consumed, written) = match answer {
            Answer::Done { consumed, written } => (Some(consumed), written),
            Answer::More { written } => (None, written),
            Answer::Refused(why) => return Err(why),
        };
        let range = usize::try_from(old).ok().zip(usize::try_from(written).ok());
        let new = range
            .and_then(|(old, written)| self.output.get(old..written))
            .ok_or(Refusal::Truncated)?;
        let crc = tables.update(u32::try_from(crc).unwrap_or(0), new);
        *self.state = [start as u64, written, u64::from(crc)];
        let Some(consumed) = consumed else {
            return Ok(Answer::More { written });
        };
        let rest = usize::try_from(consumed)
            .ok()
            .and_then(|consumed| body.get(consumed..));
        let trailer = rest.and_then(|rest| rest.first_chunk::<8>());
        let [a, b, c, d, length @ ..] = *trailer.ok_or(Refusal::Truncated)?;
        if u32::from_le_bytes([a, b, c, d]) != crc {
            return Err(Refusal::WrongChecksum);
        }
        if u64::from(u32::from_le_bytes(length)) != written & 0xffff_ffff {
            return Err(Refusal::WrongLength);
        }
        Ok(Answer::Done {
            consumed: (start as u64).wrapping_add(consumed).wrapping_add(8),
            written,
        })
    }
}

/// The length of a member's header.
fn header(input: &[u8], tables: Tables<'_>) -> Result<usize, Refusal> {
    let start = input.first_chunk::<10>().ok_or(Refusal::Truncated)?;
    let [0x1f, 0x8b, 8, flags @ 0..32, ..] = *start else {
        return Err(Refusal::BadHeader);
    };
    let mut at = 10_usize;
    if flags & 4 != 0 {
        at = at
            .wrapping_add(2)
            .wrapping_add(usize::from(pair(input, at)?));
    }
    for flag in [8, 16] {
        if flags & flag != 0 {
            let text = input.get(at..).ok_or(Refusal::Truncated)?;
            let length = text.iter().position(|byte| *byte == 0);
            at = at
                .wrapping_add(length.ok_or(Refusal::Truncated)?)
                .wrapping_add(1);
        }
    }
    let before = input.get(..at).ok_or(Refusal::Truncated)?;
    if flags & 2 != 0 {
        if u32::from(pair(input, at)?) != tables.update(0, before) & 0xffff {
            return Err(Refusal::BadHeader);
        }
        at = at.wrapping_add(2);
    }
    Ok(at)
}

/// The number in the two bytes from `at`.
fn pair(input: &[u8], at: usize) -> Result<u16, Refusal> {
    let bytes = input.get(at..).and_then(|rest| rest.first_chunk());
    bytes
        .copied()
        .map(u16::from_le_bytes)
        .ok_or(Refusal::Truncated)
}
