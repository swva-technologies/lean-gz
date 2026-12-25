// SPDX-License-Identifier: MIT
//! The same decoder written directly in safe Rust, with the same algorithm and the same tables,
//! for comparing instruction counts. Nothing else may use it.

use lean_gz::{Answer, Refusal};
use lean_gz_inflate::WORK_WORDS;

use crate::Calls;
use crate::written_codes::{self as codes, Entry};

/// Where the lengths of matches begin in the work area, then the distances, then the state.
const LENGTHS: usize = 3040;
const DISTANCES: usize = 3072;
const STATE: usize = 3104;

/// One input on its way to being decoded, like the linked core's face.
pub(crate) struct Decoder<'a> {
    input: &'a [u8],
    output: &'a mut [u8],
    work: &'a mut [u64; WORK_WORDS],
    last: Option<Answer>,
}

impl<'a> Calls<'a> for Decoder<'a> {
    fn new(input: &'a [u8], output: &'a mut [u8], work: &'a mut [u64]) -> Option<Self> {
        Some(Self {
            input,
            output,
            work: work.first_chunk_mut()?,
            last: None,
        })
    }

    fn decode(&mut self, limit: u64) -> Answer {
        let first = match self.last {
            None => true,
            Some(Answer::More { .. }) => false,
            Some(ended) => return ended,
        };
        let answer = decode(first, self.input, self.output, limit, self.work);
        self.last = Some(answer);
        answer
    }
}

/// The bits that are taken in, and the first byte that is not.
#[derive(Clone, Copy, Default)]
struct Bits {
    at: usize,
    buffer: u64,
    count: u32,
}

impl Bits {
    /// Takes in as many whole bytes as fit, where eight are there.
    #[inline(always)]
    fn refill_word(&mut self, word: u64) {
        self.buffer |= word << (self.count & 63);
        self.at = self
            .at
            .wrapping_add((63_u32.wrapping_sub(self.count) >> 3) as usize);
        self.count |= 56;
    }

    /// The same where fewer than eight are there.
    #[inline(always)]
    fn refill_end(&mut self, input: &[u8]) {
        for byte in input.get(self.at..).unwrap_or(&[]) {
            if self.count >= 56 {
                break;
            }
            self.buffer |= u64::from(*byte) << (self.count & 63);
            self.count = self.count.wrapping_add(8);
            self.at = self.at.wrapping_add(1);
        }
    }

    /// Fills the buffer in either place.
    #[inline(always)]
    fn refill(&mut self, input: &[u8]) {
        if let Some(word) = word_at(input, self.at) {
            self.refill_word(word);
        } else {
            self.refill_end(input);
        }
    }

    /// Drops some bits.
    #[inline(always)]
    fn skip(&mut self, count: u32) {
        self.buffer >>= count & 63;
        self.count = self.count.wrapping_sub(count);
    }

    /// Takes a number of `count` bits. Unless there are `ENOUGH`, they may be missing.
    #[inline(always)]
    fn take<const ENOUGH: bool>(&mut self, count: u32) -> Result<u64, Refusal> {
        if !ENOUGH && self.count < count {
            return Err(Refusal::Truncated);
        }
        let number = self.buffer & !(u64::MAX << (count & 63));
        self.skip(count);
        Ok(number)
    }

    /// Reads one symbol.
    #[inline(always)]
    fn symbol<const ENOUGH: bool, const SIZE: usize>(
        &mut self,
        code: &codes::Code<'_, SIZE>,
    ) -> Result<Entry, Refusal> {
        let entry = code.read(self.buffer).ok_or(Refusal::BadSymbol)?;
        if !ENOUGH && self.count < entry.bits() {
            return Err(Refusal::Truncated);
        }
        self.skip(entry.bits());
        Ok(entry)
    }
}

/// The eight bytes from `at`, if they are there.
#[inline(always)]
fn word_at(bytes: &[u8], at: usize) -> Option<u64> {
    bytes
        .get(at..)?
        .first_chunk()
        .copied()
        .map(u64::from_le_bytes)
}

/// Stores the eight bytes of a word.
#[inline(always)]
fn put_word(bytes: &mut [u8], at: usize, word: u64) -> Option<()> {
    *bytes.get_mut(at..)?.first_chunk_mut()? = word.to_le_bytes();
    Some(())
}

/// Copies from the input, eight bytes at a time and then one at a time.
fn copy_input(to: &mut [u8], from: &[u8]) {
    let ((to, to_rest), (from, from_rest)) = (to.as_chunks_mut::<8>(), from.as_chunks::<8>());
    for (to, from) in to.iter_mut().zip(from) {
        *to = u64::from_le_bytes(*from).to_le_bytes();
    }
    for (to, from) in to_rest.iter_mut().zip(from_rest) {
        *to = *from;
    }
}

/// Copies `count` bytes from `distance` back, which is at least 8, to `at`.
#[inline(always)]
fn copy_far(output: &mut [u8], at: usize, distance: usize, count: usize) -> Option<()> {
    let from = at.wrapping_sub(distance);
    let end = at.wrapping_add(count);
    if count >= 8 {
        let (mut from, mut to) = (from, at);
        for _ in 0..count >> 3 {
            put_word(output, to, word_at(output, from)?)?;
            from = from.wrapping_add(8);
            to = to.wrapping_add(8);
        }
        if count & 7 != 0 {
            let to = end.wrapping_sub(8);
            put_word(output, to, word_at(output, to.wrapping_sub(distance))?)?;
        }
    } else if count >= 4 {
        let word = word_at(output, from)?;
        let [a, b, c, d, ..] = word.to_le_bytes();
        *output.get_mut(at..)?.first_chunk_mut()? = [a, b, c, d];
        let skip = count.wrapping_sub(4);
        let [a, b, c, d, ..] = (word >> ((skip << 3) & 63)).to_le_bytes();
        *output.get_mut(at.wrapping_add(skip)..)?.first_chunk_mut()? = [a, b, c, d];
    } else if count != 0 {
        let bytes = word_at(output, from)?;
        let to = output.get_mut(at..end)?;
        for skip in [0, count >> 1, count.wrapping_sub(1)] {
            let [byte, ..] = (bytes >> ((skip << 3) & 63)).to_le_bytes();
            *to.get_mut(skip)? = byte;
        }
    }
    Some(())
}

/// Copies `count` bytes one at a time.
#[inline(always)]
fn copy_near(output: &mut [u8], at: usize, distance: usize, count: usize) -> Option<()> {
    let output = output.get_mut(at.wrapping_sub(distance)..at.wrapping_add(count))?;
    for from in 0..count {
        *output.get_mut(from.wrapping_add(distance))? = *output.get(from)?;
    }
    Some(())
}

/// Copies `count` bytes, each from `distance` before it.
#[inline(always)]
fn copy_back(output: &mut [u8], at: usize, distance: usize, count: usize) -> Option<()> {
    if distance >= 8 {
        return copy_far(output, at, distance, count);
    }
    if count <= 8 {
        return copy_near(output, at, distance, count);
    }
    copy_near(output, at, distance, 8)?;
    let multiple = (0xeca8_9880_usize >> (distance << 2)) & 15;
    copy_far(output, at.wrapping_add(8), multiple, count.wrapping_sub(8))
}

/// What is left of a block.
#[derive(Clone, Copy)]
enum Left {
    /// Nothing.
    Nothing,
    /// Symbols, after this many bytes of a match at this distance.
    Symbols(usize, usize),
    /// So many stored bytes.
    Stored(usize),
}

/// Where the decoder is.
#[derive(Clone, Copy)]
struct State {
    bits: Bits,
    written: usize,
    left: Left,
    last: bool,
    fixed: bool,
}

/// How a step ended, if it was not refused.
#[derive(PartialEq, Eq)]
enum Ended {
    /// It did all it had to.
    Whole,
    /// It stopped at the call's limit.
    AtLimit,
}

/// One call. It goes on from the work area unless it is the first for an input.
#[inline(never)]
pub(crate) fn decode(
    first: bool,
    input: &[u8],
    output: &mut [u8],
    limit: u64,
    work: &mut [u64; WORK_WORDS],
) -> Answer {
    let mut state = if first {
        prepare(work);
        State {
            bits: Bits::default(),
            written: 0,
            left: Left::Nothing,
            last: false,
            fixed: false,
        }
    } else {
        load(work)
    };
    let room = output.len().saturating_sub(state.written);
    let more = usize::try_from(limit).map_or(room, |limit| limit.min(room));
    let stop = state.written.saturating_add(more);
    match blocks(&mut state, input, output, stop, work) {
        Err(why) => Answer::Refused(why),
        Ok(ended) => {
            store(&state, work);
            let written = state.written as u64;
            if ended == Ended::Whole {
                let unused = (state.bits.count >> 3) as usize;
                Answer::Done {
                    consumed: state.bits.at.saturating_sub(unused) as u64,
                    written,
                }
            } else {
                Answer::More { written }
            }
        }
    }
}

/// Reads the state from the work area.
fn load(work: &[u64; WORK_WORDS]) -> State {
    let word = |at: usize| work.get(STATE.wrapping_add(at)).copied().unwrap_or(0);
    let size = |at: usize| usize::try_from(word(at)).unwrap_or(0);
    State {
        bits: Bits {
            at: size(0),
            buffer: word(1),
            count: u32::try_from(word(2)).unwrap_or(0),
        },
        written: size(3),
        left: match word(4) {
            0 => Left::Nothing,
            1 => Left::Symbols(size(5), size(6)),
            _ => Left::Stored(size(5)),
        },
        last: word(7) != 0,
        fixed: word(8) != 0,
    }
}

/// Writes the state to the work area.
fn store(state: &State, work: &mut [u64; WORK_WORDS]) {
    let (mode, left, distance) = match state.left {
        Left::Nothing => (0, 0, 0),
        Left::Symbols(left, distance) => (1, left, distance),
        Left::Stored(left) => (2, left, 0),
    };
    let words = [
        state.bits.at as u64,
        state.bits.buffer,
        u64::from(state.bits.count),
        state.written as u64,
        mode,
        left as u64,
        distance as u64,
        u64::from(state.last),
        u64::from(state.fixed),
    ];
    for (to, from) in work.iter_mut().skip(STATE).zip(words) {
        *to = from;
    }
}

/// Fills the tables of lengths and distances: 16 times the least, plus the number of extra bits.
fn prepare(work: &mut [u64; WORK_WORDS]) {
    for (k, entry) in (0_u64..29).zip(work.iter_mut().skip(LENGTHS)) {
        let extra = if (8..28).contains(&k) {
            (k >> 2).wrapping_sub(1)
        } else {
            0
        };
        *entry = match k {
            0..8 => k.wrapping_add(3) << 4,
            28 => 258 << 4,
            _ => (((4 | (k & 3)) << (extra & 63)).wrapping_add(3) << 4) | extra,
        };
    }
    for (k, entry) in (0_u64..30).zip(work.iter_mut().skip(DISTANCES)) {
        let extra = (k >> 1).saturating_sub(1);
        *entry = if k < 4 {
            k.wrapping_add(1) << 4
        } else {
            (((2 | (k & 1)) << (extra & 63)).wrapping_add(1) << 4) | extra
        };
    }
}

/// Decodes until the output holds `stop` bytes and another one is due, or to the end.
fn blocks(
    state: &mut State,
    input: &[u8],
    output: &mut [u8],
    stop: usize,
    work: &mut [u64; WORK_WORDS],
) -> Result<Ended, Refusal> {
    loop {
        let ended = match state.left {
            Left::Nothing => Ended::Whole,
            Left::Symbols(left, distance) => {
                let count = left.min(stop.saturating_sub(state.written));
                copy_back(output, state.written, distance, count).ok_or(Refusal::Truncated)?;
                state.written = state.written.wrapping_add(count);
                if count < left {
                    state.left = Left::Symbols(left.wrapping_sub(count), distance);
                    Ended::AtLimit
                } else {
                    symbols(state, input, output, stop, work)?
                }
            }
            Left::Stored(left) => stored(state, left, input, output, stop)?,
        };
        if ended == Ended::AtLimit || state.last {
            return Ok(ended);
        }
        header(state, input, output.len(), work)?;
    }
}

/// Goes on in a stored block.
#[inline(never)]
fn stored(
    state: &mut State,
    left: usize,
    input: &[u8],
    output: &mut [u8],
    stop: usize,
) -> Result<Ended, Refusal> {
    let count = left.min(stop.saturating_sub(state.written));
    let used = state.bits.at.wrapping_add(count);
    let written = state.written.wrapping_add(count);
    let from = input.get(state.bits.at..used).ok_or(Refusal::Truncated)?;
    let to = output
        .get_mut(state.written..written)
        .ok_or(Refusal::OutputFull)?;
    copy_input(to, from);
    state.bits.at = used;
    state.written = written;
    if count < left {
        state.left = Left::Stored(left.wrapping_sub(count));
        return Ok(Ended::AtLimit);
    }
    state.left = Left::Nothing;
    Ok(Ended::Whole)
}

/// The tables that decoding symbols needs.
#[derive(Clone, Copy)]
struct Tables<'a> {
    literals: codes::Code<'a, 2048>,
    distances: codes::Code<'a, 256>,
    length: &'a [u64; 29],
    distance: &'a [u64; 30],
}

/// Decodes symbols up to the end of the block, or to the call's limit.
#[inline(never)]
fn symbols(
    state: &mut State,
    input: &[u8],
    output: &mut [u8],
    stop: usize,
    work: &[u64; WORK_WORDS],
) -> Result<Ended, Refusal> {
    let tables = tables(work).ok_or(Refusal::Truncated)?;
    let (mut bits, mut at) = (state.bits, state.written);
    let ended = loop {
        let ended = if let Some(word) = word_at(input, bits.at) {
            bits.refill_word(word);
            item::<true>(&tables, &mut bits, output, &mut at, stop)?
        } else {
            bits.refill_end(input);
            item::<false>(&tables, &mut bits, output, &mut at, stop)?
        };
        if let Some(left) = ended {
            state.left = left;
            break if matches!(left, Left::Nothing) {
                Ended::Whole
            } else {
                Ended::AtLimit
            };
        }
    };
    state.bits = bits;
    state.written = at;
    Ok(ended)
}

/// Finds the tables in the work area.
fn tables(work: &[u64; WORK_WORDS]) -> Option<Tables<'_>> {
    Some(Tables {
        literals: codes::Code::new(work.get(..2384)?)?,
        distances: codes::Code::new(work.get(2384..2720)?)?,
        length: work.get(LENGTHS..)?.first_chunk()?,
        distance: work.get(DISTANCES..)?.first_chunk()?,
    })
}

/// Decodes one literal or match. Gives what is left of the block if that is where it stops.
#[inline(always)]
fn item<const ENOUGH: bool>(
    tables: &Tables<'_>,
    bits: &mut Bits,
    output: &mut [u8],
    at: &mut usize,
    stop: usize,
) -> Result<Option<Left>, Refusal> {
    let before = *bits;
    let entry = bits.symbol::<ENOUGH, 2048>(&tables.literals)?;
    if let Some(byte) = entry.literal() {
        if *at >= stop {
            if stop >= output.len() {
                return Err(Refusal::OutputFull);
            }
            *bits = before;
            return Ok(Some(Left::Symbols(0, 0)));
        }
        *output.get_mut(*at).ok_or(Refusal::OutputFull)? = byte;
        *at = at.wrapping_add(1);
        return Ok(None);
    }
    if entry.symbol() == 256 {
        return Ok(Some(Left::Nothing));
    }
    let base = tables
        .length
        .get(entry.symbol().wrapping_sub(257))
        .ok_or(Refusal::BadSymbol)?;
    let length = plus_extra::<ENOUGH>(*base, bits)?;
    let entry = bits.symbol::<ENOUGH, 256>(&tables.distances)?;
    let base = tables
        .distance
        .get(entry.symbol())
        .ok_or(Refusal::BadSymbol)?;
    let distance = plus_extra::<ENOUGH>(*base, bits)?;
    if distance > *at {
        return Err(Refusal::DistanceTooFar);
    }
    let room = stop.saturating_sub(*at);
    if length <= room {
        copy_back(output, *at, distance, length).ok_or(Refusal::OutputFull)?;
        *at = at.wrapping_add(length);
        return Ok(None);
    }
    if output.len().saturating_sub(*at) < length {
        return Err(Refusal::OutputFull);
    }
    copy_back(output, *at, distance, room).ok_or(Refusal::OutputFull)?;
    *at = stop;
    Ok(Some(Left::Symbols(length.wrapping_sub(room), distance)))
}

/// A length or distance: the least that its symbol stands for, plus its extra bits.
#[inline(always)]
fn plus_extra<const ENOUGH: bool>(base: u64, bits: &mut Bits) -> Result<usize, Refusal> {
    let extra = bits.take::<ENOUGH>((base & 15) as u32)?;
    Ok((base >> 4).wrapping_add(extra) as usize)
}

/// Reads the header of the next block.
#[inline(never)]
fn header(
    state: &mut State,
    input: &[u8],
    capacity: usize,
    work: &mut [u64; WORK_WORDS],
) -> Result<(), Refusal> {
    let bits = &mut state.bits;
    bits.refill(input);
    let header = bits.take::<false>(3)?;
    state.last = header & 1 != 0;
    match header >> 1 {
        0 => {
            bits.skip(bits.count & 7);
            let lengths = bits.take::<false>(32)?;
            let length = lengths & 0xffff;
            if length != !(lengths >> 16) & 0xffff {
                return Err(Refusal::BadStoredLength);
            }
            let at = bits.at.wrapping_sub((bits.count >> 3) as usize);
            *bits = Bits {
                at,
                buffer: 0,
                count: 0,
            };
            let length = length as usize;
            if input.len().saturating_sub(at) < length {
                return Err(Refusal::Truncated);
            }
            if capacity.saturating_sub(state.written) < length {
                return Err(Refusal::OutputFull);
            }
            state.left = Left::Stored(length);
        }
        1 => {
            if !state.fixed {
                codes::fixed(work).ok_or(Refusal::BadCodeLengths)?;
            }
            state.fixed = true;
            state.left = Left::Symbols(0, 0);
        }
        2 => {
            dynamic(bits, input, work)?;
            state.fixed = false;
            state.left = Left::Symbols(0, 0);
        }
        _ => return Err(Refusal::BadBlockType),
    }
    Ok(())
}

/// Reads the codes of a dynamic block and builds their tables.
#[inline(never)]
fn dynamic(bits: &mut Bits, input: &[u8], work: &mut [u64; WORK_WORDS]) -> Result<(), Refusal> {
    const ORDER: [u8; 19] = [
        16, 17, 18, 0, 8, 7, 9, 6, 10, 5, 11, 4, 12, 3, 13, 2, 14, 1, 15,
    ];
    bits.refill(input);
    let counts = bits.take::<false>(14)?;
    let literals = (counts & 31).wrapping_add(257) as usize;
    let distances = ((counts >> 5) & 31).wrapping_add(1) as usize;
    let sent = (counts >> 10).wrapping_add(4) as usize;
    if literals > 286 {
        return Err(Refusal::BadCodeLengths);
    }
    let lengths = codes::lengths(work).ok_or(Refusal::Truncated)?;
    lengths.iter_mut().take(19).for_each(|length| *length = 0);
    for place in ORDER.iter().take(sent) {
        bits.refill(input);
        let length = bits.take::<false>(3)?;
        if let Some(to) = lengths.get_mut(usize::from(*place)) {
            *to = length;
        }
    }
    codes::build_lengths(work).ok_or(Refusal::BadCodeLengths)?;
    let total = literals.wrapping_add(distances);
    let (code, lengths) = codes::length_code(work).ok_or(Refusal::Truncated)?;
    let lengths = lengths.get_mut(..total).ok_or(Refusal::BadCodeLengths)?;
    let mut done = 0;
    while done < total {
        bits.refill(input);
        let entry = bits.symbol::<false, 128>(&code)?;
        let symbol = entry.symbol();
        let (width, least) = match symbol {
            0..16 => {
                *lengths.get_mut(done).ok_or(Refusal::BadCodeLengths)? = symbol as u64;
                done = done.wrapping_add(1);
                continue;
            }
            16 => (2, 3),
            17 => (3, 3),
            _ => (7, 11),
        };
        let times = ((bits.take::<false>(width)? & 0x7f) as usize).wrapping_add(least);
        let length = if symbol == 16 {
            *lengths
                .get(done.wrapping_sub(1))
                .ok_or(Refusal::BadCodeLengths)?
        } else {
            0
        };
        let end = done.wrapping_add(times);
        let to = lengths.get_mut(done..end).ok_or(Refusal::BadCodeLengths)?;
        for to in to {
            *to = length;
        }
        done = end;
    }
    codes::build(work, literals, distances).ok_or(Refusal::BadCodeLengths)
}
