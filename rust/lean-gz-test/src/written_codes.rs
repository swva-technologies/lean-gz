// SPDX-License-Identifier: MIT
//! The same code tables written directly in safe Rust, with the same algorithm and the same layout,
//! for comparing instruction counts. Nothing else may use it.

use lean_gz_inflate::WORK_WORDS;

/// Where the words for distances begin.
const SECOND: usize = 2384;
/// Where the code lengths are.
const LENGTHS: usize = 2720;

/// The tables of one code.
struct Tables<'a> {
    /// An entry for each value of the next bits.
    main: &'a mut [u64],
    /// Its first word is not used here.
    limits: &'a mut [u64; 16],
    /// What turns a word's value into its place.
    shifts: &'a mut [u64; 16],
    /// Counts, then places.
    places: &'a mut [u64; 16],
    /// The entries in the order of their words.
    order: &'a mut [u64],
}

/// The lowest 16 bits, the first one last.
fn reversed(bits: u64) -> u64 {
    let [a, b, ..] = bits.to_le_bytes();
    u64::from(u16::from_le_bytes([a, b]).reverse_bits())
}

/// An index, which is always below 2^16.
fn index(x: u64) -> usize {
    let [a, b, ..] = x.to_le_bytes();
    usize::from(u16::from_le_bytes([a, b]))
}

/// Puts a word in a slice, if it is inside.
fn set(words: &mut [u64], at: usize, value: u64) {
    if let Some(word) = words.get_mut(at) {
        *word = value;
    }
}

impl<'a> Tables<'a> {
    /// The tables whose first `size` words are the main one.
    fn new(words: &'a mut [u64], size: usize) -> Option<Self> {
        let (main, rest) = words.split_at_mut_checked(size)?;
        let (limits, rest) = rest.split_first_chunk_mut()?;
        let (shifts, rest) = rest.split_first_chunk_mut()?;
        let (places, order) = rest.split_first_chunk_mut()?;
        Some(Self {
            main,
            limits,
            shifts,
            places,
            order,
        })
    }

    /// Builds them, and says what the core's verdict says.
    #[inline(never)]
    fn build(&mut self, lengths: &[u64]) -> u64 {
        self.places.fill(0);
        for length in lengths {
            if let Some(count) = self.places.get_mut(index(length & 15)) {
                *count = count.wrapping_add(1);
            }
        }
        let (mut value, mut place) = (0_u64, 0_u64);
        let rows = self.limits.iter_mut().zip(self.shifts.iter_mut());
        for (n, ((limit, shift), at)) in (0_u32..).zip(rows.zip(self.places.iter_mut())).skip(1) {
            let count = *at;
            *at = place;
            *shift = place.wrapping_sub(value);
            *limit = value.wrapping_add(count) << (16_u32.wrapping_sub(n) & 63);
            value = value.wrapping_add(count).wrapping_mul(2);
            place = place.wrapping_add(count);
        }
        let verdict = if value == 65536 {
            1
        } else if value == place << 15 && place <= 1 {
            2
        } else {
            return 0;
        };
        for (symbol, length) in (0_u64..).zip(lengths) {
            let length = length & 15;
            if length != 0
                && let Some(at) = self.places.get_mut(index(length))
            {
                let place = *at;
                *at = place.wrapping_add(1);
                set(self.order, index(place), (symbol << 4) | length);
            }
        }
        self.fill();
        verdict
    }

    /// Fills the main table: doubles it for each length, and puts in the words of that length.
    fn fill(&mut self) {
        set(self.main, 0, 0);
        set(self.main, 1, 0);
        let (mut size, mut first) = (1_usize, 0_usize);
        let rows = self.shifts.iter().zip(self.places.iter());
        for (n, (shift, stop)) in (0_u32..).zip(rows).skip(1) {
            if n > 1 {
                let Some((low, high)) = self.main.split_at_mut_checked(size) else {
                    return;
                };
                let to = high.as_chunks_mut::<2>().0;
                for (to, from) in to.iter_mut().zip(low.as_chunks::<2>().0) {
                    *to = *from;
                }
            }
            size = size.wrapping_mul(2);
            if size > self.main.len() {
                return;
            }
            let stop = index(*stop);
            let mut value = (first as u64).wrapping_sub(*shift);
            for entry in self.order.get(first..stop).unwrap_or(&[]) {
                let at = reversed(value << (16_u32.wrapping_sub(n) & 63));
                set(self.main, index(at), *entry);
                value = value.wrapping_add(1);
            }
            first = stop;
        }
    }
}

/// What the tables say of some bits: 16 times a symbol, plus the length of its word.
#[derive(Clone, Copy)]
pub(crate) struct Entry(u64);

impl Entry {
    /// How many bits the word has.
    #[inline(always)]
    pub(crate) fn bits(self) -> u32 {
        (self.0 & 15) as u32
    }

    /// The symbol.
    #[inline(always)]
    pub(crate) fn symbol(self) -> usize {
        (self.0 >> 4) as usize
    }

    /// The byte that it stands for, if it does.
    #[inline(always)]
    pub(crate) fn literal(self) -> Option<u8> {
        let [byte, ..] = (self.0 >> 4).to_le_bytes();
        (self.0 < 4096).then_some(byte)
    }
}

/// The tables of a code whose main one has `SIZE` words, to read with.
#[derive(Clone, Copy)]
pub(crate) struct Code<'a, const SIZE: usize> {
    main: &'a [u64; SIZE],
    rest: &'a [u64],
}

impl<'a, const SIZE: usize> Code<'a, SIZE> {
    /// Finds them at the front of `words`.
    pub(crate) fn new(words: &'a [u64]) -> Option<Self> {
        let (main, rest) = words.split_first_chunk()?;
        Some(Self { main, rest })
    }

    /// Reads the symbol whose word starts some bits.
    #[inline(always)]
    pub(crate) fn read(&self, bits: u64) -> Option<Entry> {
        let entry = *self.main.get(index(bits) & SIZE.wrapping_sub(1))?;
        if entry != 0 {
            return Some(Entry(entry));
        }
        read_long(self.rest, SIZE.trailing_zeros(), bits)
            .filter(|entry| *entry != 0)
            .map(Entry)
    }
}

/// Finds a word of more than `least` bits.
#[inline(never)]
fn read_long(rest: &[u64], least: u32, bits: u64) -> Option<u64> {
    let (limits, rest) = rest.split_first_chunk::<16>()?;
    let (shifts, rest) = rest.split_first_chunk::<16>()?;
    let (_, order) = rest.split_first_chunk::<16>()?;
    let x = reversed(bits);
    for n in least.wrapping_add(1)..16 {
        if x < *limits.get(n as usize)? {
            let value = x >> (16_u32.wrapping_sub(n) & 63);
            let place = value.wrapping_add(*shifts.get(n as usize)?);
            return order.get(index(place)).copied();
        }
    }
    None
}

/// Where the code lengths are read.
pub(crate) fn lengths(work: &mut [u64; WORK_WORDS]) -> Option<&mut [u64; 320]> {
    work.get_mut(LENGTHS..)?.first_chunk_mut()
}

/// Builds the tables of the fixed codes.
#[inline(never)]
pub(crate) fn fixed(work: &mut [u64; WORK_WORDS]) -> Option<()> {
    for (symbol, length) in lengths(work)?.iter_mut().enumerate() {
        *length = match symbol {
            0..144 | 280..288 => 8,
            144..256 => 9,
            256..280 => 7,
            _ => 5,
        };
    }
    build(work, 288, 32)
}

/// Builds the tables of a block's two codes from the lengths, or refuses them.
#[inline(never)]
pub(crate) fn build(work: &mut [u64; WORK_WORDS], literals: usize, distances: usize) -> Option<()> {
    let (tables, lengths) = work.split_at_mut_checked(LENGTHS)?;
    let (first, second) = tables.split_at_mut_checked(SECOND)?;
    let (literals, rest) = lengths.split_at_checked(literals)?;
    let distances = rest.get(..distances)?;
    (literals.get(256)? & 15 != 0
        && Tables::new(first, 2048)?.build(literals) == 1
        && Tables::new(second, 256)?.build(distances) != 0)
        .then_some(())
}

/// The tables for code lengths: the main one has 128 words, and the rest begins where it does for
/// distances.
#[inline(never)]
pub(crate) fn build_lengths(work: &mut [u64; WORK_WORDS]) -> Option<()> {
    let (tables, lengths) = work.split_at_mut_checked(LENGTHS)?;
    let mut tables = Tables::new(tables.get_mut(SECOND..)?, 256)?;
    tables.main = tables.main.get_mut(..128)?;
    (tables.build(lengths.get(..19)?) == 1).then_some(())
}

/// The code for code lengths, to read with, and where the lengths go. Its words have 7 bits at most,
/// so all are in the main table.
pub(crate) fn length_code(work: &mut [u64; WORK_WORDS]) -> Option<(Code<'_, 128>, &mut [u64])> {
    let (tables, lengths) = work.split_at_mut_checked(LENGTHS)?;
    Some((Code::new(tables.get(SECOND..)?)?, lengths))
}
