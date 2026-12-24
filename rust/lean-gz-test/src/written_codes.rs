// SPDX-License-Identifier: MIT
//! The same code tables written directly in safe Rust, with the same algorithm and the same layout,
//! for comparing instruction counts. Nothing else may use it.

use lean_gz_codes::{Symbol, WORK_WORDS};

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

/// Reads one symbol with the tables in `words`, whose main one has `SIZE` words.
fn read<const SIZE: usize>(words: &[u64], bits: u64) -> Option<Symbol> {
    let (main, rest) = words.split_first_chunk::<SIZE>()?;
    let mut entry = *main.get(index(bits) & SIZE.wrapping_sub(1))?;
    if entry == 0 {
        entry = read_long(rest, SIZE.trailing_zeros(), bits)?;
    }
    (entry != 0).then_some(Symbol {
        symbol: entry >> 4,
        length: entry & 15,
    })
}

/// Finds a word of more than `least` bits.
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

/// Puts code lengths where they are read.
fn put<'a>(work: &mut [u64; WORK_WORDS], lengths: impl Iterator<Item = &'a u8>) {
    for (word, length) in work.iter_mut().skip(LENGTHS).zip(lengths) {
        *word = u64::from(*length);
    }
}

/// The tables of a block's two codes, like the linked core's face.
pub(crate) struct Block<'a>(&'a mut [u64; WORK_WORDS]);

impl<'a> Block<'a> {
    /// Builds the tables.
    #[inline(never)]
    pub(crate) fn build(
        work: &'a mut [u64; WORK_WORDS],
        literals: &[u8],
        distances: &[u8],
    ) -> Option<Self> {
        if !(257..=288).contains(&literals.len()) || distances.len() > 32 {
            return None;
        }
        put(work, literals.iter().chain(distances));
        let (tables, lengths) = work.split_at_mut_checked(LENGTHS)?;
        let (first, second) = tables.split_at_mut_checked(SECOND)?;
        let (literals, rest) = lengths.split_at_checked(literals.len())?;
        let distances = rest.get(..distances.len())?;
        if literals.get(256)? & 15 == 0
            || Tables::new(first, 2048)?.build(literals) != 1
            || Tables::new(second, 256)?.build(distances) == 0
        {
            return None;
        }
        Some(Self(work))
    }

    /// Reads a literal, a length or the end of the block.
    #[inline(never)]
    pub(crate) fn literal(&mut self, bits: u64) -> Option<Symbol> {
        read::<2048>(self.0.get(..SECOND)?, bits)
    }

    /// Reads a distance.
    #[inline(never)]
    pub(crate) fn distance(&mut self, bits: u64) -> Option<Symbol> {
        read::<256>(self.0.get(SECOND..LENGTHS)?, bits)
    }
}

/// The tables of the code in which code lengths are written.
pub(crate) struct Lengths<'a>(&'a mut [u64; WORK_WORDS]);

impl<'a> Lengths<'a> {
    /// Builds the tables.
    #[inline(never)]
    pub(crate) fn build(work: &'a mut [u64; WORK_WORDS], lengths: &[u8; 19]) -> Option<Self> {
        put(work, lengths.iter());
        let (tables, lengths) = work.split_at_mut_checked(LENGTHS)?;
        // The rest begins where it does for distances.
        let (main, rest) = tables.get_mut(SECOND..)?.split_at_mut_checked(256)?;
        let (limits, rest) = rest.split_first_chunk_mut()?;
        let (shifts, rest) = rest.split_first_chunk_mut()?;
        let (places, order) = rest.split_first_chunk_mut()?;
        let main = main.get_mut(..128)?;
        let mut tables = Tables {
            main,
            limits,
            shifts,
            places,
            order,
        };
        (tables.build(lengths.get(..19)?) == 1).then_some(Self(work))
    }

    /// Reads a code length.
    #[inline(never)]
    pub(crate) fn length(&mut self, bits: u64) -> Option<Symbol> {
        // Its words have 7 bits at most, so all are in the main table.
        let entry = *self
            .0
            .get(SECOND.wrapping_add(index(bits) & 127))
            .filter(|entry| **entry != 0)?;
        Some(Symbol {
            symbol: entry >> 4,
            length: entry & 15,
        })
    }
}
