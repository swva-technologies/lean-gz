// SPDX-License-Identifier: MIT
//! The code tables of a DEFLATE block: built from the lengths of the code words, or refused.
//!
//! The code that runs is Lean code, `LeanGz.Core.Codes`, that `build.rs` compiles and links. It is
//! proved to refuse exactly the lengths that the specification refuses, to read every symbol as
//! the specification does, to stay inside its memory and to do a bounded amount of work. This crate
//! decides nothing. It is here for the tests, and goes when the inflate core uses the tables.

#![no_std]
#![allow(unsafe_code)]

/// The linked core, declared by `build.rs`.
mod linked {
    include!(concat!(env!("OUT_DIR"), "/calls.rs"));
}

/// How many 64-bit words the tables and the code lengths take: 24,320 bytes.
pub const WORK_WORDS: usize = 3040;
/// Where the code lengths go.
const LENGTHS: usize = 2720;
/// The most symbols for literals and lengths.
pub const LITERALS: usize = 288;
/// The most symbols for distances.
pub const DISTANCES: usize = 32;

/// A symbol that was read.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Symbol {
    /// Its number.
    pub symbol: u64,
    /// How many bits its word has.
    pub length: u64,
}

/// What an entry of the tables says: nothing, or a symbol and the length of its word.
fn symbol(entry: *const u64) -> Option<Symbol> {
    // The core gives back a word in place of an address.
    let entry = entry.addr() as u64;
    (entry != 0).then_some(Symbol {
        symbol: entry >> 4,
        length: entry & 15,
    })
}

/// Puts code lengths where the core reads them. Only their lowest four bits count.
fn put<'a>(work: &mut [u64; WORK_WORDS], lengths: impl Iterator<Item = &'a u8>) {
    for (word, length) in work.iter_mut().skip(LENGTHS).zip(lengths) {
        *word = u64::from(*length);
    }
}

/// The tables of a block's two codes, in the caller's memory.
pub struct Block<'a>(&'a mut [u64; WORK_WORDS]);

impl<'a> Block<'a> {
    /// Builds the tables from the lengths of the code words. The memory may hold anything before.
    /// `None` if the lengths make no acceptable codes.
    #[must_use]
    pub fn build(
        work: &'a mut [u64; WORK_WORDS],
        literals: &[u8],
        distances: &[u8],
    ) -> Option<Self> {
        put(work, literals.iter().chain(distances));
        // SAFETY: the pointer is that of a live array, which this has to itself. The core is
        // proved to stay inside it on every input, and keeps no pointer.
        let good = unsafe {
            linked::lean_gz_codes_build(
                literals.len() as u64,
                distances.len() as u64,
                work.as_mut_ptr(),
            )
        };
        (good.addr() == 1).then_some(Self(work))
    }

    /// The literal, length or end of the block whose word starts `bits`, the first bit lowest.
    /// `None` if none does. Only the lowest 15 bits count.
    #[must_use]
    pub fn literal(&mut self, bits: u64) -> Option<Symbol> {
        // SAFETY: as in `build`.
        symbol(unsafe { linked::lean_gz_codes_read_literal(bits, self.0.as_mut_ptr()) })
    }

    /// The same for distances.
    #[must_use]
    pub fn distance(&mut self, bits: u64) -> Option<Symbol> {
        // SAFETY: as in `build`.
        symbol(unsafe { linked::lean_gz_codes_read_distance(bits, self.0.as_mut_ptr()) })
    }
}

/// The tables of the code in which code lengths are written. They use the memory of a block's
/// distances.
pub struct Lengths<'a>(&'a mut [u64; WORK_WORDS]);

impl<'a> Lengths<'a> {
    /// Builds the tables from the lengths of the 19 code words. `None` if the code is not
    /// complete.
    #[must_use]
    pub fn build(work: &'a mut [u64; WORK_WORDS], lengths: &[u8; 19]) -> Option<Self> {
        put(work, lengths.iter());
        // SAFETY: as in `Block::build`.
        let good = unsafe { linked::lean_gz_codes_build_lengths(work.as_mut_ptr()) };
        (good.addr() == 1).then_some(Self(work))
    }

    /// The symbol whose word starts `bits`, as in [`Block::literal`].
    #[must_use]
    pub fn length(&mut self, bits: u64) -> Option<Symbol> {
        // SAFETY: as in `Block::build`.
        symbol(unsafe { linked::lean_gz_codes_read_length(bits, self.0.as_mut_ptr()) })
    }
}
