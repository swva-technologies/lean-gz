// SPDX-License-Identifier: MIT
//! Code tables: replays the specification's answers, and counts instructions.

use core::fmt::Write;

use lean_gz_codes::{Block, DISTANCES, LITERALS, Lengths, Symbol, WORK_WORDS};

use crate::replay::{Failure, GUARD_WORD, Words};
use crate::written_codes as written;

/// The vectors, as words with white space between them.
const VECTORS: &str = include_str!(concat!(env!("OUT_DIR"), "/codes.vectors"));
/// The fewest answers that must be compared.
const FEWEST: usize = 4000;

/// Tables to test: those of a block, or those for its code lengths.
trait Tables<'a>: Sized {
    /// Builds those of a block, or refuses.
    fn block(work: &'a mut [u64; WORK_WORDS], literals: &[u8], distances: &[u8]) -> Option<Self>;
    /// Builds those for code lengths, or refuses.
    fn lengths(work: &'a mut [u64; WORK_WORDS], lengths: &[u8; 19]) -> Option<Self>;
    /// Reads with the first code, or the only one.
    fn first(&mut self, bits: u64) -> Option<Symbol>;
    /// Reads with the second code, if there is one.
    fn second(&mut self, bits: u64) -> Option<Symbol>;
}

/// A core for code tables, or its second version.
trait Codes {
    /// What it is called.
    const NAME: &str;
    /// Its tables.
    type Tables<'a>: Tables<'a>;
}

/// The linked core.
struct Core;

impl Codes for Core {
    const NAME: &str = "compiled from Lean";
    type Tables<'a> = Linked<'a>;
}

/// The one written in Rust.
struct Direct;

impl Codes for Direct {
    const NAME: &str = "written in Rust";
    type Tables<'a> = Written<'a>;
}

/// The linked core's tables.
enum Linked<'a> {
    /// For a block.
    Block(Block<'a>),
    /// For code lengths.
    Lengths(Lengths<'a>),
}

/// The tables of the one written in Rust.
enum Written<'a> {
    /// For a block.
    Block(written::Block<'a>),
    /// For code lengths.
    Lengths(written::Lengths<'a>),
}

/// Both have calls of the same names.
macro_rules! tables {
    ($tables:ident, $block:ty, $lengths:ty) => {
        impl<'a> Tables<'a> for $tables<'a> {
            fn block(work: &'a mut [u64; WORK_WORDS], first: &[u8], second: &[u8]) -> Option<Self> {
                <$block>::build(work, first, second).map(Self::Block)
            }

            fn lengths(work: &'a mut [u64; WORK_WORDS], lengths: &[u8; 19]) -> Option<Self> {
                <$lengths>::build(work, lengths).map(Self::Lengths)
            }

            fn first(&mut self, bits: u64) -> Option<Symbol> {
                match self {
                    Self::Block(block) => block.literal(bits),
                    Self::Lengths(lengths) => lengths.length(bits),
                }
            }

            fn second(&mut self, bits: u64) -> Option<Symbol> {
                match self {
                    Self::Block(block) => block.distance(bits),
                    Self::Lengths(_) => None,
                }
            }
        }
    };
}

tables!(Linked, Block<'a>, Lengths<'a>);
tables!(Written, written::Block<'a>, written::Lengths<'a>);

/// What the vectors say of a read: 0, or 16 times the symbol plus the bits it took.
fn expected(entry: u64) -> Option<Symbol> {
    (entry != 0).then_some(Symbol {
        symbol: entry >> 4,
        length: entry & 15,
    })
}

/// Compares tables with the specification. Returns how many answers agreed.
fn replay<C: Codes>(vectors: &'static str) -> Result<usize, Failure> {
    let mut vectors = Words::new(vectors);
    let mut agreed: usize = 0;
    let (mut first, mut second) = ([0; LITERALS], [0; DISTANCES]);
    for _ in 0..vectors.number::<usize>()? {
        let first = vectors.bytes(&mut first)?;
        let second = vectors.bytes(&mut second)?;
        // What the work area held before must not matter.
        let mut memory = [GUARD_WORD; WORK_WORDS + 2];
        {
            let [_, work @ .., _] = &mut memory;
            let mut tables = if second.is_empty() {
                C::Tables::lengths(work, first.try_into().map_err(|_| Failure::Malformed)?)
            } else {
                C::Tables::block(work, first, second)
            };
            if tables.is_some() != (vectors.number::<u64>()? == 1) {
                return Err(Failure::Differs(agreed));
            }
            agreed = agreed.saturating_add(1);
            for _ in 0..vectors.number::<usize>()? {
                let tables = tables.as_mut().ok_or(Failure::Malformed)?;
                let bits = vectors.number()?;
                for read in [C::Tables::first, C::Tables::second] {
                    if read(tables, bits) != expected(vectors.number()?) {
                        return Err(Failure::Differs(agreed));
                    }
                    agreed = agreed.saturating_add(1);
                }
            }
        }
        let [low, .., high] = memory;
        if low != GUARD_WORD || high != GUARD_WORD {
            return Err(Failure::Outside(agreed));
        }
    }
    if agreed < FEWEST || !vectors.at_end() {
        return Err(Failure::Malformed);
    }
    Ok(agreed)
}

/// Replays with one kind of tables, and says how that went.
fn replayed<C: Codes>(out: &mut impl Write) -> bool {
    match replay::<C>(VECTORS) {
        Ok(answers) => writeln!(
            out,
            "code tables, {}: {answers} answers agree with the specification",
            C::NAME
        )
        .is_ok(),
        Err(why) => {
            // The result is false whether or not this can be printed.
            let _ = writeln!(out, "code tables, {}: {why}", C::NAME);
            false
        }
    }
}

/// Replays with the linked core and with the one written in Rust.
pub(crate) fn replay_all(out: &mut impl Write) -> bool {
    replayed::<Core>(out) & replayed::<Direct>(out)
}

/// Counts the instructions of building tables and of reading with them.
#[cfg(target_os = "none")]
pub(crate) mod measure {
    use core::fmt::Write;
    use core::hint::black_box;

    use super::{Linked, Tables, WORK_WORDS, Written};
    use crate::measure::{count, stack_fits};

    /// How many symbols each measurement reads.
    const READS: u64 = 1024;

    /// The lengths of the fixed codes of RFC 1951, section 3.2.6.
    fn fixed() -> [u8; 288] {
        let mut lengths = [8; 288];
        for (symbol, length) in lengths.iter_mut().enumerate() {
            match symbol {
                144..256 => *length = 9,
                256..280 => *length = 7,
                _ => {}
            }
        }
        lengths
    }

    /// Lengths like those of a kernel's blocks: 286 symbols, with words of 3 to 15 bits.
    fn varied() -> Option<[u8; 286]> {
        /// How many words have each length. Together they fill the code exactly.
        const COUNTS: [(u8, usize); 13] = [
            (3, 2),
            (4, 1),
            (5, 4),
            (6, 7),
            (7, 13),
            (8, 36),
            (9, 58),
            (10, 67),
            (11, 51),
            (12, 23),
            (13, 9),
            (14, 5),
            (15, 10),
        ];
        let mut lengths = [0; 286];
        let words = COUNTS
            .iter()
            .flat_map(|(length, count)| core::iter::repeat_n(*length, *count));
        // 97 has no factor in common with 286, so this visits every symbol once.
        for (at, length) in (0_usize..).step_by(97).zip(words) {
            *lengths.get_mut(at.checked_rem(286)?)? = length;
        }
        Some(lengths)
    }

    /// The bits that a lookup starts from, from its place in a row of lookups.
    type Start = fn(u64) -> u64;

    /// Prints one measurement. `None` if the core takes too much stack.
    fn say(name: &str, lean: u64, rust: u64, stack: usize, out: &mut impl Write) -> Option<()> {
        writeln!(
            out,
            "code tables, {name}: instructions {lean} compiled from Lean, {rust} written in \
             Rust; {stack} bytes of stack"
        )
        .ok()?;
        stack_fits(stack, out)
    }

    /// Reads `READS` symbols, each from the bits that `start` gives.
    fn read<'a, T: Tables<'a>>(
        tables: &mut T,
        second: bool,
        start: impl Fn(u64) -> u64,
    ) -> Option<u64> {
        let mut sum: u64 = 0;
        for i in 0..READS {
            let bits = start(i);
            let symbol = if second {
                tables.second(bits)
            } else {
                tables.first(bits)
            }?;
            sum = sum.wrapping_mul(3).wrapping_add(symbol.symbol);
        }
        Some(sum)
    }

    /// Measures everything. `None` if the two differ or the core takes too much stack.
    pub(crate) fn measure(out: &mut impl Write) -> Option<()> {
        let (mut lean, mut rust) = ([0; WORK_WORDS], [0; WORK_WORDS]);
        let (fixed, varied) = (fixed(), varied()?);
        let distances = [5; 32];
        let lengths = [4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 6, 6, 0];

        let (a, lean_spent, stack) =
            count(|| Linked::lengths(&mut lean, black_box(&lengths)).is_some())?;
        let (b, rust_spent, _) =
            count(|| Written::lengths(&mut rust, black_box(&lengths)).is_some())?;
        say(
            "a code for code lengths",
            lean_spent,
            rust_spent,
            stack,
            out,
        )?;
        (a && b).then_some(())?;

        let (a, lean_spent, stack) =
            count(|| Linked::block(&mut lean, black_box(&fixed), &distances).is_some())?;
        let (b, rust_spent, _) =
            count(|| Written::block(&mut rust, black_box(&fixed), &distances).is_some())?;
        say("the fixed codes", lean_spent, rust_spent, stack, out)?;
        (a && b).then_some(())?;

        let (a, lean_spent, stack) =
            count(|| Linked::block(&mut lean, black_box(&varied), &distances).is_some())?;
        let (b, rust_spent, _) =
            count(|| Written::block(&mut rust, black_box(&varied), &distances).is_some())?;
        say("codes of 3 to 15 bits", lean_spent, rust_spent, stack, out)?;
        (a && b).then_some(())?;

        let mut lean = Linked::block(&mut lean, &varied, &distances)?;
        let mut rust = Written::block(&mut rust, &varied, &distances)?;
        // A word that starts with 0 is short here, and one that starts with 12 ones is long.
        let cases: [(&str, bool, Start); 3] = [
            ("1,024 words of at most 11 bits", false, |i| {
                (i << 1) & 0x7ff
            }),
            ("1,024 words of more", false, |i| (i << 12) | 0xfff),
            ("1,024 distances", true, |i| i),
        ];
        for (name, second, start) in cases {
            let (a, lean_spent, stack) = count(|| read(&mut lean, second, start))?;
            let (b, rust_spent, _) = count(|| read(&mut rust, second, start))?;
            say(name, lean_spent, rust_spent, stack, out)?;
            if a? != b? {
                return None;
            }
        }
        Some(())
    }
}
