// SPDX-License-Identifier: MIT
//! The same CRC-32 written directly in safe Rust, with the same algorithm and the same tables, for
//! comparing instruction counts. Nothing else may use it.

use lean_gz_crc32::WORK_WORDS;

use crate::crc32::Checksum;

/// Filled tables, like the linked core's face.
#[derive(Clone, Copy)]
pub(crate) struct Tables<'a>(&'a [u64; WORK_WORDS]);

impl<'a> Tables<'a> {
    /// Tables that are filled already.
    pub(crate) fn prepared(work: &'a [u64; WORK_WORDS]) -> Self {
        Self(work)
    }
}

/// Eight steps of CRC-32, one for each bit.
fn byte_step(mut x: u64) -> u64 {
    for _ in 0..8 {
        x = (x >> 1) ^ (0xedb8_8320 & (x & 1).wrapping_neg());
    }
    x
}

/// The low half of a table's word for a byte.
fn low(table: &[u64; 256], byte: u8) -> u64 {
    table.get(usize::from(byte)).unwrap_or(&0) & 0xffff_ffff
}

/// The high half of a table's word for a byte.
fn high(table: &[u64; 256], byte: u8) -> u64 {
    table.get(usize::from(byte)).unwrap_or(&0) >> 32
}

impl<'a> Checksum<'a> for Tables<'a> {
    const NAME: &'static str = "written in Rust";

    #[inline(never)]
    fn prepare(work: &'a mut [u64; WORK_WORDS]) -> Self {
        for byte in 0..=u8::MAX {
            let mut x = u64::from(byte);
            for table in work.as_chunks_mut::<256>().0 {
                let first = byte_step(x);
                x = byte_step(first);
                if let Some(entry) = table.get_mut(usize::from(byte)) {
                    *entry = first | (x << 32);
                }
            }
        }
        Self(work)
    }

    #[inline(never)]
    fn update(self, crc: u32, more: &[u8]) -> u32 {
        let ([t0, t1, t2, t3], []) = self.0.as_chunks::<256>() else {
            return 0;
        };
        let mut state = u64::from(!crc);
        let (words, rest) = more.as_chunks::<8>();
        for word in words {
            let [a, b, c, d, e, f, g, h] = (state ^ u64::from_le_bytes(*word)).to_le_bytes();
            state = high(t3, a)
                ^ low(t3, b)
                ^ high(t2, c)
                ^ low(t2, d)
                ^ high(t1, e)
                ^ low(t1, f)
                ^ high(t0, g)
                ^ low(t0, h);
        }
        for byte in rest {
            let [lowest, ..] = (state ^ u64::from(*byte)).to_le_bytes();
            state = low(t0, lowest) ^ (state >> 8);
        }
        let [a, b, c, d, ..] = state.to_le_bytes();
        !u32::from_le_bytes([a, b, c, d])
    }
}
