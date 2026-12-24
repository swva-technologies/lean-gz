// SPDX-License-Identifier: MIT
//! The CRC-32 of gzip, which GPT partition tables use too.
//!
//! The code that runs is Lean code, `LeanGz.Core.Crc32`, that `build.rs` compiles and links.
//! It is proved to equal the bit-by-bit definition in `LeanGz.Spec.Crc32`, on every input, to
//! stay inside the memory it is given and to do a bounded amount of work. This crate decides
//! nothing.
//!
//! On AArch64 the core loads eight bytes at any address. So its memory must be normal memory,
//! and the MMU must be on.

#![no_std]
#![allow(unsafe_code)]

/// The linked core, declared by `build.rs`.
mod linked {
    include!(concat!(env!("OUT_DIR"), "/calls.rs"));
}

/// How many 64-bit words the tables take: 8 KiB.
pub const WORK_WORDS: usize = 1024;

/// Tables that are filled, in the caller's memory. Nothing can change them while this is in use.
#[derive(Clone, Copy)]
pub struct Tables<'a>(&'a [u64; WORK_WORDS]);

impl<'a> Tables<'a> {
    /// Fills the tables. The memory may hold anything before.
    #[must_use]
    pub fn prepare(work: &'a mut [u64; WORK_WORDS]) -> Self {
        // SAFETY: the pointer is that of a live array, which this has to itself. The core is
        // proved to stay inside it, and keeps no pointer.
        unsafe { linked::lean_gz_crc32_prepare(work.as_mut_ptr()) };
        Self(work)
    }

    /// The CRC-32 of some bytes.
    #[must_use]
    pub fn checksum(self, bytes: &[u8]) -> u32 {
        self.update(0, bytes)
    }

    /// Goes on from the CRC-32 of some bytes to that of those and `more` after them. The CRC-32
    /// of no bytes is 0.
    #[must_use]
    pub fn update(self, crc: u32, more: &[u8]) -> u32 {
        // SAFETY: the pointers are those of a live slice, with its length, and a live array.
        // The core is proved to stay inside them and to store nothing, and keeps no pointer.
        let word = unsafe {
            linked::lean_gz_crc32_update(
                more.len() as u64,
                u64::from(crc),
                more.as_ptr(),
                self.0.as_ptr(),
            )
        };
        let [a, b, c, d, ..] = word.addr().to_le_bytes();
        u32::from_le_bytes([a, b, c, d])
    }
}
