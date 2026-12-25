// SPDX-License-Identifier: MIT
//! The CRC-32 of gzip, which GPT partition tables use too.
//!
//! The code that runs is Lean code, `LeanGz.Core.Crc32`, that `build.rs` compiles and links.
//! It is proved to equal the bit-by-bit definition in `LeanGz.Spec.Crc32`, on every input, to
//! read only that input and to do a bounded amount of work. It needs no tables and no memory of
//! its own. This crate decides nothing.
//!
//! On AArch64 the core loads eight bytes at any address. So its memory must be normal memory,
//! and the MMU must be on.

#![no_std]
#![allow(unsafe_code)]

/// The linked core, declared by `build.rs`.
mod linked {
    include!(concat!(env!("OUT_DIR"), "/calls.rs"));
}

/// The CRC-32 of some bytes.
#[must_use]
pub fn checksum(bytes: &[u8]) -> u32 {
    update(0, bytes)
}

/// Goes on from the CRC-32 of some bytes to that of those and `more` after them. The CRC-32
/// of no bytes is 0.
#[must_use]
pub fn update(crc: u32, more: &[u8]) -> u32 {
    // SAFETY: the first pointer is that of a live slice, with its length. The core is proved to
    // stay inside it and to store nothing, and keeps no pointer. Its work area has no words, so it
    // does not use the second pointer.
    let word = unsafe {
        linked::lean_gz_crc32_update(
            more.len() as u64,
            u64::from(crc),
            more.as_ptr(),
            core::ptr::null(),
        )
    };
    let [a, b, c, d, ..] = word.addr().to_le_bytes();
    u32::from_le_bytes([a, b, c, d])
}
