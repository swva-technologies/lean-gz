// SPDX-License-Identifier: MIT
//! Links the CRC-32 core.

#[path = "../core-build/core.rs"]
mod core;

fn main() -> Result<(), Box<dyn std::error::Error>> {
    core::Core {
        module: "Crc32",
        with: &[],
        calls: &[
            (
                "lean_gz_crc32_prepare",
                "(work: *mut u64) -> *mut u64",
                "lean_object *(lean_object *)",
            ),
            // The core gives back a word in place of an address.
            (
                "lean_gz_crc32_update",
                "(n: u64, crc: u64, input: *const u8, work: *const u64) -> *const u64",
                "lean_object *(uint64_t, uint64_t, lean_object *, lean_object *)",
            ),
        ],
    }
    .link()
}
