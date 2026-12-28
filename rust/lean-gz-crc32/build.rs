// SPDX-License-Identifier: MIT
//! Links the CRC-32 core.

#[path = "../core-build/core.rs"]
mod core;

fn main() -> Result<(), Box<dyn std::error::Error>> {
    core::Core {
        module: "Crc32",
        with: &[],
        // The core does not use the last pointer.
        calls: &[(
            "lean_gz_crc32_update",
            "(n: u64, crc: u64, input: *const u8, unused: *const u64) -> u64",
            "uint64_t(uint64_t, uint64_t, uint64_t, lean_object *)",
        )],
    }
    .link()
}
