// SPDX-License-Identifier: MIT
//! Links the gzip decoder.

#[path = "../core-build/core.rs"]
mod core;

fn main() -> Result<(), Box<dyn std::error::Error>> {
    core::Core {
        module: "Gzip",
        with: &["Codes", "Inflate", "Crc32"],
        calls: &[(
            "lean_gz_gunzip",
            "(n: u64, c: u64, first: u64, limit: u64, input: *const u8, output: *mut u8, \
             work: *mut u64) -> *mut u64",
            "lean_object *(uint64_t, uint64_t, uint64_t, uint64_t, lean_object *, \
             lean_object *, lean_object *)",
        )],
    }
    .link()
}
