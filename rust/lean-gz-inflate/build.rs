// SPDX-License-Identifier: MIT
//! Links the DEFLATE decoder.

#[path = "../core-build/core.rs"]
mod core;

fn main() -> Result<(), Box<dyn std::error::Error>> {
    core::Core {
        module: "Inflate",
        with: &["Codes"],
        calls: &[(
            "lean_gz_inflate",
            "(n: u64, c: u64, first: u64, limit: u64, input: *const u8, output: *mut u8, \
             work: *mut u64) -> *mut u64",
            "lean_object *(uint64_t, uint64_t, uint64_t, uint64_t, lean_object *, \
             lean_object *, lean_object *)",
        )],
    }
    .link()
}
