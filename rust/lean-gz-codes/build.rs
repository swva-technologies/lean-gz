// SPDX-License-Identifier: MIT
//! Links the core that builds and reads code tables.

#[path = "../core-build/core.rs"]
mod core;

/// Every call gives back a word in place of an address.
const READ: (&str, &str) = (
    "(bits: u64, work: *mut u64) -> *const u64",
    "lean_object *(uint64_t, lean_object *)",
);

fn main() -> Result<(), Box<dyn std::error::Error>> {
    core::Core {
        module: "Codes",
        calls: &[
            (
                "lean_gz_codes_build",
                "(literals: u64, distances: u64, work: *mut u64) -> *const u64",
                "lean_object *(uint64_t, uint64_t, lean_object *)",
            ),
            (
                "lean_gz_codes_build_lengths",
                "(work: *mut u64) -> *const u64",
                "lean_object *(lean_object *)",
            ),
            ("lean_gz_codes_read_literal", READ.0, READ.1),
            ("lean_gz_codes_read_distance", READ.0, READ.1),
            ("lean_gz_codes_read_length", READ.0, READ.1),
        ],
    }
    .link()
}
