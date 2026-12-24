<!-- SPDX-License-Identifier: MIT -->
# Measurements

**These are counts of instructions, not times.** QEMU does not model a processor's pipeline or
caches, so nothing here says how long anything takes. `scripts/test_cores.py` prints the
current numbers, and fails if a core differs from its specification or uses too much stack.

## How they are taken

- **Machine.** QEMU 8.2.2, `virt` board, one Cortex-A76, `-icount shift=0`, MMU on. The
  processor's own event counter counts retired instructions, from just before the first call
  for an input to just after the last.
- **Raspberry Pi 5.** The same program ran on the `raspi5b` machine of
  [rpi5_machine](https://github.com/swva-technologies/rpi5_machine) at commit `7128b02` (QEMU
  11.1.1). Every count was the same. That machine is emulated too. CI runs `virt` only.
  Set `LEAN_GZ_PI_QEMU` to that QEMU to run both.
- **Core.** Compiled by the clang of Lean 4.28.0 with `-O2 -mgeneral-regs-only
  -munaligned-access -mtune=cortex-a76`.
- **Comparison.** The same algorithm with the same state in safe Rust 1.94.1, in
  `rust/lean-gz-test/src/written.rs`. Both give the specification's 11,010 answers.

`aarch64-unknown-none-softfloat` forbids Rust to load eight bytes at an unaligned address, so
there it copies byte by byte. That would flatter the core. **The fair comparison is the column
"Rust, unaligned"**, built with `-C target-feature=-strict-align`, because the core loads
unaligned words too.

## The stored-block pilot

| Input | Bytes in | Bytes out | Lean | Rust, unaligned | Lean / Rust | Rust, as the target asks |
|---|---:|---:|---:|---:|---:|---:|
| 1 MiB in blocks of 65,535 bytes | 1,048,640 | 1,048,560 | 394,750 | 394,859 | 1.00 | 3,147,220 |
| the same, 4,096 bytes a call | 1,048,640 | 1,048,560 | 429,861 | 417,308 | 1.03 | 3,173,404 |
| blocks of 1,000 bytes | 1,005,000 | 1,000,000 | 426,126 | 443,091 | 0.96 | 3,079,100 |
| blocks of 64 bytes | 690,000 | 640,000 | 710,126 | 850,091 | 0.84 | 2,630,100 |
| blocks of 8 bytes | 1,300,000 | 800,000 | 5,200,126 | 6,700,091 | 0.78 | 9,300,100 |
| blocks of 7 bytes | 1,200,000 | 700,000 | 7,000,126 | 8,500,091 | 0.82 | 8,900,100 |
| empty blocks | 500,000 | 0 | 3,600,126 | 5,300,091 | 0.68 | 5,700,100 |

- **The main case is 0.38 instructions a byte.** The budget (decision D16) is 1.25 times the Rust
  version. The worst case here is 1.03 times.
- **Rust's library copy is slower here:** 2,590,135 instructions in the first case, because the
  library's routine is built for this target, and makes only aligned loads.
- **Stack: 376 bytes,** the Rust face and the function around it included. The test's limit is 512.
- **Code: 1,076 bytes,** with no data and no outside symbol.
- **`-mtune=cortex-a76` matters.** Without it clang does not unroll the copy, and the first case
  took 525,431 instructions, 1.33 times Rust. The flag changes the choice and order of
  instructions, and allows none that other AArch64 processors lack.

These numbers are about copying. They do not predict the table lookups of a compressed block.

## CRC-32

The same machine and flags. The Rust version, in `rust/lean-gz-test/src/written_crc32.rs`, has the
same tables and the same round. Both give the specification's 4,992 answers.

| Work | Lean | Rust, unaligned | Lean / Rust | Rust, as the target asks |
|---|---:|---:|---:|---:|
| filling the tables, once | 52,778 | 57,117 | 0.92 | 57,117 |
| 1 MiB | 4,456,496 | 4,325,404 | 1.03 | 6,684,700 |
| 16 KiB, the size of a GPT partition array | 69,680 | 67,612 | 1.03 | 104,476 |
| 92 bytes, a GPT header | 457 | 424 | 1.08 | 622 |
| 7 bytes | 101 | 77 | 1.31 | 77 |
| no bytes | 42 | 22 | 1.91 | 22 |

- **A round is 34 instructions for eight bytes,** 4.25 a byte. In Rust it is 33.
- **The fixed cost of a call is 20 instructions more than Rust's.** That shows only on inputs of a few
  bytes.
- **Stack: 128 bytes,** the Rust face and the function around it included. Filling takes 64.
- **Code: 1,216 bytes,** with no data and no outside symbol.
- **What would be lower.** We compiled two other loops and read their machine code, without
  running them. If the compiler could not see that the tables are side by side, it would use 28
  instructions a round, but hiding that takes a trusted line of assembly. A loop of the
  processor's CRC32 instructions takes about 0.34 a byte (decision D14).

## Code tables

The same machine and flags. The Rust version, in `rust/lean-gz-test/src/written_codes.rs`, has the same
tables and the same steps. Both give the specification's 7,372 answers.

| Work | Lean | Rust, unaligned | Lean / Rust | Rust, as the target asks |
|---|---:|---:|---:|---:|
| the tables of a code for code lengths | 1,303 | 2,151 | 0.61 | 2,205 |
| the tables of the fixed codes | 18,619 | 23,532 | 0.79 | 23,640 |
| the tables of codes with words of 3 to 15 bits | 18,033 | 22,913 | 0.79 | 23,021 |
| 1,024 literals with words of at most 11 bits | 40,978 | 27,669 | 1.48 | 27,669 |
| 1,024 literals with longer words | 67,602 | 57,365 | 1.18 | 57,365 |
| 1,024 distances | 37,906 | 25,621 | 1.48 | 25,621 |

- **A short lookup is over the budget of decision D16 when it is a call of its own,** at 1.48 times.
  The budget is for the whole decoder, where a lookup is no call. The 13 instructions more are the second
  call: the Rust face calls the core, while the Rust version is one function. In the machine code,
  the core finds a short word in four instructions and the return, and the Rust version in three.
  Step 5 has to show the ratio without the calls.
- **Stack: 240 bytes** to build, 112 to look up, the Rust face and the function around it included.
- **Code: 1,936 bytes,** with no data and no outside symbol.
- **Work area: 24,320 bytes** for both codes and their lengths.

## Three ways to hold two memories

The same decoder in the three forms of the plan, with the same flags. Forms B and C were built
for this comparison only and are not in the repository.

| Input | A: address beside | B: table of pointers | C: one region |
|---|---:|---:|---:|
| 1 MiB in blocks of 65,535 bytes | 394,750 | 624,242 | 361,999 |
| the same, 4,096 bytes a call | 429,861 | 686,553 | 428,085 |
| blocks of 1,000 bytes | 426,126 | 647,114 | 395,127 |
| blocks of 64 bytes | 710,126 | 850,114 | 690,127 |
| blocks of 8 bytes | 5,200,126 | 5,600,114 | 5,200,127 |
| blocks of 7 bytes | 7,000,126 | 7,900,114 | 7,000,127 |
| empty blocks | 3,600,126 | 3,600,114 | 3,600,127 |

- **A is chosen** (decision D10). It keeps both addresses in registers and never reloads one.
- **B misses the budget,** at 1.58 times Rust in the first case. C must reload both pointers
  after a store, since the store could have changed them.
- **C saves at most 8%,** and would make Odo give up guest RAM beside the output, or copy.

We also read the machine code of a loop shaped like inflate's: look up a table in the work
area, store a byte. It is about 5.5 instructions a byte in A and 8 in B. A copy of earlier
output, eight bytes at a time, is about 3 a word in A and 6 in B. No proof stands behind those loops.
