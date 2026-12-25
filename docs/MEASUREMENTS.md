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
  `rust/lean-gz-test/src/written.rs`.

`aarch64-unknown-none-softfloat` forbids Rust to load eight bytes at an unaligned address, so
there it copies byte by byte. That would flatter the core. **The fair comparison is the column
"Rust, unaligned"**, built with `-C target-feature=-strict-align`, because the core loads
unaligned words too.

## Inflate

| Input | Bytes in | Bytes out | Lean | Rust, unaligned | Lean / Rust | Rust, as the target asks |
|---|---:|---:|---:|---:|---:|---:|
| **an arm64 kernel** | 17,711,309 | 51,220,416 | 619,338,026 | 768,483,480 | 0.81 | 1,147,666,176 |
| 1 MiB of source text | 224,018 | 1,048,576 | 8,147,360 | 10,486,512 | 0.78 | 16,159,645 |
| the same, 4,096 bytes a call | 224,018 | 1,048,576 | 8,216,195 | 10,540,595 | 0.78 | 16,218,651 |
| the same, fixed codes | 254,607 | 1,048,576 | 8,031,069 | 10,336,751 | 0.78 | 15,995,302 |
| 1 MiB of zeros | 1,033 | 1,048,576 | 972,210 | 2,822,032 | 0.34 | 5,602,148 |
| 1 MiB of noise, which zlib stores | 1,048,736 | 1,048,576 | 398,740 | 398,848 | 1.00 | 3,151,804 |
| 1 MiB of noise as literals | 1,105,897 | 1,048,576 | 27,283,627 | 32,530,778 | 0.84 | 49,307,941 |
| stored blocks of 65,535 bytes | 1,048,640 | 1,048,560 | 396,600 | 396,574 | 1.00 | 3,149,150 |
| stored blocks of 1,000 bytes | 1,005,000 | 1,000,000 | 498,904 | 516,654 | 0.97 | 3,166,654 |
| stored blocks of 8 bytes | 1,300,000 | 800,000 | 11,900,904 | 13,800,654 | 0.86 | 18,400,654 |
| 10,000 empty dynamic blocks | 117,500 | 0 | 104,861,248 | 158,840,709 | 0.66 | 164,840,186 |
| the same, each after an empty fixed block | 130,000 | 0 | 300,761,260 | 400,910,712 | 0.75 | 408,300,174 |

- **The main case is the kernel, at 0.81 times the Rust version.** The budget (decision D16) is 1.25.
  That is 12.1 instructions for each byte that comes out.
- **The kernel** is `vmlinuz` of Debian's `linux-binary-7.3.11+deb14-arm64`, version 7.3.11-1, compressed
  again by zlib at level 9. Its SHA-256 is
  `adb4a43388dd7422e2b58af272ec1ac66dc2bcb5c7584cfbb5d7cb53db1e405c`.
  It is not in the repository, so `LEAN_GZ_KERNEL` has to name it, and CI measures without it until
  step 6.
- **Zeros are the most repetitive input.** zlib stores noise as it is, so the row after that
  shows noise as literals of the fixed codes.
- **The last two rows are the dearest streams we know for the bound on work.** Each block is the shortest
  dynamic one that we found, 94 bits, and holds nothing. With a block of the fixed codes before
  each, both sets of tables are built every time, at 2,314 instructions for each byte of input.
  A proof bounds the rounds. Nothing proves that no stream takes more instructions.
- **Both give the specification's 24,145 answers** for made-up streams, and those for
  2,000 streams of real files with up to three changes each. That was 39,824 answers with the kernel
  among the files.
- **Stack: at most 800 bytes** on these inputs, the Rust face and the function around it included. The
  test's limit is 1,024.
- **Code: 14,824 bytes,** with no data and no outside symbol.
- **Work area: 24,960 bytes.**
- **`-mtune=cortex-a76` matters.** Without it clang does not unroll the copy of a stored block. The flag
  changes the choice and order of instructions, and allows none that other AArch64 processors lack.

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

## Code tables on their own

Measured in step 4, before inflate, when a build and a lookup were calls of their own. The decoder
has the same tables, and lookups are part of its loop.

| Work | Lean | Rust, unaligned | Lean / Rust |
|---|---:|---:|---:|
| the tables of a code for code lengths | 1,303 | 2,151 | 0.61 |
| the tables of the fixed codes | 18,619 | 23,532 | 0.79 |
| the tables of codes with words of 3 to 15 bits | 18,033 | 22,913 | 0.79 |

## Three ways to hold two memories

Measured in step 2 on the pilot, which decoded stored blocks only and is gone (commit `750d1a1` has
it). It had the three forms of the plan, with the same flags.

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
