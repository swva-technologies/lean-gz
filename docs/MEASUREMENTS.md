<!-- SPDX-License-Identifier: MIT -->
# Measurements

**These are counts of instructions, not times.** QEMU does not model a processor's pipeline or
caches, so nothing here says how long anything takes. `scripts/test_cores.py` prints the
current numbers. It fails if a core differs from its specification, uses too much stack, or is over the
budget on the real kernel (decision D24).

## How they are taken

- **Machine.** QEMU 8.2.2, `virt` board, one Cortex-A76, `-icount shift=0`, MMU on. The
  processor's own event counter counts retired instructions, from just before the first call
  for an input to just after the last. It has 32 bits, and a
  measurement that needs more fails.
- **Raspberry Pi 5.** The same program ran on the `raspi5b` machine of
  [rpi5_machine](https://github.com/swva-technologies/rpi5_machine) at commit `7128b02` (QEMU
  11.1.1). Every count was the same. That machine is emulated too. CI runs `virt` only.
  Set `LEAN_GZ_PI_QEMU` to that QEMU to run both.
- **Core.** Compiled by the clang of Lean 4.37.1 with `-O2 -mgeneral-regs-only
  -munaligned-access -mtune=cortex-a76`.
- **Comparison.** The same algorithm with the same state in safe Rust 1.94.1, in
  the files `written*.rs` of
  `rust/lean-gz-test/src/`.

`aarch64-unknown-none-softfloat` forbids Rust to load eight bytes at an unaligned address, so
there it copies byte by byte. That would flatter the core. **The fair comparison is the column
"Rust, unaligned"**, built with `-C target-feature=-strict-align`, because the core loads
unaligned words too.

## Gzip

| Input | Bytes in | Bytes out | Lean | Rust, unaligned | Lean / Rust | Rust, as the target asks |
|---|---:|---:|---:|---:|---:|---:|
| **an arm64 kernel, `Image.gz`** | 10,674,016 | 29,900,808 | 411,783,350 | 501,620,493 | 0.82 | 793,850,134 |
| the same, 65,536 bytes a call | 10,674,016 | 29,900,808 | 413,000,018 | 502,465,774 | 0.82 | 794,706,831 |
| a small member | 45 | 200 | 23,427 | 27,701 | 0.85 | 29,020 |

- **This is the main case, at 0.82 times the Rust version.** The budget (decision D16) is 1.25, and CI refuses
  more. That is 13.8 instructions for each byte that comes out.
- **The checksum's share is 9.3%:** 38,311,970 instructions. That is this row less the one for the kernel's
  DEFLATE stream below, so it includes the header and the trailer. With the tables of step 6 the share was
  25.4%, and the whole took 500,602,690.
- **With the processor's CRC32 instructions** the whole would take 386,605,850. That was a trial without a proof
  (decision D25).
- **The kernel** is `vmlinuz` of Ubuntu's `linux-image-6.8.0-1004-raspi`, version 6.8.0-1004.4, the one that
  Ubuntu 24.04 was released with for the Raspberry Pi. It is measured as Ubuntu compressed it.
  `scripts/kernel.py` holds its URL and SHA-256 and fetches it, and it is not in the repository.
- **It unpacks to what gzip gives.** The test on the host compares every byte with what zlib makes of it,
  in one call and in calls of 65,536 bytes. That has the SHA-256 of what `gzip -dc` printed.
- **Both give the specification's 22,605 answers** for made-up members, with every optional field and with
  faults in every part, and 39,426 for 2,000 members of real files with up to three changes each.
- **Stack: at most 896 bytes** on these inputs, the Rust face and the function around it included. The
  test's limit is 1,024.
- **Code: 17,488 bytes,** the other two cores included, with no data and no outside symbol.
- **Work area: 25,024 bytes.**

## Inflate

| Input | Bytes in | Bytes out | Lean | Rust, unaligned | Lean / Rust | Rust, as the target asks |
|---|---:|---:|---:|---:|---:|---:|
| **an arm64 kernel, its DEFLATE stream** | 10,673,998 | 29,900,808 | 373,471,380 | 462,374,611 | 0.81 | 689,196,169 |
| 1 MiB of source text | 224,018 | 1,048,576 | 8,147,362 | 10,486,512 | 0.78 | 16,159,645 |
| the same, 4,096 bytes a call | 224,018 | 1,048,576 | 8,216,707 | 10,540,595 | 0.78 | 16,218,651 |
| the same, fixed codes | 254,607 | 1,048,576 | 8,031,071 | 10,336,751 | 0.78 | 15,995,302 |
| 1 MiB of zeros | 1,033 | 1,048,576 | 972,212 | 2,822,032 | 0.34 | 5,602,148 |
| 1 MiB of noise, which zlib stores | 1,048,736 | 1,048,576 | 398,742 | 398,848 | 1.00 | 3,151,804 |
| 1 MiB of noise as literals | 1,105,897 | 1,048,576 | 27,283,629 | 32,530,778 | 0.84 | 49,307,941 |
| stored blocks of 65,535 bytes | 1,048,640 | 1,048,560 | 396,602 | 396,574 | 1.00 | 3,149,150 |
| stored blocks of 1,000 bytes | 1,005,000 | 1,000,000 | 498,906 | 516,654 | 0.97 | 3,166,654 |
| stored blocks of 8 bytes | 1,300,000 | 800,000 | 11,900,906 | 13,800,654 | 0.86 | 18,400,654 |
| 10,000 empty dynamic blocks | 117,500 | 0 | 104,861,250 | 158,840,709 | 0.66 | 164,840,186 |
| the same, each after an empty fixed block | 130,000 | 0 | 300,761,262 | 400,910,712 | 0.75 | 408,300,174 |

- **On the kernel the core takes 0.81 times the instructions of the Rust version.** That is 12.5 for each
  byte that comes out.
- **Zeros are the most repetitive input.** zlib stores noise as it is, so the row after that
  shows noise as literals of the fixed codes.
- **The last two rows are the dearest streams we know for the bound on work.** Each block is the shortest
  dynamic one that we found, 94 bits, and holds nothing. With a block of the fixed codes before
  each, both sets of tables are built every time, at 2,314 instructions for each byte of input.
  A proof bounds the rounds. Nothing proves that no stream takes more instructions.
- **Both give the specification's 24,145 answers** for made-up streams, and those for
  2,000 streams of real files with up to three changes each. That is 40,909 answers.
- **Stack: at most 800 bytes** on these inputs.
- **Code: 14,824 bytes,** with no data and no outside symbol.
- **Work area: 24,960 bytes.**
- **`-mtune=cortex-a76` matters.** Without it clang does not unroll the copy of a stored block. The flag
  changes the choice and order of instructions, and allows none that other AArch64 processors lack.

## CRC-32

The same machine and flags. The Rust version, in `rust/lean-gz-test/src/written_crc32.rs`, has the
same rounds. Both give the specification's 4,992 answers.

| Work | Lean | Rust, unaligned | Lean / Rust | Rust, as the target asks |
|---|---:|---:|---:|---:|
| 1 MiB | 1,345,856 | 1,377,830 | 0.98 | 3,671,598 |
| 16 KiB, the size of a GPT partition array | 23,360 | 23,078 | 1.01 | 58,926 |
| 92 bytes, a GPT header | 2,318 | 1,612 | 1.44 | 1,812 |
| 7 bytes | 273 | 242 | 1.13 | 246 |
| no bytes | 65 | 47 | 1.38 | 51 |

- **On long inputs it takes 1.28 instructions a byte.** With tables it took 4.25.
- **The end of an input goes bit by bit,** 40 to 78 bytes of it, or all of a shorter one. So a short checksum is
  dearer than with tables that are filled already: 457 instructions for 92 bytes. Filling them took 52,778.
- **Stack: 208 bytes,** the Rust face and the function around it included.
- **Code: 1,728 bytes,** with no data and no outside symbol.
- **Work area: none.**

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
