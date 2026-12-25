<!-- SPDX-License-Identifier: MIT -->
# Plan

**Status (25 December 2026, version 0.6.0):** steps 1 to 5 are merged, and step 6, gzip, is in
review. Nothing runs in a product yet.

Steps run in this order, each in its own pull request. A step starts when the one above is
merged. A row uses only rows above it.

## Where things are

| Path | Holds |
|---|---|
| `lean/LeanGz/Spec/` | what the formats mean: definitions that run |
| `lean/LeanGz/Promises.lean` | **start here:** every theorem, as a statement |
| `lean/LeanGz/Theorems/` | proofs about the specification alone |
| `lean/LeanGz/Core/` | the code that runs. `Memory.lean` holds the trusted loads and stores, and the one loop |
| `lean/LeanGz/Refinement/` | proofs that a core does what its specification says. `Calls.lean` takes any decoder from one call to `Decoder.Keeps` |
| `lean/LeanGzAudit/Kept.lean` | the lists of promises that are proved |
| `lean/LeanGzAudit/Audit.lean` | fails the build on another axiom, another import, a file nothing imports, or a promise "kept" by an assumption or a stand-in |
| `lean/LeanGzAudit/Compiled.lean` | fails the build if what a core compiles to allocates, counts references, reads a constant, repeats other than by the one loop, or uses memory that it lent |
| `lean/LeanGzAudit/Consistent.lean` | a proof that no list of promises contradicts itself |
| `lean/LeanGzAudit/Examples.lean` | small runs, checked at build time |
| `lean/Answers.lean` | prints the specification's answers, for `compare_zlib.py` |
| `lean/Vectors.lean` | makes streams, changes streams of real files, and prints the specification's answers for the test program |
| `scripts/compare_zlib.py` | the specification against Python's `zlib` |
| `rust/core-build/` | compiles a core and links it by itself |
| `rust/lean-gz/` | the Rust face of the gzip decoder, which Odo will use |
| `rust/lean-gz-crc32/` | the Rust face of CRC-32, for Odo and lean-boot |
| `rust/lean-gz-inflate/` | the Rust face of the DEFLATE decoder |
| `rust/lean-gz-test/` | the test program: replays the specification's answers and counts instructions |
| `scripts/test_cores.py` | runs it on the host and under QEMU |
| `scripts/inputs.py` | makes the streams that are measured, and those of real files |
| `scripts/kernel.py` | fetches the real `Image.gz` |
| `docs/MEASUREMENTS.md` | the numbers |

## What is promised

| Required | Promise | Proved |
|---|---|---|
| 1. Exact | `Decoder.Keeps.exact` | **now**, for DEFLATE and for gzip |
| 2. In bounds | `Decoder.Keeps.in_bounds`, `changes_are_stores` | the same |
| 3. Frame | `Decoder.Keeps.frame` | the same |
| 4. Bounded work | `Decoder.Keeps.bounded`, `bounded_together` | the same |
| 5. Resumable | `Decoder.Keeps.resumable` | the same |
| 6. CRC | `Crc32.Promise` | **now** |
| 7. The specification means something | `Encoder.Promise` | **now** |
| Not in the brief: each code word reads back as its symbol | `Codes.Promise` | **now** |

`Inflate.Promise` is `Decoder.Keeps` for the specification `inflate`, and `LeanGz.inflate_keeps` proves it
of the code that runs. `Gzip.Promise` is the same list for `gunzip`, kept by `LeanGz.gunzip_keeps`. `Crc32.Promise` is kept by
`LeanGz.crc32_keeps`, and `Codes.Promise` by `LeanGz.codes_keep`.

## Conditions the statements carry

None of the required statements looked false. These are the places where the exact statement
says something the brief did not spell out.

1. **Sizes are below 2^63 bytes.** No Rust slice is longer. A limit is any 64-bit number.
2. **The caller keeps the memory still.** Between the calls for one input, nobody changes the
   input, the output region or the work area. Before the first call they may hold anything.
3. **After a refusal, nothing is said about bytes inside the output region.** Bytes outside
   it are still unchanged.
4. **The work bound is on a call, not on time.** A call that writes few bytes can still read
   much input, because blocks can be empty. So the bound of one call includes the whole
   input. Over all calls together the input is counted once.
5. **Work is counted in rounds of loops.** What one round does is fixed code, so rounds times a
   constant bound the instructions. The constant is measured, not proved.
6. **The last limit matters.** With a limit equal to the capacity, one call always finishes.
7. **`Crc32.Promise` needs prepared tables.** `update` returns no memory, so the tables stay good.

### The numbers in the work bound

`Inflate.budget` and `Gzip.budget` allow `1024 * input + 4 * output + 8192` rounds. Both are
**proved**. The proof for DEFLATE gives each bit of input 128 rounds and each byte of output 2:

- **A dynamic block** pays for itself, and for building the fixed codes' tables again, because it
  overwrites them. The 29 bits before its first code word are worth 3,712 rounds. Reading its lengths,
  258 at least, leaves 6 more rounds for each, or 1,548. The two together cover 19 rounds to clear the
  lengths, 167 for the length code's tables, 2,204 for the block's own tables, and 2,525 for the
  next item.
- **A block with the fixed codes** can be 10 bits long, and building its tables is counted as 2,525 rounds. So
  they are built once and kept until a dynamic block overwrites them.
- **Each output byte** pays for the round that writes it.
- **Gzip** spends the rest. A byte of output pays for the checksum's round over it, and a byte of the header
  for looking for the end of a text and for the header's own checksum. The fixed part has the 256 rounds
  that fill the tables.
- **The fixed part** covers the start of an input, the first tables of the fixed codes, a block that is
  refused before its bits have paid, and up to 7 bits that two calls share.

Lowering a number later makes a promise stronger. Raising one needs the maintainer.

## Step 1. Rules, specification and statements

| Row | Work | Done when |
|---|---|---|
| 1.1 | `CLAUDE.md`, decisions, this plan | the maintainer has reviewed them |
| 1.2 | The specification, compared with zlib | no unexplained difference |
| 1.3 | Every theorem as a statement, a proof that each list can be met, and promise 7 | the audit reports them |
| 1.4 | The audit, the gates, and a planted fault for each | `scripts/check.sh` passes |

## Step 2. Pilot: stored blocks over the caller's memory

It settles how a core changes two memories, before a decoder is written. Lean allocates to
return a pair, so one value has to stand for both.

| Row | Work | Done when |
|---|---|---|
| 2.1 | How a core is built, linked by itself and audited in its compiled form, as Cada does; the Rust workspace and its gates | a planted allocation, constant and free recursion are refused |
| 2.2 | The forms below, each on the same stored-block loop | their instructions and machine code are in `docs/MEASUREMENTS.md` |
| 2.3 | The stored-block decoder in the best form, proved against the specification with the two compressed block types refused | it meets every field of `Decoder.Keeps` for that specification |
| 2.4 | Measured on QEMU's Cortex-A76 beside the same algorithm in safe Rust, with word-sized copies | the maintainer has the numbers. **If no form meets the budget, stop and report** |

**The result: form A,** at 1.00 times the Rust version on 1 MiB and at most 1.03 times on any
input measured. Form B is over the budget. See
[`MEASUREMENTS.md`](../docs/MEASUREMENTS.md) and decision D10.

The forms that were tried:

- **A. One value and a bare address.** One opaque value stands for both memories in the
  model, and is the work area's pointer in C. The output's address goes beside it as a separate
  argument, which the trusted load and store use. It stays in a register, so nothing is
  reloaded.
- **B. A table of pointers.** One opaque value is a C pointer to a small table with a pointer to
  each region. C reloads the pointers after each byte that is stored.
- **C. One region.** The caller supplies the work area directly before the output, so one
  pointer reaches both. Odo would have to give up some guest RAM or copy.

## Step 3. CRC-32

| Row | Work | Done when |
|---|---|---|
| 3.1 | The core, with tables it builds in the caller's memory, several bytes a round | `Crc32.Promise` is kept |
| 3.2 | `lean-gz-crc32`, replay and measurements | lean-boot can use it for partition tables |

**The result:** 4.25 instructions a byte on 1 MiB, 1.03 times the direct Rust version. The tables
take 8 KiB and 52,778 instructions to fill. See [`MEASUREMENTS.md`](../docs/MEASUREMENTS.md) and
decisions D14 and D15.

## Step 4. Code tables

| Row | Work | Done when |
|---|---|---|
| 4.1 | `Codes.Promise` | kept |
| 4.2 | The core that builds a lookup table from code lengths, or refuses them | it refuses what the specification refuses, and a lookup gives what `Code.read` gives, on every input |
| 4.3 | A bound on its rounds | within the numbers above |

**The result:** tables for literals (11 bits) and distances (8 bits), with longer words found from the
order of the words. The memory is 24,320 bytes. On the codes measured, building takes 0.79 times
the instructions of the same algorithm in Rust. The theorems, in
[`Refinement/Codes.lean`](../lean/LeanGz/Refinement/Codes.lean):

- `buildBlock_ends`: the core accepts lengths exactly when `codesOf` does, the tables are then
  right, and it takes at most 3 rounds for each length and 1,244 more.
- `buildLengths_ends`: the same for the code of the code lengths, in at most 167 rounds.
- `read_spec`: a lookup gives what `Code.read` gives, for any bits.

See [`MEASUREMENTS.md`](../docs/MEASUREMENTS.md) and decision D17.

## Step 5. Inflate, then bounded calls

| Row | Work | Done when |
|---|---|---|
| 5.1 | Loads of the output in the memory model, and the proof that they read only bytes that these calls wrote (decision D19) | `in_bounds` holds for a core that copies earlier output |
| 5.2 | One complete call: a 64-bit bit buffer, a table lookup for each symbol, word-sized copies, and the fixed codes' tables kept from one block to the next | the fields of `Decoder.Keeps` hold for one call |
| 5.3 | Bounded calls, with the state in the work area | `Inflate.Promise` is kept |
| 5.4 | `lean-gz-inflate` in place of `lean-gz-codes` and of the pilot, which goes with its specification and promise; replay, mutated files from a fixed seed, and guard bytes around both memories | the host and the emulated target agree with the specification |

**The result:** the whole of `Inflate.Promise`, for one call and for any sequence of calls. On a real
arm64 kernel the core takes 0.81 times the instructions of the direct Rust version, and the budget is
1.25. It works in 24,960 bytes and takes at most 800 bytes of stack on what we measured. See
[`MEASUREMENTS.md`](../docs/MEASUREMENTS.md) and decisions D18 to D20. The proof, in
`lean/LeanGz/Refinement/`, bottom up:

| File | Shows that |
|---|---|
| `Bits.lean` | the bit buffer holds the next bits of the input |
| `Copy.lean` | a copy leaves the bytes that it should, and reads only bytes that are there |
| `Matches.lean`, `Symbols.lean` | the loop over symbols does what `readItems` does, up to the call's limit |
| `Blocks.lean`, `Dynamic.lean` | each kind of header leaves the state that its block starts from |
| `Rounds.lean` | the outer loop reaches the end, a refusal or the limit, and its rounds are paid for |
| `SameCall.lean` | the record of what memory held before a call is never changed |
| `Inflate.lean` | `inflate_keeps`, with `Calls.lean` for many calls |

## Step 6. Gzip

| Row | Work | Done when |
|---|---|---|
| 6.1 | The header, the checksum kept up as bytes come out, the trailer | `Gzip.Promise` is kept |
| 6.2 | `lean-gz` and the same tests; a real arm64 `Image.gz`, fetched by pinned URL and SHA-256 | it unpacks to what gzip gives |

**The result:** the whole of `Gzip.Promise`, for one call and for any sequence of calls. A real arm64
`Image.gz` unpacks to what gzip gives, with 0.85 times the instructions of the direct Rust version. A quarter
of them are the checksum's. The work area is 33,216 bytes, and a call takes at most 896 bytes of stack on
what we measured. See [`MEASUREMENTS.md`](../docs/MEASUREMENTS.md) and decisions D21 to D23. The proof, in
`lean/LeanGz/Refinement/`, bottom up:

| File | Shows that |
|---|---|
| `Lending.lean` | what another core did to a part of the memory is what it did to the whole |
| `Header.lean` | the header is accepted, refused and measured as `headerLength` says |
| `Gzip.lean` | the checksum and the trailer are right after every call, and `gunzip_keeps` |

## Step 7. Measurements as gates, and the hand-back

| Row | Work | Done when |
|---|---|---|
| 7.1 | Instructions for each output byte on a real kernel, stored-only, repetitive and incompressible inputs, and the worst case of the work bound | a CI gate holds the kernel to the maintainer's budget: at most 1.25 times the direct Rust version (decision D16) |
| 7.2 | Whether gzip needs the processor's CRC32 instructions, from the checksum's share, a quarter of a real kernel's instructions in step 6 | the maintainer has decided |
| 7.3 | Hand-back to Odo | the list below is complete |

**The hand-back:** one commit to pin, with the crate names and the Lake library name; the C ABI
and the Rust API; the exact theorem names; the work area's size in bytes and the stack used; the
measurements; and everything trusted or unproved.

## What is trusted

Of the specification and the statements:

- Lean's kernel, and the axioms `propext`, `Classical.choice` and `Quot.sound`.
- **That the specification says what the RFCs mean.** The evidence is review, the round trip
  and the comparison with zlib. The round trip covers stored blocks only, so for compressed
  blocks the evidence is the comparison.

Of the code that runs:

- **The compilers:** Lean's, clang in Lean's toolchain, Rust's, and the linkers.
- **The loads and stores in `lean/LeanGz/Core/Memory.lean`.** Each is one line of C beside a Lean
  definition, and nothing proves that they agree. The evidence is review and the replay. Six of them lend memory to
  another core (decision D21).
- **What an unaligned load assumes:** a little-endian processor and, on AArch64, normal memory with the
  MMU on. Odo must keep to that.
- **The step from a C function to the model's call.** The proofs are about
  `LeanGz.Core.Gzip.call`, `LeanGz.Core.Inflate.call`, `LeanGz.Core.Crc32.prepare` and `LeanGz.Core.Crc32.update`, on Lean
  values. That a pointer to the caller's memory stands for such a value is by the design of `Memory.lean`, and the audit of the compiled form is what holds it.
- **The `unsafe` call in a core's Rust face,** and that the face reads the answer's words rightly.
  The replay tests both.
- **The instruction counts and the stack** are measured on the inputs in
  [`MEASUREMENTS.md`](../docs/MEASUREMENTS.md), not proved.
