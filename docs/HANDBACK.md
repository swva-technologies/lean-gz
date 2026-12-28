<!-- SPDX-License-Identifier: MIT -->
# What Odo gets

Everything that Odo needs to use Lean-gz: what to pin, what to call, what is proved and what is not.

## Pin one commit

Odo pins the commit that merged step 7 of the plan, version 0.7.0: `e53c6394cfa57f515b3234de3e56d9bb303a5332`.
The code that runs is the same since then, so there is no hurry to move. To move, pin the commit that merged step 8,
version 0.10.0, and make the changes [below](#what-changes-from-version-070). Use the same commit in Cargo and in Lake.

| For | Name |
|---|---|
| Cargo, the loader | crate `lean-gz` |
| Cargo, a checksum alone (lean-boot) | crate `lean-gz-crc32` |
| Cargo, a DEFLATE stream without gzip | crate `lean-gz-inflate` |
| Lake | package and library `LeanGz`, imported with `import LeanGz` |

```toml
# Cargo.toml
lean-gz = { git = "https://github.com/swva-technologies/lean-gz", rev = "<commit>" }
```

```toml
# lakefile.toml
[[require]]
name = "LeanGz"
git = "https://github.com/swva-technologies/lean-gz"
rev = "<commit>"
```

- The crates use nothing from outside and do not use each other.
- Their build scripts run Lake, which checks the proofs and then compiles the cores. So a build needs Lean
  4.37.1 on `PATH`, and the first one takes minutes.
- **Whatever imports the theorems needs Lean 4.37.1 too.** Odo, seLe4n and Cada use it since 25 December 2026. Lean does not load the compiled files of another version, and these proofs do not build with 4.28.0.
- We built a small loader for `aarch64-unknown-none-softfloat` and a Lean package that uses
  `gunzip_keeps`, each with such a pin and outside this repository.
- Odo's `scripts/check_dependency_policy.py` lists what may be used, so it needs an entry for Lean-gz.

## What changes from version 0.7.0

The Rust crates, the C functions, the code that runs, and the name and statement of every theorem are the same.
The Lean files have moved, and the specification is `noncomputable` now, so that nothing can link it in place of
the proved code (decisions [D27 and D28](DECISIONS.md#d27-one-directory-for-each-thing-that-is-specified)).
In Odo, as of its version 0.2.7:

| Odo's file | Change |
|---|---|
| `Odo/KernelLoad/Spec.lean` | import `LeanGz.Gzip.Spec`, not `LeanGz.Spec.Gzip`. Mark `wordAt`, `headerOf`, `peek`, `unpack`, `placeFor`, `early`, `settle` and `load` `noncomputable` |
| `Odo/KernelLoad/Refinement.lean` | import `LeanGz.Gzip.Refinement`, not `LeanGz.Refinement.Gzip` |
| `Odo/KernelLoad/Theorems.lean` | import `LeanGz.Bits.Theorems` too, for `numberOf_lt` |
| `tests/WholeKernelLoadVectors.lean` | import `LeanGz.Encoder.Spec`, not `LeanGz.Spec.Encode`, and `LeanGzAudit.SpecCopies`. After the `open` line, add the command below, which compiles the specification for that test alone |
| `tests/ModuleAudit.lean` | a specification may import a module of `LeanGz` whose name ends in `.Spec`, not one that starts with `LeanGz.Spec` |
| `scripts/test_gates.py` | the round-trip theorem is in `lean/LeanGz/Encoder/Theorems.lean`, and the planted import is `LeanGz.Gzip.Impl` |
| `docs/DEVELOPMENT.md`, `tests/TheoremSurface.lean` | the text that names `Promises.lean`, which is gone: promises are in the `Spec.lean` files |

```lean
compile_specifications LeanGz.gunzip LeanGz.gzipStored LeanGz.numberOf
  wordAt headerOf peek unpack placeFor early settle load
```

We made the changes to the first four files in a copy of Odo. Its proofs about loading a kernel build, and its
vectors are the same bytes as before. The others are read from Odo's code and not tried.

## The Rust API

```rust
// lean-gz. lean-gz-inflate has the same names, without the refusals of gzip's own.
pub const WORK_WORDS: usize = 3128;
pub enum Answer { Done { consumed: u64, written: u64 }, More { written: u64 }, Refused(Refusal) }
pub enum Refusal {
    Truncated, BadHeader, BadBlockType, BadStoredLength, BadCodeLengths,
    BadSymbol, DistanceTooFar, OutputFull, WrongChecksum, WrongLength,
}
impl<'a> Decoder<'a> {
    pub fn new(input: &'a [u8], output: &'a mut [u8], work: &'a mut [u64; WORK_WORDS]) -> Self;
    pub fn decode(&mut self, limit: u64) -> Answer;
}

// lean-gz-crc32
pub fn checksum(bytes: &[u8]) -> u32;
pub fn update(crc: u32, more: &[u8]) -> u32;
```

- `decode(limit)` writes at most `limit` more bytes. `decode(u64::MAX)` is one complete call.
- **Only `Done` says that the bytes are right.** After `More` they are not checked yet. After `Refused`
  the output means nothing.
- `Done` says how much input the member took. To refuse bytes after it, compare `consumed` with the
  length of the input.
- `written` is counted from the first call. It is the exact length, never the one that the file states.
- The checksum shows damage, not intent. Checking the file against the manifest stays Odo's.

## The C ABI

```c
uint64_t *lean_gz_gunzip(uint64_t input_length, uint64_t capacity, uint64_t first, uint64_t limit,
                         const uint8_t *input, uint8_t *output, uint64_t *work);
uint64_t *lean_gz_inflate(/* the same */);
/* The last argument is not used. */
uint64_t lean_gz_crc32_update(uint64_t length, uint64_t crc, const uint8_t *input, const uint64_t *unused);
```

`first` is 1 for the first call for an input and 0 for each one after `More`. The call gives back `work`,
where it leaves its answer:

| Word of `work` | For `gunzip` | For `inflate` |
|---|---:|---:|
| the status | 3120 | 3104 |
| the bytes of input used, if done | 3121 | 3105 |
| the bytes of output written, if done or more | 3122 | 3106 |

The status is 0 for done, 1 for more, and else a refusal: 2 truncated, 3 bad header, 4 bad block type, 5 bad
stored length, 6 bad code lengths, 7 bad symbol, 8 distance too far, 9 output full, 10 wrong checksum, 11
wrong length. The Rust crates are the supported way in.

## Memory and stack

| Crate | Work area | Stack, the most measured | Code |
|---|---:|---:|---:|
| `lean-gz` | 25,024 bytes | 640 bytes | 17,024 bytes |
| `lean-gz-inflate` | 24,960 bytes | 544 bytes | 14,812 bytes |
| `lean-gz-crc32` | none | 112 bytes | 1,292 bytes |

- The work area is an array of `u64` and may hold anything before the first call.
- **The stack is measured and not proved.** The test refuses more than 1,024 bytes. Leave room above that.
- Nothing allocates, so Lean-gz does not use Cada. Odo may take the work area from a Cada heap, since a kernel is
  unpacked at setup, and give it back afterwards.

## The theorems

`import LeanGz` gives them all. They rest on `propext`, `Classical.choice` and `Quot.sound` only.

| Theorem | Says |
|---|---|
| `LeanGz.gunzip_keeps : Gzip.Promise gunzipDecoder` | the gzip decoder that runs keeps its promises |
| `LeanGz.inflate_keeps : Inflate.Promise inflateDecoder` | the DEFLATE decoder does |
| `LeanGz.crc32_keeps : Crc32.Promise crc32Checksum` | the checksum does |
| `LeanGz.inflate_deflateStored`, `LeanGz.gunzip_gzipStored` | the specification gives back what a simple encoder made |
| `LeanGz.codes_keep : Codes.Promise` | each code word reads back as its symbol |

`Gzip.Promise` and `Inflate.Promise` are `Decoder.Keeps`, and its fields are what Odo applies:

| Field | For Odo |
|---|---|
| `exact` | what is in guest memory is the decoding of the measured file |
| `in_bounds`, `changes_are_stores` | loading touches only that guest's memory and the work area |
| `frame` | guest memory past the kernel stays as it was |
| `bounded`, `bounded_together` | at most `1024 * input + 4 * output + 8192` rounds of loops, the last number for each call |
| `resumable` | stopping between calls changes nothing |

The `Spec.lean` files of [`Decoder`](../lean/LeanGz/Decoder/Spec.lean), [`Gzip`](../lean/LeanGz/Gzip/Spec.lean),
[`Inflate`](../lean/LeanGz/Inflate/Spec.lean), [`Crc32`](../lean/LeanGz/Crc32/Spec.lean),
[`Codes`](../lean/LeanGz/Codes/Spec.lean) and [`Encoder`](../lean/LeanGz/Encoder/Spec.lean) have the statements, in plain numbers. The specification is
`LeanGz.gunzip : (capacity : Nat) → List UInt8 → Result`. The conditions that the statements carry are
in the [plan](../planning/PLAN.md#conditions-the-statements-carry).

## What the caller must do

- Give memory that is normal, with the MMU on. The cores load and store eight bytes at any address.
- Run on a little-endian AArch64 processor. The core uses no optional instruction.
- Keep the input, the output and the work area unchanged from the first call to the last. The Rust API makes
  sure of that inside Rust. A guest that runs already, or a device, could still change them.
- Check the kernel's own header. Lean-gz does not look at what it unpacks.

## The measurements

**These are counts of instructions under QEMU, not times.** On a real 10.7 MB `Image.gz` that unpacks to
29.9 MB, the decoder takes 408,565,285 instructions, 13.7 for each byte that comes out. That is 0.81 times
the same algorithm written directly in Rust. The budget is 1.25 times, and CI refuses more
([D24](DECISIONS.md#d24-the-gate-on-speed)). [`MEASUREMENTS.md`](MEASUREMENTS.md) has the rest.

## What is trusted or not proved

Of the specification and the statements:

- Lean's kernel, and the axioms `propext`, `Classical.choice` and `Quot.sound`.
- **That the specification says what the RFCs mean.** The evidence is review, the round trip
  and the comparison with zlib. The round trip covers stored blocks only, so for compressed
  blocks the evidence is the comparison.

Of the code that runs:

- **The compilers:** Lean's, clang in Lean's toolchain, Rust's, and the linkers.
- **The loads and stores in [`Memory/Impl.lean`](../lean/LeanGz/Memory/Impl.lean).** Each is one line of C
  beside a Lean definition, and nothing proves that they agree. The evidence is review, the replay, and a gate that
  compiles each one alone and compares it with the instructions that it must be (decision D29). That list is
  written by hand. There are 12 texts: nine loads and stores, and three that do nothing when they run (decision D31).
- **That a memory, an input and an output are addresses when they run.** Lean's compiler drops the rest (decisions D30
  and D31). It is part of trusting that compiler. The audit of the compiled form refuses a core that allocates, and one that makes a
  memory of its own.
- **What an unaligned load assumes:** a little-endian processor and, on AArch64, normal memory with the
  MMU on.
- **The step from a C function to the model's call.** The proofs are about `LeanGz.Core.Gzip.call`,
  `LeanGz.Core.Inflate.call` and `LeanGz.Core.Crc32.update`, on Lean values. That a pointer to the caller's
  memory stands for such a value is by the design of `Memory/Impl.lean`, and the audit of the compiled form is
  what holds it. In C an address is a `uint64_t`, and Rust passes a pointer. On AArch64 and x86-64 both go in the
  same register.
- **The `unsafe` call in a core's Rust face,** and that the face reads the answer's words rightly.
  The replay tests both.
- **The instruction counts and the stack** are measured on the inputs in
  [`MEASUREMENTS.md`](MEASUREMENTS.md), not proved. The proof bounds rounds of loops. What a round costs is
  fixed code.
- **It has not run on a real board.** The tests run on an emulated Cortex-A76.
