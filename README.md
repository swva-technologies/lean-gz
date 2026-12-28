<!-- SPDX-License-Identifier: MIT -->
# Lean-gz

A gzip and DEFLATE decoder for [Odo](https://github.com/swva-technologies/odo), a virtual
machine monitor for the seLe4n microkernel. Odo uses it to unpack a guest's arm64
`Image.gz`, which that kernel cannot do itself.

The code that runs is written and proved in Lean 4, compiled to C and linked into Rust
without Lean's runtime. The proofs cover **every** input, and hostile files are the point.
It decodes only: there is no compressor, no zlib or zip container and no file I/O.

| Attribute | Value |
|-----------|-------|
| Version | `0.12.0` |
| Status | the decoder is whole and ready for Odo. It unpacks a real arm64 `Image.gz`, and CI holds its speed to a budget |
| Proved | CRC-32 equals its bit-by-bit definition; the DEFLATE decoder and the gzip decoder answer what the specification says on every input, in one call or in many that each write a bounded number of bytes; all three stay inside their memory, in bounded work; the specification gives back what a simple encoder made, in both formats |
| Target | `aarch64-unknown-none-softfloat`, first on a Cortex-A76 |
| Formats | RFC 1951 (DEFLATE), RFC 1952 (gzip), CRC-32 |
| License | MIT |

Lean-gz is unrelated to `lean-zip`.

## Where to start

- [`Decoder/Spec.lean`](lean/LeanGz/Decoder/Spec.lean): what a decoder promises, as statements that can be
  read without a proof. The other promises are at the end of the `Spec.lean` of
  [`Gzip`](lean/LeanGz/Gzip/Spec.lean), [`Inflate`](lean/LeanGz/Inflate/Spec.lean),
  [`Crc32`](lean/LeanGz/Crc32/Spec.lean), [`Codes`](lean/LeanGz/Codes/Spec.lean) and
  [`Encoder`](lean/LeanGz/Encoder/Spec.lean).
  [`Kept.lean`](lean/LeanGzAudit/Kept.lean) lists those that are proved.
- The same files of `Inflate` and `Gzip` say what the formats mean, as plain definitions.
- [`LeanGz.lean`](lean/LeanGz.lean): how the Lean files are laid out, and how to read and change a promise.
- [`docs/HANDBACK.md`](docs/HANDBACK.md): **how to use it,** what to pin, and what is trusted.
- [`docs/FORMAT.md`](docs/FORMAT.md): what the RFCs leave open, what is chosen here, and what
  zlib does.
- [`docs/MEASUREMENTS.md`](docs/MEASUREMENTS.md): how many instructions the linked code takes, beside
  the same algorithm in Rust.
- [`docs/DECISIONS.md`](docs/DECISIONS.md): what was decided, and by whom.
- [`planning/PLAN.md`](planning/PLAN.md): the order of work, and the conditions the theorems
  carry.

## Check it

```sh
scripts/setup_lean.sh   # installs the pinned Lean toolchain
scripts/check.sh        # everything CI runs
```

It needs Git, Python 3.11 or later, `curl`, `zstd`, `shellcheck`, `rustup` and
`qemu-system-aarch64`.
