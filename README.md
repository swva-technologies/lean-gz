<!-- SPDX-License-Identifier: MIT -->
# Lean-gz

A gzip and DEFLATE decoder for [Odo](https://github.com/swva-technologies/odo), a virtual
machine monitor for the seLe4n microkernel. Odo uses it to unpack a guest's arm64
`Image.gz`, which that kernel cannot do itself.

The code that runs will be written and proved in Lean 4, compiled to C and linked into Rust
without Lean's runtime. The proofs cover **every** input, and hostile files are the point.
It decodes only: there is no compressor, no zlib or zip container and no file I/O.

| Attribute | Value |
|-----------|-------|
| Version | `0.1.0` |
| Status | step 1 of 7: the formats are specified and every theorem is stated. **There is no decoder to link yet** |
| Proved | the specification gives back what a simple encoder made, in both formats |
| Target | `aarch64-unknown-none-softfloat`, first on a Cortex-A76 |
| Formats | RFC 1951 (DEFLATE), RFC 1952 (gzip), CRC-32 |
| License | MIT |

Lean-gz is unrelated to `lean-zip`.

## Where to start

- [`lean/LeanGz/Promises.lean`](lean/LeanGz/Promises.lean): every theorem the project exists
  to prove, as a statement that can be read without a proof.
  [`Kept.lean`](lean/LeanGzAudit/Kept.lean) lists those that are proved.
- [`lean/LeanGz/Spec/`](lean/LeanGz/Spec/): what the formats mean, as definitions that run.
  [`Inflate.lean`](lean/LeanGz/Spec/Inflate.lean) and
  [`Gzip.lean`](lean/LeanGz/Spec/Gzip.lean) are the two to read.
- [`docs/FORMAT.md`](docs/FORMAT.md): what the RFCs leave open, what is chosen here, and what
  zlib does.
- [`docs/DECISIONS.md`](docs/DECISIONS.md): what was decided, and by whom.
- [`planning/PLAN.md`](planning/PLAN.md): the order of work, the conditions the theorems carry,
  and what is trusted.

## Check it

```sh
scripts/setup_lean.sh   # installs the pinned Lean toolchain
scripts/check.sh        # everything CI runs
```

It needs Git, Python 3.11 or later, `curl`, `zstd` and `shellcheck`.
