-- SPDX-License-Identifier: MIT
import LeanGz.Codes.Theorems
import LeanGz.Encoder.Theorems
import LeanGz.Gzip.Refinement

/-!
# Lean-gz

A gzip and DEFLATE decoder, proved correct on every input.

Each directory here is a unit: one thing that is specified, or a proof about several. `Spec` says what it
means and what is promised of it, `Impl` is the code that runs, `Refinement` proves that the code does what
`Spec` says, and `Theorems` holds what else is proved. `LeanGzAudit.Layout` checks who may import whom.

**How to read the promises.** They are the definitions in `Spec` files whose names end in `Promise`: those of
`Gzip`, `Inflate`, `Crc32`, `Codes` and `Encoder`. Each can be checked without reading a proof. Gzip and
inflate share one list, `Decoder.Keeps`. The statements take the core as a parameter, and compare it with
the specification: `gunzip`, `inflate` and `crc32`. Everything is in plain numbers, offsets and lengths, which
are unbounded here. A core works on machine words, and proving that its words mean these numbers is part of
`exact`. `LeanGzAudit.Kept` lists the promises that are proved.

**Rules for changing them.** A promise changes only in a pull request that says so. One that turns out false or
too strong is reported to the maintainer, never weakened quietly. `LeanGzAudit.Consistent` proves that none
contradicts itself: a stand-in that is not a core meets each list.
-/
