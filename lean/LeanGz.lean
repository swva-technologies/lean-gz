-- SPDX-License-Identifier: MIT
import LeanGz.Codes.Theorems
import LeanGz.Promises
import LeanGz.Theorems.Capacity
import LeanGz.Refinement.Gzip
import LeanGz.Refinement.Inflate
import LeanGz.Theorems.RoundTrip

/-!
# Lean-gz

A gzip and DEFLATE decoder, proved correct on every input.

Each directory here is a unit: one thing that is specified, or a proof about several. `Spec` says what it
means and what is promised of it, `Impl` is the code that runs, `Refinement` proves that the code does what
`Spec` says, and `Theorems` holds what else is proved. `LeanGzAudit.Layout` checks who may import whom.

`Core`, `Refinement`, `Spec`, `Theorems` and `Promises` hold what has not moved into a unit yet. `Promises` and
the `Spec` files state every theorem the project exists to prove: read them first.
-/
