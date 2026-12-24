-- SPDX-License-Identifier: MIT
import LeanGz.Promises
import LeanGz.Theorems.Capacity
import LeanGz.Theorems.RoundTrip

/-!
# Lean-gz

A gzip and DEFLATE decoder that will be proved correct on every input.

`Spec` says what the formats mean, as definitions that run. `Promises` states every theorem
the project exists to prove: read it first. `Theorems` proves facts about the
specification. `Core`, the code that will run, and `Refinement`, the proofs that it does
what `Spec` says, come with the first core.
-/
