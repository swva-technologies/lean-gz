-- SPDX-License-Identifier: MIT
import LeanGz.Promises
import LeanGz.Theorems.Capacity
import LeanGz.Refinement.Codes
import LeanGz.Refinement.Crc32
import LeanGz.Refinement.Stored
import LeanGz.Theorems.RoundTrip

/-!
# Lean-gz

A gzip and DEFLATE decoder that will be proved correct on every input.

`Spec` says what the formats mean, as definitions that run. `Promises` states every theorem
the project exists to prove: read it first. `Theorems` proves facts about the
specification. `Core` is the code that runs, and `Refinement` proves that it does what `Spec`
says. So far that is CRC-32, the code tables, and the pilot, which decodes stored blocks.
-/
