-- SPDX-License-Identifier: MIT
import LeanGz.Inflate.Refinement.Blocks
import LeanGz.Inflate.Refinement.Buffer
import LeanGz.Inflate.Refinement.Dynamic
import LeanGz.Inflate.Refinement.Keeps
import LeanGz.Inflate.Refinement.Matches
import LeanGz.Inflate.Refinement.Rounds
import LeanGz.Inflate.Refinement.SameCall
import LeanGz.Inflate.Refinement.State
import LeanGz.Inflate.Refinement.Steps
import LeanGz.Inflate.Refinement.Symbols

/-!
# The DEFLATE decoder does what its specification says

`Keeps` has the theorem, `inflate_keeps`. `Steps` is about the specification alone, and the other parts are
about the code: `Buffer` the bits that it holds, `State` what its memory stands for, `Matches` and `Symbols` the
symbols of a block, `Blocks` and `Dynamic` the headers, `Rounds` the outer loop, and `SameCall` the record of
what memory held before a call.
-/
