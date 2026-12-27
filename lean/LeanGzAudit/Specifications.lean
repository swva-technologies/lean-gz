-- SPDX-License-Identifier: MIT
import LeanGz.Encoder.Spec
import LeanGzAudit.SpecCopies

/-!
# The specification, for tests that run it

Whatever a test runs of the specification is made here.
-/

open LeanGz

compile_specifications gunzip deflateStored gzipStored Result.upTo Answer.isMore
