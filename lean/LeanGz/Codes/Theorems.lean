-- SPDX-License-Identifier: MIT
import LeanGz.Codes.Refinement.Unambiguous

/-!
# Codes are unambiguous
-/

namespace LeanGz

/-- Each symbol's word reads back as that symbol. -/
theorem codes_keep : Codes.Promise := fun _ _ rest hl hu h =>
  Code.read_word (codeOf_free hl hu) (mem_codeOf.mpr ⟨h, rfl⟩) (wordOf_ne_nil h) rest

end LeanGz
