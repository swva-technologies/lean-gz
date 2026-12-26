-- SPDX-License-Identifier: MIT

/-!
# More about machine words
-/

namespace LeanGz.Core

/-- `2 ^ k`, as a word. -/
theorem one_shiftLeft {k : UInt64} (h : k.toNat < 64) :
    ((1 : UInt64) <<< k).toNat = 2 ^ k.toNat := by
  rw [UInt64.toNat_shiftLeft, Nat.mod_eq_of_lt h, UInt64.toNat_one, Nat.shiftLeft_eq, Nat.one_mul]
  exact Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) h)

end LeanGz.Core
