-- SPDX-License-Identifier: MIT

/-!
# Facts about machine words that cores share
-/

namespace LeanGz.Core

theorem toNat_pred {x : UInt64} (h : x ≠ 0) : (x - 1).toNat + 1 = x.toNat := by
  have : x.toNat ≠ 0 := fun e => h (UInt64.toNat_inj.mp e)
  have := x.toNat_lt
  simp only [UInt64.toNat_sub, UInt64.toNat_one]
  omega

theorem toNat_add_of_le {x y z : UInt64} (h : x.toNat + y.toNat ≤ z.toNat) :
    (x + y).toNat = x.toNat + y.toNat := by
  have := z.toNat_lt
  rw [UInt64.toNat_add]; exact Nat.mod_eq_of_lt (by omega)

theorem split8 (x : UInt64) : 8 * (x >>> 3).toNat + (x &&& 7).toNat = x.toNat := by
  have h3 : (3 : UInt64).toNat % 64 = 3 := by decide
  have h7 : (x &&& 7).toNat = x.toNat % 8 := by
    rw [UInt64.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod x.toNat 3
  rw [UInt64.toNat_shiftRight, h3, Nat.shiftRight_eq_div_pow, h7]
  omega

/-- The bytes that whole words cover. -/
theorem whole (x : UInt64) : (x - (x &&& 7)).toNat = 8 * (x >>> 3).toNat := by
  have := split8 x
  have h : (x &&& 7).toNat ≤ x.toNat := by omega
  rw [UInt64.toNat_sub_of_le _ _ h]
  omega

end LeanGz.Core
