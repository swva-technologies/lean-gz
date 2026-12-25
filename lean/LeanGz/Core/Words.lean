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

/-- `2 ^ k`, as a word. -/
theorem one_shiftLeft {k : UInt64} (h : k.toNat < 64) :
    ((1 : UInt64) <<< k).toNat = 2 ^ k.toNat := by
  rw [UInt64.toNat_shiftLeft, Nat.mod_eq_of_lt h, UInt64.toNat_one, Nat.shiftLeft_eq, Nat.one_mul]
  exact Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) h)

/-! ## The other order of 16 bits -/

/-- Changes the places of the bits that `mask` picks and those `by_` above them. -/
@[inline] def swapBits (x mask by_ : UInt64) : UInt64 :=
  ((x >>> by_) &&& mask) ||| ((x &&& mask) <<< by_)

/-- The lowest 16 bits of a word, the first one last. On AArch64 clang makes one instruction of
the four steps. -/
@[inline] def reversed (x : UInt64) : UInt64 :=
  let x := swapBits x 0x5555 1
  let x := swapBits x 0x3333 2
  let x := swapBits x 0x0f0f 4
  swapBits x 0x00ff 8

theorem testBit_swapBits (x mask by_ : UInt64) (h : by_.toNat < 64) (i : Nat) :
    (swapBits x mask by_).toNat.testBit i =
      (x.toNat.testBit (by_.toNat + i) && mask.toNat.testBit i ||
        (decide (i < 64) && (decide (by_.toNat ≤ i) &&
          (x.toNat.testBit (i - by_.toNat) && mask.toNat.testBit (i - by_.toNat))))) := by
  simp only [swapBits, UInt64.toNat_or, UInt64.toNat_and, UInt64.toNat_shiftRight,
    UInt64.toNat_shiftLeft, Nat.mod_eq_of_lt h, Nat.testBit_or, Nat.testBit_and,
    Nat.testBit_shiftRight, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft, ge_iff_le]

theorem testBit_reversed (x : UInt64) (i : Nat) :
    (reversed x).toNat.testBit i = (decide (i < 16) && x.toNat.testBit (15 - i)) := by
  have large : ∀ m k, m < 2 ^ 16 → 16 ≤ k → m.testBit k = false := fun m k hm hk =>
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hm (Nat.pow_le_pow_right (by decide) hk))
  have m1 : ∀ k < 32, Nat.testBit 0x5555 k = decide (k < 16 ∧ k % 2 = 0) := by decide
  have m2 : ∀ k < 32, Nat.testBit 0x3333 k = decide (k < 16 ∧ k / 2 % 2 = 0) := by decide
  have m4 : ∀ k < 32, Nat.testBit 0x0f0f k = decide (k < 16 ∧ k / 4 % 2 = 0) := by decide
  have m8 : ∀ k < 32, Nat.testBit 0x00ff k = decide (k < 16 ∧ k / 8 % 2 = 0) := by decide
  unfold reversed
  simp only [testBit_swapBits _ _ 1 (by decide), testBit_swapBits _ _ 2 (by decide),
    testBit_swapBits _ _ 4 (by decide), testBit_swapBits _ _ 8 (by decide), UInt64.reduceToNat]
  by_cases h : i < 16
  · have := (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨
      i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15)
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl <;> simp [m1, m2, m4, m8]
  · rw [large 255 i (by decide) (by omega)]
    by_cases h' : i < 24
    · have := (by omega : i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23)
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [m1, m2, m4, m8]
    · simp [h, large 255 (i - 8) (by decide) (by omega)]

end LeanGz.Core
