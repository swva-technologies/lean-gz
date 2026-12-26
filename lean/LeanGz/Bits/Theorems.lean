-- SPDX-License-Identifier: MIT
import LeanGz.Bits.Refinement

/-!
# More about bits

Reading back bits that were put before others.
-/

namespace LeanGz

theorem bitsOf_append (l l' : List UInt8) : bitsOf (l ++ l') = bitsOf l ++ bitsOf l' := by
  simp [bitsOf]

theorem takeNumber_append {n : Nat} (a rest : Bits) (h : a.length = n) :
    takeNumber n (a ++ rest) = .ok (numberOf a, rest) := by
  subst h; simp [takeNumber]

theorem takeBytes_bitsOf (l : List UInt8) (rest : Bits) :
    takeBytes l.length (bitsOf l ++ rest) = .ok (l, rest) := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    simp only [List.length_cons, takeBytes, bitsOf_cons, List.append_assoc, bind, Except.bind,
      takeNumber_append _ _ (length_bitsOfByte b), ih, numberOf_bitsOfByte, pure, Except.pure,
      UInt8.ofNat_toNat]

theorem numberOf_lt (bits : Bits) : numberOf bits < 2 ^ bits.length := by
  induction bits with
  | nil => exact Nat.one_pos
  | cons b bits ih =>
    rw [numberOf, List.length_cons, Nat.pow_succ']
    cases b <;> simp <;> omega

end LeanGz
