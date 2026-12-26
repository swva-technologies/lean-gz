-- SPDX-License-Identifier: MIT
import LeanGz.Bits.Spec

/-!
# Bits by their place

The specification reads bits off the front of a list. A core finds them by their place in a word. Here
is what the one says of the other.
-/

namespace LeanGz

/-! ## Bits as a number, highest first -/

/-- The first `n` of some bits as a number, the first one highest. -/
noncomputable def high (bit : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n + 1 => 2 * high bit n + (bit n).toNat

theorem high_lt (bit : Nat → Bool) (n : Nat) : high bit n < 2 ^ n := by
  induction n with
  | zero => exact Nat.one_pos
  | succ n ih => have := (bit n).toNat_le; rw [high, Nat.pow_succ]; omega

theorem testBit_high (bit : Nat → Bool) (n i : Nat) :
    (high bit n).testBit i = (decide (i < n) && bit (n - 1 - i)) := by
  induction n generalizing i with
  | zero => simp [high]
  | succ n ih =>
    have := (bit n).toNat_le
    cases i with
    | zero =>
      rw [high, Nat.testBit_zero, Nat.mul_add_mod]
      simp only [Nat.zero_lt_succ, decide_true, Bool.true_and, Nat.add_sub_cancel, Nat.sub_zero]
      cases bit n <;> rfl
    | succ i =>
      rw [high, Nat.testBit_succ, show (2 * high bit n + (bit n).toNat) / 2 = high bit n by omega, ih]
      simp only [Nat.add_lt_add_iff_right, Nat.add_sub_cancel, show n - 1 - i = n - (i + 1) by omega]

/-- Fewer bits are the higher part. -/
theorem high_div (bit : Nat → Bool) {n m : Nat} (h : n ≤ m) :
    high bit m / 2 ^ (m - n) = high bit n := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_div_two_pow, testBit_high, testBit_high]
  by_cases hi : i < n
  · rw [decide_eq_true hi, decide_eq_true (by omega), show m - 1 - (i + (m - n)) = n - 1 - i by omega]
  · rw [decide_eq_false hi, decide_eq_false (by omega)]; rfl

theorem high_congr {f g : Nat → Bool} {n : Nat} (h : ∀ i, i < n → f i = g i) :
    high f n = high g n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [high, high, ih fun i hi => h i (by omega), h n (by omega)]

/-- Some bits, and zeros after them. -/
noncomputable def padded (bits : Bits) (i : Nat) : Bool := bits.getD i false

/-! ## Bits and bytes -/

theorem length_bitsOfByte (b : UInt8) : (bitsOfByte b).length = 8 := by simp [bitsOfByte]

theorem bitsOf_cons (b : UInt8) (l : List UInt8) : bitsOf (b :: l) = bitsOfByte b ++ bitsOf l := rfl

theorem length_bitsOf (l : List UInt8) : (bitsOf l).length = 8 * l.length := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    rw [bitsOf_cons, List.length_append, length_bitsOfByte, ih, List.length_cons]
    omega

theorem numberOf_append (a b : Bits) :
    numberOf (a ++ b) = numberOf a + 2 ^ a.length * numberOf b := by
  induction a with
  | nil => simp [numberOf]
  | cons x a ih =>
    simp only [List.cons_append, numberOf, ih, List.length_cons, Nat.pow_succ, Nat.mul_add]
    rw [Nat.mul_comm (2 ^ a.length) 2, Nat.mul_assoc]; omega

set_option maxRecDepth 4000 in
theorem numberOf_bitsOfByte (b : UInt8) : numberOf (bitsOfByte b) = b.toNat := by
  have all : ∀ n : Fin 256, numberOf ((List.range 8).map n.val.testBit) = n.val := by decide
  exact all ⟨b.toNat, b.toNat_lt⟩

theorem numberOf_bitsOf (l : List UInt8) : numberOf (bitsOf l) = littleEndian l := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    rw [bitsOf_cons, numberOf_append, numberOf_bitsOfByte, length_bitsOfByte, ih]; rfl

/-! ## Bits at their place in a word -/

theorem testBit_numberOf (bits : Bits) (k : Nat) : (numberOf bits).testBit k = padded bits k := by
  induction bits generalizing k with
  | nil => simp [numberOf, padded]
  | cons b bits ih =>
    have e : numberOf (b :: bits) = 2 * numberOf bits + b.toNat := Nat.add_comm _ _
    cases k with
    | zero => rw [e]; cases b <;> simp [padded, Nat.testBit_zero, Nat.add_mod]
    | succ k =>
      rw [Nat.testBit_succ, show numberOf (b :: bits) / 2 = numberOf bits by
        rw [e]; cases b <;> simp <;> omega, ih]
      rfl

theorem padded_drop (bits : Bits) (a k : Nat) : padded (bits.drop a) k = padded bits (a + k) := by
  simp [padded, List.getD_eq_getElem?_getD]

theorem padded_take (bits : Bits) (a k : Nat) :
    padded (bits.take a) k = (decide (k < a) && padded bits k) := by
  simp only [padded, List.getD_eq_getElem?_getD, List.getElem?_take]
  by_cases h : k < a <;> simp [h]

theorem padded_of_le {bits : Bits} {k : Nat} (h : bits.length ≤ k) : padded bits k = false := by
  simp [padded, List.getD_eq_getElem?_getD, List.getElem?_eq_none h]

theorem bitsOf_drop (l : List UInt8) (k : Nat) : bitsOf (l.drop k) = (bitsOf l).drop (8 * k) := by
  induction k generalizing l with
  | zero => rfl
  | succ k ih =>
    cases l with
    | nil => simp [bitsOf]
    | cons b l =>
      rw [List.drop_succ_cons, ih, bitsOf_cons, Nat.mul_succ, Nat.add_comm, ← List.drop_drop,
        List.drop_left' (length_bitsOfByte b)]

theorem bitsOf_take (l : List UInt8) (k : Nat) : bitsOf (l.take k) = (bitsOf l).take (8 * k) := by
  induction k generalizing l with
  | zero => simp [bitsOf]
  | succ k ih =>
    cases l with
    | nil => simp [bitsOf]
    | cons b l =>
      rw [List.take_succ_cons, bitsOf_cons, bitsOf_cons, ih, Nat.mul_succ, Nat.add_comm,
        ← length_bitsOfByte b, List.take_length_add_append, length_bitsOfByte]

theorem testBit_littleEndian (l : List UInt8) (k : Nat) :
    (littleEndian l).testBit k = padded (bitsOf l) k := by
  rw [← numberOf_bitsOf, testBit_numberOf]

theorem takeNumber_eq (k : Nat) (bits : Bits) : takeNumber k bits =
    if bits.length < k then .error .truncated else .ok (numberOf (bits.take k), bits.drop k) := by
  simp only [takeNumber, List.length_take]
  by_cases h : bits.length < k
  · rw [ite_eq_left h, ite_eq_left (by omega)]
  · rw [ite_eq_right h, ite_eq_right (by omega)]

/-! ## Whole bytes -/

theorem takeNumber_bitsOf (k : Nat) (l : List UInt8) :
    takeNumber (8 * k) (bitsOf l) =
      if l.length < k then .error .truncated
      else .ok (littleEndian (l.take k), bitsOf (l.drop k)) := by
  rw [takeNumber_eq, length_bitsOf, ← bitsOf_take, numberOf_bitsOf, bitsOf_drop]
  by_cases h : l.length < k
  · rw [ite_eq_left h, ite_eq_left (by omega)]
  · rw [ite_eq_right h, ite_eq_right (by omega)]

theorem takeBytes_eq (k : Nat) (l : List UInt8) :
    takeBytes k (bitsOf l) =
      if l.length < k then .error .truncated else .ok (l.take k, bitsOf (l.drop k)) := by
  induction k generalizing l with
  | zero => simp [takeBytes]
  | succ k ih =>
    have h1 := takeNumber_bitsOf 1 l
    rw [Nat.mul_one] at h1
    cases l with
    | nil => simp [takeBytes, h1, bind, Except.bind]
    | cons b l =>
      simp only [List.length_cons, show ¬ l.length + 1 < 1 by omega, ite_false, List.take_succ_cons,
        List.take_zero, List.drop_succ_cons, List.drop_zero, littleEndian] at h1
      simp only [takeBytes, h1, bind, Except.bind, ih, List.length_cons, Nat.add_lt_add_iff_right]
      by_cases h : l.length < k <;> simp [h, pure, Except.pure]

end LeanGz
