-- SPDX-License-Identifier: MIT
import LeanGz.Theorems.Codes
import LeanGz.Theorems.RoundTrip

/-!
# Bits by their place

The specification reads bits off the front of a list. A core finds them by their place in a word. Here
is what the one says of the other.
-/

namespace LeanGz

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

theorem numberOf_lt (bits : Bits) : numberOf bits < 2 ^ bits.length := by
  induction bits with
  | nil => exact Nat.one_pos
  | cons b bits ih =>
    rw [numberOf, List.length_cons, Nat.pow_succ']
    cases b <;> simp <;> omega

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
