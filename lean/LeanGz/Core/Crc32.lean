-- SPDX-License-Identifier: MIT
import LeanGz.Core.Memory
import LeanGz.Core.Words

/-!
# CRC-32 without tables

The state of a checksum is a word, and one step of it takes one bit. A step is linear: what a word of
the input adds to the state can be moved to later words, as long as the state in the end is the same.
The polynomial of CRC-32 divides `x^300 + x^155 + x^117 + x^89 + 1`. So a word can be taken away if it is
added again at four later places: 145, 183, 211 and 300 bits on. Each place is a shift and an exclusive
or. This is the method of Chorba (Russell, arXiv 2412.16398).

What is moved falls into the five words after the one that is taken. So a loop holds five words that are
still to be added to the input, and the first is the state. When too little input is left to move
anything, the last words go through the steps, bit by bit.

The core changes no memory and needs no work area.
-/

namespace LeanGz.Core.Crc32

variable {n : UInt64}

/-! ## Steps -/

/-- One step of CRC-32, for one bit. -/
@[inline] def bitStep (x : UInt64) : UInt64 :=
  (x >>> 1) ^^^ (0xedb88320 &&& (0 - (x &&& 1)))

/-- Eight steps. -/
@[inline] def byteStep (x : UInt64) : UInt64 :=
  bitStep (bitStep (bitStep (bitStep (bitStep (bitStep (bitStep (bitStep x)))))))

/-- The steps for a word. -/
@[inline] def wordStep (x : UInt64) : UInt64 :=
  byteStep (byteStep (byteStep (byteStep (byteStep (byteStep (byteStep (byteStep x)))))))

/-! ## The checksum -/

/-- While `left` pieces of `size` bytes remain, the input holds them. -/
@[reducible] def Fit (n : UInt64) (size left i : UInt64) : Prop :=
  i.toNat + size.toNat * left.toNat ≤ n.toNat

theorem Fit.next {size left i : UInt64} (h0 : left ≠ 0) (h : Fit n size left i) :
    Fit n size (left - 1) (i + size) := by
  have e1 := toNat_pred h0
  simp only [Fit] at h ⊢
  rw [← e1, Nat.mul_add, Nat.mul_one] at h
  rw [toNat_add_of_le (z := n) (by omega)]
  omega

/-- Goes on with the last bytes, one at a time. -/
@[inline] def lastBytes (t : @& Input n) (count i a : UInt64) (m : Mem n 0 0) (h : Fit n 1 count i) :
    Reply n 0 0 :=
  loop (fun left i _ _ _ => Fit n 1 left i) count i a 0 0 m h (fun left i a _ _ m h0 h =>
    have e := toNat_pred h0
    m.withByte t i (by simp only [Fit, UInt64.reduceToNat] at h; omega) fun v m =>
    .again (i + 1) (byteStep (a ^^^ v)) 0 0 m (h.next h0))
  fun _ a _ _ m _ => m.reply (a ^^^ 0xffffffff)

/-- Goes on with the last words, which take the steps. -/
@[inline] def lastWords (t : @& Input n) (count i a b d e f : UInt64) (m : Mem n 0 0)
    (h : Fit n 8 count i) : Reply n 0 0 :=
  wideLoop (fun left i _ _ _ _ _ => Fit n 8 left i) count i a b d e f m h
    (fun left i a b d e f m h0 h =>
      have e' := toNat_pred h0
      m.withWord t i (by simp only [Fit, UInt64.reduceToNat] at h; omega) fun v m =>
      .again (i + 8) (b ^^^ wordStep (a ^^^ v)) d e f 0 m (h.next h0))
    fun i a _ _ _ _ m h => lastBytes t (n - i) i a m (by
      have hi : i.toNat ≤ n.toNat := Nat.le_trans (Nat.le_add_right _ _) h
      simp only [Fit, UInt64.reduceToNat]
      rw [UInt64.toNat_sub_of_le n i hi]; omega)

/-- Takes the word of the input at `i` away and adds it where it moves to. -/
@[inline] def fold {α : Type} (t : @& Input n) (i a b d e f : UInt64) (m : Mem n 0 0)
    (h : i.toNat + 8 ≤ n.toNat) (next : (a b d e f : UInt64) → Mem n 0 0 → α) : α :=
  m.withWord t i h fun w m =>
  let v := a ^^^ w
  next b (d ^^^ (v <<< 17) ^^^ (v <<< 55)) (e ^^^ (v >>> 47) ^^^ (v >>> 9) ^^^ (v <<< 19))
    (f ^^^ (v >>> 45) ^^^ (v <<< 44)) (v >>> 20) m

/-- How many rounds move four words each. Five words more must be left after them. -/
@[inline] def folds (n : UInt64) : UInt64 := if n < 40 then 0 else (n - 40) >>> 5

theorem folds_le (n : UInt64) : (folds n).toNat = 0 ∨ 32 * (folds n).toNat + 40 ≤ n.toNat := by
  unfold folds
  split
  · exact .inl rfl
  · next h =>
    have h : ¬ n.toNat < 40 := h
    rw [UInt64.toNat_shiftRight, UInt64.toNat_sub_of_le _ _ (show (40 : UInt64).toNat ≤ n.toNat by
      simp only [UInt64.reduceToNat]; omega), Nat.shiftRight_eq_div_pow]
    simp only [UInt64.reduceToNat, Nat.reduceMod, Nat.reducePow]; omega

theorem place {i k : UInt64} {x : Nat} (h : i.toNat + x ≤ n.toNat) (hk : k.toNat ≤ x) :
    (i + k).toNat = i.toNat + k.toNat := toNat_add_of_le (z := n) (by omega)

/-- Goes on from the CRC-32 of some bytes to that of those and the input after them, for an exported
call or for another core. -/
@[noinline] def goOn (crc : UInt64) (t : @& Input n) (m : Mem n 0 0) : Reply n 0 0 :=
  wideLoop (fun left i _ _ _ _ _ => Fit n 32 left i) (folds n) 0 (crc ^^^ 0xffffffff) 0 0 0 0 m
    (by have := folds_le n; simp only [Fit, UInt64.reduceToNat]; omega)
    (fun left i a b d e f m h0 h =>
      have hi : i.toNat + 32 ≤ n.toNat := by
        have := toNat_pred h0; simp only [Fit, UInt64.reduceToNat] at h; omega
      have at_ (k : UInt64) (hk : k.toNat + 8 ≤ 32) : (i + k).toNat + 8 ≤ n.toNat := by
        rw [place hi (by omega)]; omega
      fold t i a b d e f m (by omega) fun a b d e f m =>
      fold t (i + 8) a b d e f m (at_ 8 (by decide)) fun a b d e f m =>
      fold t (i + 16) a b d e f m (at_ 16 (by decide)) fun a b d e f m =>
      fold t (i + 24) a b d e f m (at_ 24 (by decide)) fun a b d e f m =>
      .again (i + 32) a b d e f m (h.next h0))
    fun i a b d e f m h => lastWords t ((n - i) >>> 3) i a b d e f m (by
      have hi : i.toNat ≤ n.toNat := Nat.le_trans (Nat.le_add_right _ _) h
      have := split8 (n - i)
      rw [UInt64.toNat_sub_of_le n i hi] at this
      simp only [Fit, UInt64.reduceToNat]; omega)

/-- The same as an exported call. The memory is only a name for the work that is counted: the call
does not use its address. -/
@[export lean_gz_crc32_update] def update (n crc : UInt64) (t : Input n) (m : Mem n 0 0) :
    Reply n 0 0 :=
  Reply.after t (goOn crc t m)

end LeanGz.Core.Crc32
