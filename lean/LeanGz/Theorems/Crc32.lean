-- SPDX-License-Identifier: MIT
import LeanGz.Spec.Crc32

/-!
# CRC-32 is linear

The exclusive or of two states goes, bit by bit, to the exclusive or of what they go to. So
what each byte of the input adds to a checksum can be worked out on its own. The tables of the
core rest on that.
-/

namespace LeanGz

theorem and_one (x : UInt32) : x &&& 1 = 0 ∨ x &&& 1 = 1 := by
  have h : (x &&& 1).toNat = x.toNat % 2 := by
    rw [UInt32.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod x.toNat 1
  rcases Nat.mod_two_eq_zero_or_one x.toNat with e | e
  · exact .inl (UInt32.toNat_inj.mp (h.trans e))
  · exact .inr (UInt32.toNat_inj.mp (h.trans e))

theorem crcBit_xor (a b : UInt32) : crcBit (a ^^^ b) = crcBit a ^^^ crcBit b := by
  have h : (a ^^^ b) &&& 1 = (a &&& 1) ^^^ (b &&& 1) := by
    apply UInt32.toBitVec_inj.mp; ext i hi; simp [Bool.and_xor_distrib_right]
  have cancel : ∀ x y p : UInt32, x ^^^ y = x ^^^ p ^^^ (y ^^^ p) := fun x y p => by
    rw [UInt32.xor_comm y p, UInt32.xor_assoc, ← UInt32.xor_assoc p p y, UInt32.xor_self,
      UInt32.zero_xor]
  simp only [crcBit, h, UInt32.shiftRight_xor]
  rcases and_one a with ha | ha <;> rcases and_one b with hb | hb <;> rw [ha, hb]
  · rfl
  · exact (UInt32.xor_assoc _ _ _)
  · exact (UInt32.xor_assoc _ _ _).trans ((congrArg _ (UInt32.xor_comm _ _)).trans
      (UInt32.xor_assoc _ _ _).symm)
  · exact cancel _ _ _

/-- What a state goes to in eight steps. -/
def crcShift (x : UInt32) : UInt32 :=
  crcBit (crcBit (crcBit (crcBit (crcBit (crcBit (crcBit (crcBit x)))))))

theorem crcShift_xor (a b : UInt32) : crcShift (a ^^^ b) = crcShift a ^^^ crcShift b := by
  simp only [crcShift, crcBit_xor]

theorem crcBit_even {x : UInt32} {m : Nat} (h : x.toNat = 2 * m) : (crcBit x).toNat = m := by
  have e : x &&& 1 ≠ 1 := fun e => by
    have := congrArg UInt32.toNat e
    rw [UInt32.toNat_and] at this
    have h1 : x.toNat &&& 1 = x.toNat % 2 := Nat.and_two_pow_sub_one_eq_mod x.toNat 1
    simp only [UInt32.reduceToNat] at this
    omega
  rw [crcBit, if_neg e, UInt32.toNat_shiftRight]
  simp only [UInt32.reduceToNat, Nat.reduceMod, Nat.shiftRight_eq_div_pow]
  omega

/-- A state is its lowest byte and the others. -/
theorem split_byte (x : UInt32) : x = x.toUInt8.toUInt32 ^^^ ((x >>> 8) <<< 8) := by
  apply UInt32.toBitVec_inj.mp
  show x.toBitVec = (x.toBitVec.setWidth 8).setWidth 32 ^^^ ((x.toBitVec >>> 8) <<< 8)
  ext i hi
  by_cases h : i < 8
  · simp [h, BitVec.getLsbD_eq_getElem hi]
  · simp [h, show 8 + (i - 8) = i by omega, BitVec.getLsbD_eq_getElem hi]

/-- The higher bytes only move down. -/
theorem crcShift_high (x : UInt32) : crcShift ((x >>> 8) <<< 8) = x >>> 8 := by
  have h : ((x >>> 8) <<< 8).toNat = 256 * (x >>> 8).toNat := by
    have := x.toNat_lt
    rw [UInt32.toNat_shiftLeft, UInt32.toNat_shiftRight]
    simp only [UInt32.reduceToNat, Nat.reduceMod, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
    omega
  apply UInt32.toNat_inj.mp
  iterate 8 refine crcBit_even (m := _) ?_
  rw [h]; omega

/-- Eight steps with a table of 256 entries. -/
theorem crcShift_table (x : UInt32) : crcShift x = crcShift x.toUInt8.toUInt32 ^^^ (x >>> 8) := by
  conv => lhs; rw [split_byte x, crcShift_xor, crcShift_high]

/-- A byte's share of the checksum after `k` bytes. -/
def crcShare : Nat → UInt32 → UInt32
  | 0, x => x
  | k + 1, x => crcShare k (crcShift x)

theorem crcShare_xor (k : Nat) (a b : UInt32) :
    crcShare k (a ^^^ b) = crcShare k a ^^^ crcShare k b := by
  induction k generalizing a b with
  | zero => rfl
  | succ k ih => rw [crcShare, crcShift_xor, ih]; rfl

theorem crcShare_zero (k : Nat) : crcShare k 0 = 0 := by
  have h := crcShare_xor k 0 0
  rwa [UInt32.xor_self, UInt32.xor_self] at h

theorem crcShare_add (j k : Nat) (x : UInt32) :
    crcShare j (crcShare k x) = crcShare (k + j) x := by
  induction k generalizing x with
  | zero => rw [crcShare, Nat.zero_add]
  | succ k ih => rw [crcShare, ih, Nat.succ_add]; rfl

theorem crcShare_table (k : Nat) (x : UInt32) :
    crcShare (k + 1) x = crcShare (k + 1) x.toUInt8.toUInt32 ^^^ crcShare k (x >>> 8) := by
  rw [crcShare, crcShift_table, crcShare_xor]; rfl

/-- **Eight bytes at once.** Each byte of the state goes with one of the first four bytes. -/
theorem crc_eight (x : UInt32) (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8) :
    [b0, b1, b2, b3, b4, b5, b6, b7].foldl crcByte x =
      crcShare 8 (x.toUInt8 ^^^ b0).toUInt32 ^^^
      crcShare 7 ((x >>> 8).toUInt8 ^^^ b1).toUInt32 ^^^
      crcShare 6 ((x >>> 16).toUInt8 ^^^ b2).toUInt32 ^^^
      crcShare 5 ((x >>> 24).toUInt8 ^^^ b3).toUInt32 ^^^
      crcShare 4 b4.toUInt32 ^^^ crcShare 3 b5.toUInt32 ^^^
      crcShare 2 b6.toUInt32 ^^^ crcShare 1 b7.toUInt32 := by
  have step : ∀ (y : UInt32) (b : UInt8), crcByte y b = crcShare 1 (y ^^^ b.toUInt32) :=
    fun _ _ => rfl
  have s16 : x >>> 8 >>> 8 = x >>> 16 := by
    apply UInt32.toNat_inj.mp; simp [Nat.shiftRight_eq_div_pow]; omega
  have s24 : x >>> 16 >>> 8 = x >>> 24 := by
    apply UInt32.toNat_inj.mp; simp [Nat.shiftRight_eq_div_pow]; omega
  have s32 : x >>> 24 >>> 8 = 0 := by
    have := x.toNat_lt
    apply UInt32.toNat_inj.mp; simp [Nat.shiftRight_eq_div_pow]; omega
  have hx : crcShare 8 x = crcShare 8 x.toUInt8.toUInt32 ^^^
      (crcShare 7 (x >>> 8).toUInt8.toUInt32 ^^^ (crcShare 6 (x >>> 16).toUInt8.toUInt32 ^^^
        crcShare 5 (x >>> 24).toUInt8.toUInt32)) := by
    rw [crcShare_table 7 x, crcShare_table 6 (x >>> 8), s16, crcShare_table 5 (x >>> 16), s24,
      crcShare_table 4 (x >>> 24), s32, crcShare_zero, UInt32.xor_zero]
  simp only [List.foldl_cons, List.foldl_nil, step, crcShare_xor, crcShare_add, Nat.reduceAdd, hx,
    UInt8.toUInt32_xor]
  ac_rfl

/-- One byte, with a table. -/
theorem crc_one (x : UInt32) (b : UInt8) :
    crcByte x b = crcShare 1 (x.toUInt8 ^^^ b).toUInt32 ^^^ (x >>> 8) := by
  have h : (b.toUInt32 >>> 8) = 0 := by
    have := b.toNat_lt
    apply UInt32.toNat_inj.mp; simp [Nat.shiftRight_eq_div_pow]; omega
  show crcShift (x ^^^ b.toUInt32) = _
  rw [crcShift_table, UInt32.shiftRight_xor, h, UInt32.xor_zero, UInt32.toUInt8_xor, UInt8.toUInt8_toUInt32]
  rfl

end LeanGz
