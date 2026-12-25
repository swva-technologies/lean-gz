-- SPDX-License-Identifier: MIT
import LeanGz.Core.Memory
import LeanGz.Core.Words

/-!
# Copying into the output

`copyInput` copies bytes of the input, for a stored block. `copyBack` copies bytes that the output
holds already, for a match. Neither stores a byte past the last one it was asked for.
-/

namespace LeanGz.Core

variable {n c w : UInt64}

/-! ## From the input -/

/-- While `left` pieces of `size` bytes remain, there is room for them. -/
@[reducible] def Fit (n c : UInt64) (size : Nat) : Known := fun left i o _ _ =>
  i.toNat + size * left.toNat ≤ n.toNat ∧ o.toNat + size * left.toNat ≤ c.toNat

theorem Fit.next {size left i o d e : UInt64} (h0 : left ≠ 0)
    (h : Fit n c size.toNat left i o d e) :
    Fit n c size.toNat (left - 1) (i + size) (o + size) d e := by
  have e1 := toNat_pred h0
  obtain ⟨h1, h2⟩ := h
  rw [← e1, Nat.mul_add, Nat.mul_one] at h1 h2
  rw [Fit, toNat_add_of_le (z := n) (by omega), toNat_add_of_le (z := c) (by omega)]
  omega

/-- Copies `count` pieces of eight bytes. -/
@[inline] def copyWords (t : @& Input n) (out : @& Output c) (count i o : UInt64)
    (m : Mem n c w) (h : Fit n c 8 count i o 0 0) : Mem n c w :=
  loop (Fit n c 8) count i o 0 0 m h (fun left i o _ _ m h0 h =>
    have := toNat_pred h0
    m.withWord t i (by obtain ⟨h, _⟩ := h; omega) fun v m =>
      .again (i + 8) (o + 8) 0 0 (m.putWord out o v (by obtain ⟨_, h⟩ := h; omega))
        (Fit.next (size := 8) h0 h)) fun _ _ _ _ m _ => m

/-- Copies `count` bytes, one at a time. -/
@[inline] def copyBytes (t : @& Input n) (out : @& Output c) (count i o : UInt64)
    (m : Mem n c w) (h : Fit n c 1 count i o 0 0) : Mem n c w :=
  loop (Fit n c 1) count i o 0 0 m h (fun left i o _ _ m h0 h =>
    have := toNat_pred h0
    m.withByte t i (by obtain ⟨h, _⟩ := h; omega) fun v m =>
      .again (i + 1) (o + 1) 0 0 (m.putByte out o v (by obtain ⟨_, h⟩ := h; omega))
        (Fit.next (size := 1) h0 h)) fun _ _ _ _ m _ => m

/-- Copies `count` bytes, eight at a time as far as that goes. -/
@[inline] def copyInput (t : @& Input n) (out : @& Output c) (count i o : UInt64) (m : Mem n c w)
    (h : i.toNat + count.toNat ≤ n.toNat ∧ o.toNat + count.toNat ≤ c.toNat) : Mem n c w :=
  have hs := split8 count
  have hw := whole count
  let m := copyWords t out (count >>> 3) i o m (by constructor <;> omega)
  copyBytes t out (count &&& 7) (i + (count - (count &&& 7)))
    (o + (count - (count &&& 7))) m (by
    constructor
    · rw [toNat_add_of_le (z := n) (by omega)]; omega
    · rw [toNat_add_of_le (z := c) (by omega)]; omega)

/-! ## From the output -/

theorem sub_toNat {x y : UInt64} (h : y.toNat ≤ x.toNat) : (x - y).toNat = x.toNat - y.toNat :=
  UInt64.toNat_sub_of_le x y h

/-- Copies fewer than eight bytes, at least one, from `distance` back, which is at least 8. -/
@[inline] def copyFew (out : @& Output c) (o distance count : UInt64) (m : Mem n c w)
    (hd : 8 ≤ distance.toNat ∧ distance.toNat ≤ o.toNat) (h0 : 1 ≤ count.toNat)
    (hc : o.toNat + count.toNat ≤ c.toNat) : Mem n c w :=
  have es := sub_toNat hd.2
  m.withOutputWord out (o - distance) (by omega) fun v m =>
  if h4 : 4 ≤ count then
    have h4 : 4 ≤ count.toNat := h4
    have e4 : (count - 4).toNat = count.toNat - 4 := sub_toNat (y := 4) h4
    let m := m.putHalf out o v (by omega)
    m.putHalf out (o + (count - 4)) (v >>> ((count - 4) <<< 3)) (by
      rw [toNat_add_of_le (z := c) (by omega)]; omega)
  else
    have h4 : count.toNat < 4 := Nat.lt_of_not_le h4
    have e1 : (count - 1).toNat = count.toNat - 1 := sub_toNat (y := 1) h0
    have e2 : (count >>> 1).toNat = count.toNat / 2 := by
      rw [UInt64.toNat_shiftRight]; exact Nat.shiftRight_eq_div_pow _ 1
    -- One byte, two or three: the first, the middle and the last.
    let m := m.putByte out o v (by omega)
    let m := m.putByte out (o + (count >>> 1)) (v >>> ((count >>> 1) <<< 3)) (by
      rw [toNat_add_of_le (z := c) (by omega)]; omega)
    m.putByte out (o + (count - 1)) (v >>> ((count - 1) <<< 3)) (by
      rw [toNat_add_of_le (z := c) (by omega)]; omega)

/-- While `left` pieces of `size` bytes remain to copy from `from` to `to`. -/
@[reducible] def Back (c : UInt64) (size : Nat) : Known := fun left src to _ _ =>
  src.toNat + size ≤ to.toNat ∧ to.toNat + size * left.toNat ≤ c.toNat

theorem Back.next {size left src to d e : UInt64} (h0 : left ≠ 0)
    (h : Back c size.toNat left src to d e) :
    Back c size.toNat (left - 1) (src + size) (to + size) d e := by
  have e1 := toNat_pred h0
  obtain ⟨h1, h2⟩ := h
  rw [← e1, Nat.mul_add, Nat.mul_one] at h2
  rw [Back, toNat_add_of_le (z := c) (by omega), toNat_add_of_le (z := c) (by omega)]
  omega

/-- Copies `count` bytes from `distance` back, which is at least 8. -/
@[inline] def copyFar (out : @& Output c) (o distance count : UInt64) (m : Mem n c w)
    (hd : 8 ≤ distance.toNat ∧ distance.toNat ≤ o.toNat)
    (hc : o.toNat + count.toNat ≤ c.toNat) : Mem n c w :=
  if h8 : 8 ≤ count then
    have h8 : 8 ≤ count.toNat := h8
    have hs := split8 count
    have hd1 := sub_toNat hd.2
    have e8 : (count - 8).toNat = count.toNat - 8 := sub_toNat (y := 8) h8
    let m := loop (Back c 8) (count >>> 3) (o - distance) o 0 0 m (by constructor <;> omega)
      (fun left src to _ _ m h0 h =>
        have := toNat_pred h0
        m.withOutputWord out src (by obtain ⟨_, _⟩ := h; omega) fun v m =>
        .again (src + 8) (to + 8) 0 0 (m.putWord out to v (by obtain ⟨_, _⟩ := h; omega))
          (Back.next (size := 8) h0 h)) fun _ _ _ _ m _ => m
    if count &&& 7 = 0 then m
    else
      -- The last eight bytes, some of them again.
      have e1 : (o + (count - 8)).toNat = o.toNat + (count.toNat - 8) := by
        rw [toNat_add_of_le (z := c) (by omega), e8]
      have e2 : (o + (count - 8) - distance).toNat = o.toNat + (count.toNat - 8) - distance.toNat := by
        rw [sub_toNat (by omega), e1]
      m.withOutputWord out (o + (count - 8) - distance) (by omega) fun v m =>
      m.putWord out (o + (count - 8)) v (by omega)
  else if h0 : count = 0 then m
  else copyFew out o distance count m hd (Nat.one_le_iff_ne_zero.mpr fun e =>
    h0 (UInt64.toNat_inj.mp e)) hc

/-- The least multiple of a distance from 1 to 7 that is at least 8. -/
@[inline] def multiple (distance : UInt64) : UInt64 :=
  ((0xeca89880 : UInt64) >>> (distance <<< 2)) &&& 15

theorem multiple_bounds : ∀ d : UInt64, 1 ≤ d.toNat → d.toNat < 8 →
    8 ≤ (multiple d).toNat ∧ (multiple d).toNat ≤ 8 + d.toNat ∧
      (multiple d).toNat % d.toNat = 0 := by
  have : ∀ k : Fin 8, 1 ≤ k.val → 8 ≤ (multiple (.ofNat k.val)).toNat ∧
      (multiple (.ofNat k.val)).toNat ≤ 8 + k.val ∧
      (multiple (.ofNat k.val)).toNat % k.val = 0 := by decide
  intro d h1 h2
  have := this ⟨d.toNat, h2⟩ h1
  rwa [UInt64.ofNat_toNat] at this

/-- Copies `count` bytes from `distance` back, one at a time. -/
@[inline] def copyNear (out : @& Output c) (o distance count : UInt64) (m : Mem n c w)
    (hd : 1 ≤ distance.toNat ∧ distance.toNat ≤ o.toNat)
    (hc : o.toNat + count.toNat ≤ c.toNat) : Mem n c w :=
  have hd1 := sub_toNat hd.2
  loop (Back c 1) count (o - distance) o 0 0 m (by constructor <;> omega)
    (fun left src to _ _ m h0 h =>
      have := toNat_pred h0
      m.withOutputByte out src (by obtain ⟨_, _⟩ := h; omega) fun v m =>
      .again (src + 1) (to + 1) 0 0 (m.putByte out to v (by obtain ⟨_, _⟩ := h; omega))
        (Back.next (size := 1) h0 h)) fun _ _ _ _ m _ => m

/-- Copies `count` bytes, each from `distance` before it. A match that is nearer than eight bytes
repeats itself, so after its first eight bytes a multiple of the distance does as well. -/
@[inline] def copyBack (out : @& Output c) (o distance count : UInt64) (m : Mem n c w)
    (hd : 1 ≤ distance.toNat ∧ distance.toNat ≤ o.toNat)
    (hc : o.toNat + count.toNat ≤ c.toNat) : Mem n c w :=
  if h : 8 ≤ distance then copyFar out o distance count m ⟨h, hd.2⟩ hc
  else
    have hm := multiple_bounds distance hd.1 (Nat.lt_of_not_le h)
    if h8 : count ≤ 8 then copyNear out o distance count m hd hc
    else
      have h8 : 8 < count.toNat := Nat.lt_of_not_le h8
      have e8 : (count - 8).toNat = count.toNat - 8 := sub_toNat (y := 8) (Nat.le_of_lt h8)
      have r8 : (8 : UInt64).toNat = 8 := rfl
      have e : (o + 8).toNat = o.toNat + 8 := toNat_add_of_le (z := c) (by omega)
      let m := copyNear out o distance 8 m hd (by omega)
      copyFar out (o + 8) (multiple distance) (count - 8) m (by omega) (by omega)

end LeanGz.Core
