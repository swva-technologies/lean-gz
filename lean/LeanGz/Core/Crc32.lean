-- SPDX-License-Identifier: MIT
import LeanGz.Core.Memory
import LeanGz.Core.Words

/-!
# CRC-32, eight bytes a round

The checksum is linear: what each byte of a word adds to it can be looked up on its own, and the
answers put together by exclusive or. So a round takes eight bytes of input and eight lookups.

The work area holds eight tables of 256 entries of 32 bits, two entries to a word. Word
`256 * j + b` belongs to byte `b`. Its low half is the byte's share after `2 * j + 1` steps of
eight bits, and its high half the share after `2 * j + 2`. The last byte of a round has taken one
such step when the round ends, and the first one eight.
-/

namespace LeanGz.Core.Crc32

variable {n c : UInt64}

/-! ## The tables -/

/-- One step of CRC-32, for one bit. -/
@[inline] def bitStep (x : UInt64) : UInt64 :=
  (x >>> 1) ^^^ (0xedb88320 &&& (0 - (x &&& 1)))

/-- Eight steps. -/
@[inline] def byteStep (x : UInt64) : UInt64 :=
  bitStep (bitStep (bitStep (bitStep (bitStep (bitStep (bitStep (bitStep x)))))))

/-- Stores the word for a byte in the table that begins at `table`. `x` is the byte's share before
its first step there, and `next` goes on with the share after the second. -/
@[inline] def setEntry {α : Type} (m : Mem n c 1024) (table b x : UInt64)
    (h : table.toNat + b.toNat < 1024) (next : UInt64 → Mem n c 1024 → α) : α :=
  let low := byteStep x
  let high := byteStep low
  next high (m.setWork (table + b) (low ||| (high <<< 32))
    (by rw [toNat_add_of_le (z := 1024) (Nat.le_of_lt h)]; exact h))

/-- What the loop that fills the tables knows: every byte still to come is below 256. -/
@[reducible] def Below : Known := fun left b _ _ _ => b.toNat + left.toNat = 256

/-- Fills the tables, a byte a round. -/
@[export lean_gz_crc32_prepare] def prepare (m : Mem 0 0 1024) : Mem 0 0 1024 :=
  loop Below 256 0 0 0 0 m rfl (fun left b _ _ _ m h0 h =>
    have e := toNat_pred h0
    have hb : b.toNat < 256 := by simp only [Below] at h; omega
    setEntry m 0 b b (by simp only [UInt64.reduceToNat]; omega) fun x m =>
    setEntry m 256 b x (by simp only [UInt64.reduceToNat]; omega) fun x m =>
    setEntry m 512 b x (by simp only [UInt64.reduceToNat]; omega) fun x m =>
    setEntry m 768 b x (by simp only [UInt64.reduceToNat]; omega) fun _ m =>
    .again (b + 1) 0 0 0 m (by
      simp only [Below] at h ⊢
      rw [toNat_add_of_le (z := 256) (by simp only [UInt64.reduceToNat]; omega)]
      simp only [UInt64.reduceToNat]; omega)) fun _ _ _ _ m _ => m

/-! ## The checksum -/

/-- While `left` pieces of `size` bytes remain, the input holds them. -/
@[reducible] def Fit (n : UInt64) (size : Nat) : Known := fun left i _ _ _ =>
  i.toNat + size * left.toNat ≤ n.toNat

theorem Fit.next {size left i a b d a' b' d' : UInt64} (h0 : left ≠ 0)
    (h : Fit n size.toNat left i a b d) :
    Fit n size.toNat (left - 1) (i + size) a' b' d' := by
  have e1 := toNat_pred h0
  simp only [Fit] at h ⊢
  rw [← e1, Nat.mul_add, Nat.mul_one] at h
  rw [toNat_add_of_le (z := n) (by omega)]
  omega

/-- The lowest byte of a word. -/
theorem lowest (x : UInt64) : (x &&& 255).toNat = x.toNat % 256 := by
  rw [UInt64.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod x.toNat 8

/-- Looks up the lowest byte of `x` in the table that begins at `table`. -/
@[inline] def lookup {α : Type} (m : Mem n c 1024) (table x : UInt64) (h : table.toNat ≤ 768)
    (next : UInt64 → Mem n c 1024 → α) : α :=
  have hx := lowest x
  m.withWork (table + (x &&& 255)) (by
    rw [toNat_add_of_le (z := 1024) (by simp only [UInt64.reduceToNat]; omega)]
    simp only [UInt64.reduceToNat]; omega) next

/-- The low half of a word. -/
@[inline] def low (x : UInt64) : UInt64 := x &&& 0xffffffff

/-- Goes on with the last bytes, one at a time. -/
@[inline] def finish (t : @& Input n) (count i crc : UInt64) (m : Mem n c 1024)
    (h : Fit n 1 count i crc 0 0) : Reply n c 1024 :=
  loop (Fit n 1) count i crc 0 0 m h (fun left i crc _ _ m h0 h =>
    have e := toNat_pred h0
    m.withByte t i (by simp only [Fit] at h; omega) fun v m =>
    lookup m 0 (crc ^^^ v) (by decide) fun s m =>
    .again (i + 1) (low s ^^^ (crc >>> 8)) 0 0 m (Fit.next (size := 1) h0 h))
  fun _ crc _ _ m _ => m.reply (crc ^^^ 0xffffffff)

/-- Goes on from the CRC-32 of some bytes to that of those and the input after them, for an exported
call or for another core. The tables must be filled. -/
@[noinline] def goOn (crc : UInt64) (t : @& Input n) (m : Mem n 0 1024) : Reply n 0 1024 :=
  have hs := split8 n
  loop (Fit n 8) (n >>> 3) 0 (crc ^^^ 0xffffffff) 0 0 m
    (by simp only [Fit, UInt64.reduceToNat]; omega) (fun left i crc _ _ m h0 h =>
      have e := toNat_pred h0
      m.withWord t i (by simp only [Fit] at h; omega) fun v m =>
      let x := crc ^^^ v
      lookup m 768 x (by decide) fun s0 m =>
      lookup m 768 (x >>> 8) (by decide) fun s1 m =>
      lookup m 512 (x >>> 16) (by decide) fun s2 m =>
      lookup m 512 (x >>> 24) (by decide) fun s3 m =>
      lookup m 256 (x >>> 32) (by decide) fun s4 m =>
      lookup m 256 (x >>> 40) (by decide) fun s5 m =>
      lookup m 0 (x >>> 48) (by decide) fun s6 m =>
      lookup m 0 (x >>> 56) (by decide) fun s7 m =>
      .again (i + 8) ((s0 >>> 32) ^^^ low s1 ^^^ (s2 >>> 32) ^^^ low s3 ^^^ (s4 >>> 32) ^^^
        low s5 ^^^ (s6 >>> 32) ^^^ low s7) 0 0 m (Fit.next (size := 8) h0 h))
    fun i crc _ _ m h => finish t (n - i) i crc m (by
      have hi : i.toNat ≤ n.toNat := Nat.le_trans (Nat.le_add_right _ _) h
      simp only [Fit]
      rw [UInt64.toNat_sub_of_le n i hi]; omega)

/-- The same as an exported call. -/
@[export lean_gz_crc32_update] def update (n crc : UInt64) (t : Input n) (m : Mem n 0 1024) :
    Reply n 0 1024 :=
  Reply.after t (goOn crc t m)

end LeanGz.Core.Crc32
