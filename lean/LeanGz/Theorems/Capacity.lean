-- SPDX-License-Identifier: MIT
import LeanGz.Spec.Gzip

/-!
# The specification keeps to its capacity
-/

namespace LeanGz

theorem copyMatch_size (out : Array UInt8) (distance length : Nat) :
    (copyMatch out distance length).size = out.size + length := by
  induction length generalizing out with
  | zero => rfl
  | succ n ih => simp only [copyMatch, ih, Array.size_push]; omega

theorem readItems_size (codes : Codes) (capacity : Nat) (bits : Bits) (out : Array UInt8)
    (h : out.size ≤ capacity) : (readItems codes capacity bits out).1.size ≤ capacity := by
  fun_induction readItems codes capacity bits out with
  | case4 bits out byte rest _ _ ih => exact ih (by simp only [Array.size_push]; omega)
  | case7 bits out length distance rest _ _ _ ih => exact ih (by rw [copyMatch_size]; omega)
  | _ => exact h

theorem readBlock_size (type capacity : Nat) (bits : Bits) (out : Array UInt8)
    (h : out.size ≤ capacity) : (readBlock type capacity bits out).1.size ≤ capacity := by
  unfold readBlock
  split
  · split
    · exact h
    · split
      · exact h
      · simp only [Array.size_append, List.size_toArray]; omega
  · exact readItems_size _ _ _ _ h
  · split
    · exact h
    · exact readItems_size _ _ _ _ h
  · exact h

theorem readBlocks_size (capacity : Nat) (bits : Bits) (out : Array UInt8)
    (h : out.size ≤ capacity) : (readBlocks capacity bits out).1.size ≤ capacity := by
  fun_induction readBlocks capacity bits out with
  | case1 => exact h
  | case2 bits out header rest _ out' why hb =>
    have := readBlock_size (header / 2) capacity rest out h; rwa [hb] at this
  | case3 bits out header rest _ out' rest' hb =>
    have := readBlock_size (header / 2) capacity rest out h; rwa [hb] at this
  | case4 bits out header rest _ out' rest' hb _ ih =>
    have := readBlock_size (header / 2) capacity rest out h; rw [hb] at this; exact ih this

/-- Inflate never gives more bytes than the capacity. -/
theorem inflate_size (capacity : Nat) (input : List UInt8) :
    (inflate capacity input).bytes.size ≤ capacity :=
  readBlocks_size capacity _ #[] (Nat.zero_le _)

/-- Gzip never gives more bytes than the capacity. -/
theorem gunzip_size (capacity : Nat) (input : List UInt8) :
    (gunzip capacity input).bytes.size ≤ capacity := by
  unfold gunzip
  split
  · exact Nat.zero_le _
  · exact inflate_size _ _

end LeanGz
