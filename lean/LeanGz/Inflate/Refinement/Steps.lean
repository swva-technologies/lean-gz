-- SPDX-License-Identifier: MIT
import LeanGz.Copy.Refinement
import LeanGz.Inflate.Spec

/-!
# How the DEFLATE specification goes, a step at a time

Decoding can stop anywhere and go on. So here is what the specification still has to do from the
middle of a block, that all it does to the bytes so far is to add to them, and that it keeps to its capacity.
-/

namespace LeanGz

/-! ## It keeps to its capacity -/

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

/-- What a decoder of blocks gives: the bytes, and the bits after them or a refusal. -/
abbrev Decoded := Array UInt8 × Except Refusal Bits

/-! ## Bytes are only added -/

theorem readItems_extends (codes : Codes) (capacity : Nat) (bits : Bits) (out : Array UInt8) :
    Extends out (readItems codes capacity bits out).1 := by
  fun_induction readItems codes capacity bits out with
  | case4 _ _ _ _ _ _ ih => exact (Extends.push _ _).trans ih
  | case7 _ _ _ _ _ _ _ _ ih => exact (Extends.copyMatch _ _ _).trans ih
  | _ => exact .refl _

theorem readBlock_extends (type capacity : Nat) (bits : Bits) (out : Array UInt8) :
    Extends out (readBlock type capacity bits out).1 := by
  unfold readBlock
  split
  · split
    · exact .refl _
    · split
      · exact .refl _
      · exact .append _ _
  · exact readItems_extends _ _ _ _
  · split
    · exact .refl _
    · exact readItems_extends _ _ _ _
  · exact .refl _

theorem readBlocks_extends (capacity : Nat) (bits : Bits) (out : Array UInt8) :
    Extends out (readBlocks capacity bits out).1 := by
  fun_induction readBlocks capacity bits out with
  | case1 => exact .refl _
  | case2 _ out header rest _ out' why h => exact h ▸ readBlock_extends (header / 2) capacity rest out
  | case3 _ out header rest _ out' rest' h => exact h ▸ readBlock_extends (header / 2) capacity rest out
  | case4 _ out header rest _ out' rest' h _ ih =>
    have := readBlock_extends (header / 2) capacity rest out
    rw [h] at this
    exact this.trans ih

/-! ## Going on -/

/-- What follows a block: the end, if it was the last one, and otherwise other blocks. -/
noncomputable def afterBlock (capacity : Nat) (last : Bool) : Decoded → Decoded
  | (out, .error why) => (out, .error why)
  | (out, .ok rest) => if last then (out, .ok rest) else readBlocks capacity rest out

theorem afterBlock_extends (capacity : Nat) (last : Bool) (d : Decoded) :
    Extends d.1 (afterBlock capacity last d).1 := by
  obtain ⟨out, _ | rest⟩ := d
  · exact .refl _
  · simp only [afterBlock]
    split
    · exact .refl _
    · exact readBlocks_extends _ _ _

/-- One step of `readBlocks`. -/
theorem readBlocks_eq (capacity : Nat) (bits : Bits) (out : Array UInt8) :
    readBlocks capacity bits out = match takeNumber 3 bits with
      | .error why => (out, .error why)
      | .ok (header, rest) =>
        afterBlock capacity (header % 2 = 1) (readBlock (header / 2) capacity rest out) := by
  rw [readBlocks]
  split
  · next e => rw [e]
  · next e =>
    rw [e]
    dsimp only
    split <;> next e => simp [e, afterBlock]

/-- One step of `readItems`. -/
theorem readItems_eq (codes : Codes) (capacity : Nat) (bits : Bits) (out : Array UInt8) :
    readItems codes capacity bits out = match readItem codes bits with
      | .error why => (out, .error why)
      | .ok (.finish, rest) => (out, .ok rest)
      | .ok (.literal byte, rest) =>
        if capacity < out.size + 1 then (out, .error .outputFull)
        else readItems codes capacity rest (out.push byte)
      | .ok (.copy length distance, rest) =>
        if out.size < distance then (out, .error .distanceTooFar)
        else if capacity < out.size + length then (out, .error .outputFull)
        else readItems codes capacity rest (copyMatch out distance length) := by
  rw [readItems]
  split <;> next e => rw [e]

/-- One step of `readLengths`. -/
theorem readLengths_eq (code : Code) (total : Nat) (done : List Nat) (bits : Bits) :
    readLengths code total done bits =
      if done.length = total then .ok (done, bits)
      else match code.read bits with
        | .error why => .error why
        | .ok (symbol, rest) =>
          if symbol < 16 then readLengths code total (done ++ [symbol]) rest
          else
            let (width, least) :=
              if symbol = 16 then (2, 3) else if symbol = 17 then (3, 3) else (7, 11)
            match takeNumber width rest with
            | .error why => .error why
            | .ok (extra, rest) =>
              match if symbol = 16 then done.getLast? else some 0 with
              | none => .error .badCodeLengths
              | some length =>
                if total < done.length + least + extra then .error .badCodeLengths
                else readLengths code total (done ++ .replicate (least + extra) length) rest := by
  rw [readLengths]
  split
  · rfl
  · split
    · next e => rw [e]
    · next e =>
      rw [e]
      dsimp only
      split
      · rfl
      · split
        · next e => rw [e]
        · next e => rw [e]; rfl

end LeanGz
