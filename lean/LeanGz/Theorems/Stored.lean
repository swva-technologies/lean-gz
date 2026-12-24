-- SPDX-License-Identifier: MIT
import LeanGz.Spec.Stored
import LeanGz.Theorems.Capacity
import LeanGz.Theorems.RoundTrip

/-!
# Stored blocks in bytes

The specification reads bits. A stored block sits at a byte boundary, so here is what the same
definitions say of whole bytes.
-/

namespace LeanGz

/-! ## Reading whole bytes -/

theorem takeNumber_bitsOf (k : Nat) (l : List UInt8) :
    takeNumber (8 * k) (bitsOf l) =
      if l.length < k then .error .truncated
      else .ok (littleEndian (l.take k), bitsOf (l.drop k)) := by
  split
  · next h =>
    rw [takeNumber, if_pos (by rw [List.length_take, length_bitsOf]; omega)]
  · next h =>
    have e : (bitsOf (l.take k)).length = 8 * k := by
      rw [length_bitsOf, List.length_take]; omega
    conv => lhs; rw [← List.take_append_drop k l, bitsOf_append]
    rw [takeNumber_append _ _ e, numberOf_bitsOf]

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
      simp only [List.length_cons, show ¬ l.length + 1 < 1 by omega, if_false, List.take_succ_cons,
        List.take_zero, List.drop_succ_cons, List.drop_zero, littleEndian] at h1
      simp only [takeBytes, h1, bind, Except.bind, ih, List.length_cons, Nat.add_lt_add_iff_right]
      by_cases h : l.length < k <;> simp [h, pure, Except.pure]

theorem align_bitsOf (a : Bits) (l : List UInt8) (h : a.length < 8) :
    align (a ++ bitsOf l) = bitsOf l := by
  have : (a ++ bitsOf l).length % 8 = a.length := by
    rw [List.length_append, length_bitsOf]; omega
  rw [align, this, List.drop_left]

set_option maxRecDepth 4000 in
theorem header_of_byte (b : UInt8) (l : List UInt8) :
    takeNumber 3 (bitsOf (b :: l)) = .ok (b.toNat % 8, (bitsOfByte b).drop 3 ++ bitsOf l) := by
  have all : ∀ n : Fin 256,
      numberOf (((List.range 8).map n.val.testBit).take 3) = n.val % 8 := by decide
  have e : bitsOf (b :: l) = (bitsOfByte b).take 3 ++ ((bitsOfByte b).drop 3 ++ bitsOf l) := by
    rw [← List.append_assoc, List.take_append_drop, bitsOf_cons]
  rw [e, takeNumber_append _ _ (by simp [length_bitsOfByte])]
  exact congrArg (fun n => Except.ok (n, _)) (all ⟨b.toNat, b.toNat_lt⟩)

/-- A stored block after the byte that holds its header. -/
theorem takeStored_bytes (a : Bits) (l : List UInt8) (h : a.length < 8) :
    takeStored (a ++ bitsOf l) =
      if l.length < 4 then .error .truncated
      else if littleEndian (l.take 2) + littleEndian ((l.drop 2).take 2) ≠ 0xffff then
        .error .badStoredLength
      else if l.length - 4 < littleEndian (l.take 2) then .error .truncated
      else .ok ((l.drop 4).take (littleEndian (l.take 2)),
        bitsOf (l.drop (4 + littleEndian (l.take 2)))) := by
  have t := takeNumber_bitsOf 2
  have d : (l.drop 2).length = l.length - 2 := List.length_drop
  simp only [Nat.reduceMul] at t
  simp only [takeStored, align_bitsOf a l h, bind, Except.bind, t l]
  by_cases h2 : l.length < 2
  · rw [if_pos h2, if_pos (by omega)]
  · rw [if_neg h2]
    by_cases h4 : l.length < 4
    · simp only [t (l.drop 2), if_pos (show (l.drop 2).length < 2 by omega), if_pos h4]
    · simp only [t (l.drop 2), if_neg (show ¬ (l.drop 2).length < 2 by omega), if_neg h4,
        List.drop_drop, takeBytes_eq]
      split <;> simp only [pure, Except.pure, List.length_drop, Nat.reduceAdd]

/-- One step of `readStoredBlocks`, as a match that does not depend on its proof. -/
theorem readStoredBlocks_step {capacity header : Nat} {bits rest : Bits} (out : Array UInt8)
    (h : takeNumber 3 bits = .ok (header, rest)) (h0 : header / 2 = 0) :
    readStoredBlocks capacity bits out = match readBlock 0 capacity rest out with
      | (out, .error why) => (out, .error why)
      | (out, .ok rest) =>
        if header % 2 = 1 then (out, .ok rest) else readStoredBlocks capacity rest out := by
  rw [readStoredBlocks]
  split
  · next e => rw [h] at e; cases e
  · next e =>
    rw [h] at e; cases e
    rw [if_neg (by omega)]
    split <;> next e => simp only [e]

/-- One step of `readStoredBlocks`, in bytes. -/
theorem readStoredBlocks_cons (capacity : Nat) (b : UInt8) (l : List UInt8) (out : Array UInt8) :
    readStoredBlocks capacity (bitsOf (b :: l)) out =
      if b.toNat / 2 % 4 ≠ 0 then (out, .error .badBlockType)
      else if l.length < 4 then (out, .error .truncated)
      else if littleEndian (l.take 2) + littleEndian ((l.drop 2).take 2) ≠ 0xffff then
        (out, .error .badStoredLength)
      else if l.length - 4 < littleEndian (l.take 2) then (out, .error .truncated)
      else if capacity < out.size + littleEndian (l.take 2) then (out, .error .outputFull)
      else
        let out := out ++ ((l.drop 4).take (littleEndian (l.take 2))).toArray
        let rest := bitsOf (l.drop (4 + littleEndian (l.take 2)))
        if b.toNat % 2 = 1 then (out, .ok rest) else readStoredBlocks capacity rest out := by
  have e2 : b.toNat % 8 / 2 = b.toNat / 2 % 4 := by omega
  have e1 : b.toNat % 8 % 2 = b.toNat % 2 := by omega
  have short : ((bitsOfByte b).drop 3).length < 8 := by simp [length_bitsOfByte]
  have block := takeStored_bytes _ l short
  by_cases h0 : b.toNat / 2 % 4 = 0
  · rw [readStoredBlocks_step out (header_of_byte b l) (e2.trans h0), if_neg (by omega), e1]
    simp only [readBlock, block]
    by_cases h4 : l.length < 4
    · simp only [if_pos h4]
    · simp only [if_neg h4]
      by_cases hn : littleEndian (l.take 2) + littleEndian ((l.drop 2).take 2) ≠ 0xffff
      · simp only [if_pos hn]
      · simp only [if_neg hn]
        by_cases hl : l.length - 4 < littleEndian (l.take 2)
        · simp only [if_pos hl]
        · have size : ((l.drop 4).take (littleEndian (l.take 2))).length =
              littleEndian (l.take 2) := by rw [List.length_take, List.length_drop]; omega
          simp only [if_neg hl, size]
          by_cases hc : capacity < out.size + littleEndian (l.take 2)
          · simp only [if_pos hc]
          · simp only [if_neg hc]
  · rw [readStoredBlocks]
    split
    · next h => rw [header_of_byte] at h; cases h
    · next h => rw [header_of_byte] at h; cases h; rw [e2, if_pos h0, if_pos h0]

theorem readStoredBlocks_nil (capacity : Nat) (out : Array UInt8) :
    readStoredBlocks capacity (bitsOf []) out = (out, .error .truncated) := by
  rw [readStoredBlocks]; rfl

/-! ## What the pilot's specification has to do with inflate's -/

/-- One step of `readBlocks` at a stored block. -/
theorem readBlocks_step {capacity header : Nat} {bits rest : Bits} (out : Array UInt8)
    (h : takeNumber 3 bits = .ok (header, rest)) (h0 : ¬ header / 2 ≠ 0) :
    readBlocks capacity bits out = match readBlock 0 capacity rest out with
      | (out, .error why) => (out, .error why)
      | (out, .ok rest) =>
        if header % 2 = 1 then (out, .ok rest) else readBlocks capacity rest out := by
  rw [readBlocks]
  split
  · next e => rw [h] at e; cases e
  · next e =>
    rw [h] at e; cases e
    rw [Decidable.not_not.mp h0]
    split <;> next e => simp only [e]

/-- Unless it meets a block that is not stored, it says what `inflate` says. -/
theorem inflateStored_eq (capacity : Nat) (input : List UInt8)
    (h : (inflateStored capacity input).ending ≠ .error .badBlockType) :
    inflateStored capacity input = inflate capacity input := by
  have blocks : ∀ bits out, (readStoredBlocks capacity bits out).2 ≠ .error .badBlockType →
      readStoredBlocks capacity bits out = readBlocks capacity bits out := by
    intro bits out
    fun_induction readStoredBlocks capacity bits out with
    | case1 bits out why hn =>
      intro _; rw [readBlocks]
      split <;> next e => rw [hn] at e; cases e <;> rfl
    | case2 => intro h; exact absurd rfl h
    | case3 bits out header rest hn h0 out' why hb => intro _; rw [readBlocks_step out hn h0, hb]
    | case4 bits out header rest hn h0 out' rest' hb hl =>
      intro _; rw [readBlocks_step out hn h0, hb]; exact (if_pos hl).symm
    | case5 bits out header rest hn h0 out' rest' hb hl ih =>
      intro h; rw [ih h, readBlocks_step out hn h0, hb]; exact (if_neg hl).symm
  have := blocks (bitsOf input) #[] (fun e => h (by simp only [inflateStored, e, Except.map]))
  simp only [inflateStored, inflate, this]

theorem readStoredBlocks_size (capacity : Nat) (bits : Bits) (out : Array UInt8)
    (h : out.size ≤ capacity) : (readStoredBlocks capacity bits out).1.size ≤ capacity := by
  fun_induction readStoredBlocks capacity bits out with
  | case1 | case2 => exact h
  | case3 bits out header rest _ _ out' why hb =>
    have := readBlock_size 0 capacity rest out h; rwa [hb] at this
  | case4 bits out header rest _ _ out' rest' hb =>
    have := readBlock_size 0 capacity rest out h; rwa [hb] at this
  | case5 bits out header rest _ _ out' rest' hb _ ih =>
    have := readBlock_size 0 capacity rest out h; rw [hb] at this; exact ih this

/-- It never gives more bytes than the capacity. -/
theorem inflateStored_size (capacity : Nat) (input : List UInt8) :
    (inflateStored capacity input).bytes.size ≤ capacity :=
  readStoredBlocks_size capacity _ #[] (Nat.zero_le _)

/-- Blocks only add to the bytes so far. -/
theorem readStoredBlocks_extends (capacity : Nat) (bits : Bits) (out : Array UInt8) :
    ∃ more, (readStoredBlocks capacity bits out).1 = out ++ more := by
  have block : ∀ bits out, ∃ more, (readBlock 0 capacity bits out).1 = out ++ more := by
    intro bits out
    simp only [readBlock]
    split
    · exact ⟨#[], by simp⟩
    · split
      · exact ⟨#[], by simp⟩
      · exact ⟨_, rfl⟩
  fun_induction readStoredBlocks capacity bits out with
  | case1 | case2 => exact ⟨#[], by simp⟩
  | case3 bits out header rest _ _ out' why hb =>
    have := block rest out; rwa [hb] at this
  | case4 bits out header rest _ _ out' rest' hb =>
    have := block rest out; rwa [hb] at this
  | case5 bits out header rest _ _ out' rest' hb _ ih =>
    obtain ⟨a, ha⟩ := block rest out
    obtain ⟨b, hb'⟩ := ih
    rw [hb] at ha
    exact ⟨a ++ b, by rw [hb', show out' = out ++ a from ha, Array.append_assoc]⟩

end LeanGz
