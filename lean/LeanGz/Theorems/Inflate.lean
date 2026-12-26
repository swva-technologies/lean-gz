-- SPDX-License-Identifier: MIT
import LeanGz.Theorems.Capacity

/-!
# How the DEFLATE specification goes, a step at a time

Decoding can stop anywhere and go on. So here is what the specification still has to do from the
middle of a block, and that all it does to the bytes so far is to add to them.
-/

namespace LeanGz

/-- What a decoder of blocks gives: the bytes, and the bits after them or a refusal. -/
abbrev Decoded := Array UInt8 × Except Refusal Bits

/-! ## Bytes are only added -/

/-- `b` starts with the bytes of `a`. -/
def Extends (a b : Array UInt8) : Prop :=
  a.size ≤ b.size ∧ ∀ p, p < a.size → b.getD p 0 = a.getD p 0

theorem Extends.refl (a : Array UInt8) : Extends a a := ⟨Nat.le_refl _, fun _ _ => rfl⟩

theorem Extends.trans {a b d : Array UInt8} (h : Extends a b) (h' : Extends b d) : Extends a d :=
  ⟨Nat.le_trans h.1 h'.1, fun p hp => (h'.2 p (Nat.lt_of_lt_of_le hp h.1)).trans (h.2 p hp)⟩

theorem getD_push (a : Array UInt8) (x : UInt8) (p : Nat) :
    (a.push x).getD p 0 = if p = a.size then x else a.getD p 0 := by
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_push]
  split <;> rfl

theorem getD_append (a : Array UInt8) (l : List UInt8) (p : Nat) :
    (a ++ l.toArray).getD p 0 = if p < a.size then a.getD p 0 else l.getD (p - a.size) 0 := by
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_append, List.getElem?_toArray,
    List.getD_eq_getElem?_getD]
  split <;> rfl

theorem Extends.push (a : Array UInt8) (x : UInt8) : Extends a (a.push x) :=
  ⟨by simp, fun p hp => by rw [getD_push, ite_eq_right (Nat.ne_of_lt hp)]⟩

theorem Extends.append (a : Array UInt8) (l : List UInt8) : Extends a (a ++ l.toArray) :=
  ⟨by simp, fun p hp => by rw [getD_append, ite_eq_left hp]⟩

theorem Extends.copyMatch (out : Array UInt8) (distance length : Nat) :
    Extends out (copyMatch out distance length) := by
  induction length generalizing out with
  | zero => exact .refl _
  | succ length ih => exact (Extends.push _ _).trans (ih _)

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

/-! ## Matches -/

theorem copyMatch_add (out : Array UInt8) (distance a b : Nat) :
    copyMatch (copyMatch out distance a) distance b = copyMatch out distance (a + b) := by
  induction a generalizing out with
  | zero => rw [Nat.zero_add]; rfl
  | succ a ih => rw [Nat.succ_add]; exact ih _

/-- What repeats from `distance` back is the match. -/
theorem copyMatch_unique (out : Array UInt8) {distance length : Nat} (f : Nat → UInt8)
    (h1 : 1 ≤ distance) (h2 : distance ≤ out.size) (old : ∀ p, p < out.size → f p = out.getD p 0)
    (new : ∀ p, out.size ≤ p → p < out.size + length → f p = f (p - distance)) :
    ∀ p, p < out.size + length → f p = (copyMatch out distance length).getD p 0 := by
  induction length generalizing out with
  | zero => exact old
  | succ length ih =>
    have hs : (out.push (out.getD (out.size - distance) 0)).size = out.size + 1 := Array.size_push _
    intro p hp
    refine ih (out.push (out.getD (out.size - distance) 0)) (by omega) (fun q hq => ?_)
      (fun q hq hq' => new q (by omega) (by omega)) p (by omega)
    rw [getD_push]
    split
    · next e => rw [new q (by omega) (by omega), e, old _ (by omega)]
    · exact old q (by omega)

end LeanGz
