-- SPDX-License-Identifier: MIT
import LeanGz.Inflate.Refinement.Matches
import LeanGz.Inflate.Refinement.Steps

/-!
# What the decoder's memory stands for

`At`: what the work area holds when a call ends, or a step of one, and what the specification still has
to do from there. `Left`: what a function that goes on with a block leaves.
-/

namespace LeanGz.Core.Inflate

open LeanGz.Core.Codes (size Step)

variable {n c : UInt64}

/-! ## The output -/

/-- The output region holds the bytes of `out`, and `old` after them. `first` bytes were there before
the call. -/
structure Holds (old : Nat → UInt8) (first : Nat) (m : Mem n c size) (out : Array UInt8) : Prop where
  /-- The bytes. -/
  bytes : ∀ p, p < out.size → m.now.output p = out.getD p 0
  /-- The others. -/
  beyond : ∀ p, out.size ≤ p → m.now.output p = old p
  /-- How the bytes got there. -/
  backed : Backed first out.size m.log

namespace Holds

variable {old : Nat → UInt8} {first : Nat} {m m' : Mem n c size} {out : Array UInt8}

theorem step (h : Holds old first m out) {k : Nat} {s : Nat → Prop} (hs : Step m m' k s) :
    Holds old first m' out :=
  ⟨fun p hp => by rw [hs.output]; exact h.bytes p hp,
    fun p hp => by rw [hs.output]; exact h.beyond p hp, hs.backed _ _ h.backed⟩

theorem byte (h : Holds old first m out) (o : Output c) (i v : UInt64) (hi)
    (e : i.toNat = out.size) : Holds old first (m.putByte o i v hi) (out.push v.toUInt8) where
  bytes p hp := by
    rw [Array.size_push] at hp
    rw [getD_push]
    simp only [Mem.putByte, Mem.now_of, Record.stored, e]
    split
    · rw [ite_eq_left (by omega)]
    · rw [ite_eq_right (by omega)]; exact h.bytes p (by omega)
  beyond p hp := by
    rw [Array.size_push] at hp
    simp only [Mem.putByte, Mem.now_of, Record.stored, e]
    rw [ite_eq_right (by omega)]; exact h.beyond p (by omega)
  backed := by
    rw [Array.size_push, Mem.log_putByte]; exact h.backed.store _ _ (Nat.le_of_eq e) (by omega)

theorem copy (h : Holds old first m out) {d k length : Nat} (h1 : 1 ≤ d) (h2 : d ≤ out.size)
    (r : Repeated m m' d k out.size (out.size + length)) :
    Holds old first m' (copyMatch out d length) where
  bytes p hp := by
    rw [copyMatch_size] at hp
    exact copyMatch_unique out m'.now.output h1 h2
      (fun q hq => (r.same q (.inl hq)).trans (h.bytes q hq)) (fun q => r.bytes q) p hp
  beyond p hp := by
    rw [copyMatch_size] at hp
    rw [r.same p (.inr hp)]; exact h.beyond p (by omega)
  backed := by rw [copyMatch_size]; exact r.backed _ h.backed

theorem append (h : Holds old first m out) {input : List UInt8} {i k length : Nat}
    (hl : i + length ≤ input.length)
    (r : FromInput input m m' k i out.size (out.size + length)) :
    Holds old first m' (out ++ ((input.drop i).take length).toArray) := by
  have e : ((input.drop i).take length).length = length := by
    rw [List.length_take, List.length_drop]; omega
  have es : (out ++ ((input.drop i).take length).toArray).size = out.size + length := by simp [e]
  refine ⟨fun p hp => ?_, fun p hp => ?_, by rw [es]; exact r.backed _ h.backed⟩
  · rw [es] at hp
    rw [getD_append]
    by_cases hlt : p < out.size
    · rw [ite_eq_left hlt, r.same p (.inl hlt)]; exact h.bytes p hlt
    · rw [ite_eq_right hlt, r.bytes p (by omega) hp, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_take_of_lt (by omega), List.getElem?_drop]
  · rw [es] at hp
    rw [r.same p (.inr hp)]; exact h.beyond p (by omega)

end Holds

/-! ## The state -/

/-- The words that going on with a block changes. -/
def Scratch (j : Nat) : Prop := j = 2048 ∨ j = 2640 ∨ 3104 ≤ j ∧ j ≤ 3112

/-- What `keep` leaves. -/
structure Kept (work : Nat → UInt64) (i buf count o mode left distance : UInt64) : Prop where
  /-- Word 3107. -/
  i : work 3107 = i
  /-- Word 3108. -/
  buf : work 3108 = buf
  /-- Word 3109. -/
  count : work 3109 = count
  /-- Word 3106. -/
  o : work 3106 = o
  /-- Word 3110. -/
  mode : work 3110 = mode
  /-- Word 3111. -/
  left : work 3111 = left
  /-- Word 3112. -/
  distance : work 3112 = distance

theorem Kept.congr {work work' : Nat → UInt64} {i buf count o mode left distance : UInt64}
    (h : Kept work i buf count o mode left distance)
    (same : ∀ j, 3106 ≤ j → j ≤ 3112 → work' j = work j) :
    Kept work' i buf count o mode left distance :=
  ⟨(same _ (by decide) (by decide)).trans h.i, (same _ (by decide) (by decide)).trans h.buf,
    (same _ (by decide) (by decide)).trans h.count, (same _ (by decide) (by decide)).trans h.o,
    (same _ (by decide) (by decide)).trans h.mode, (same _ (by decide) (by decide)).trans h.left,
    (same _ (by decide) (by decide)).trans h.distance⟩

/-- Looks a word up among the last stores. -/
macro "word" : tactic => `(tactic|
  (simp only [keep, keepBits, answer, Mem.work_setWork, Mem.now_noteWork]; rfl))

theorem keep_ends (m : Mem n c size) (i buf count o mode left distance : UInt64) :
    Kept (keep m i buf count o mode left distance).now.work i buf count o mode left distance ∧
      Step m (keep m i buf count o mode left distance) 0 (fun j => 3106 ≤ j ∧ j ≤ 3112) := by
  constructor
  · constructor <;> word
  · exact ((((((Step.refl.set _ _ _ (by decide)).set _ _ _ (by decide)).set _ _ _
      (by decide)).set _ _ _ (by decide)).set _ _ _ (by decide)).set _ _ _ (by decide)).set _ _ _
      (by decide)

theorem answer_ends (m : Mem n c size) (status : UInt64) :
    (answer m status).now.work 3104 = status ∧ Step m (answer m status) 0 (· = 3104) :=
  ⟨by word, Step.refl.set _ _ _ (by decide)⟩

/-- What is left of a block, by its kind. `d` is what the specification makes of the whole block. -/
def Part (input : List UInt8) (capacity : Nat) (work : Nat → UInt64)
    (i count mode left distance : UInt64) (out : Array UInt8) (rest : Bits) (d : Decoded) : Prop :=
  mode = 0 ∧ left = 0 ∧ distance = 0 ∧ d = (out, .ok rest) ∨
  mode = 1 ∧ (left.toNat = 0 ∨ 1 ≤ distance.toNat ∧ distance.toNat ≤ out.size) ∧
    out.size + left.toNat ≤ capacity ∧
    (∃ codes, HasTables work codes ∧
      d = readItems codes capacity rest (copyMatch out distance.toNat left.toNat)) ∨
  mode = 2 ∧ count = 0 ∧ i.toNat + left.toNat ≤ input.length ∧ out.size + left.toNat ≤ capacity ∧
    d = (out ++ ((input.drop i.toNat).take left.toNat).toArray,
      .ok (bitsOf (input.drop (i.toNat + left.toNat))))

/-- What the work area says after `out`, with `rest` still to be read. -/
def At (input : List UInt8) (capacity : Nat) (work : Nat → UInt64) (out : Array UInt8)
    (rest : Bits) (d : Decoded) : Prop :=
  ∃ i buf count o mode left distance, Kept work i buf count o mode left distance ∧
    o.toNat = out.size ∧ Buffer input i buf count rest ∧
    Part input capacity work i count mode left distance out rest d

/-- What going on with a block leaves, from memory whose other words were `words`. `d` is what the
specification makes of the block, `stop` where the call ends. The work is counted: a bit of input pays
for 128 rounds and a byte of output for 2. At first `bits` bits were left. At least `least` go if the
block ends. -/
def Left (input : List UInt8) (old : Nat → UInt8) (first : Nat) (d : Decoded) (stop a b bits least : Nat)
    (words : Nat → UInt64) (m : Mem n c size) : Prop :=
  (∀ j, ¬ Scratch j → m.now.work j = words j) ∧ ∃ out rest, Holds old first m out ∧
    out.size ≤ stop ∧ rest.length ≤ bits ∧
    m.rounds + 128 * rest.length + a ≤ b + 2 * out.size + 32 ∧
    (m.now.work 3104 = going ∧ m.rounds + 128 * rest.length + a ≤ b + 2 * out.size ∧
        rest.length + least ≤ bits ∧ d = (out, .ok rest) ∧
        (∃ i buf count, Kept m.now.work i buf count (.ofNat out.size) 0 0 0 ∧
          Buffer input i buf count rest) ∨
      m.now.work 3104 = 1 ∧ out.size = stop ∧ stop < d.1.size ∧
        At input c.toNat m.now.work out rest d ∨
      ∃ why, refusalOf (m.now.work 3104) = some why ∧ d = (out, .error why))

end LeanGz.Core.Inflate
