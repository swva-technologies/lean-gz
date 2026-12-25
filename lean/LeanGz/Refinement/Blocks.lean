-- SPDX-License-Identifier: MIT
import LeanGz.Refinement.State

/-!
# Stored blocks, and the headers of the simple kinds

`goOnStored_ends`: going on in a stored block copies its bytes, up to the call's limit.
`headerStored_ends` and `headerFixed_ends`: the headers of stored blocks and of blocks with the fixed
codes leave the state that the block starts from, or the specification's refusal.
-/

namespace LeanGz.Core.Inflate

open Codes (size Step Built lengthsIn)

variable {n c : UInt64} {input : List UInt8} {old : Nat → UInt8} {first : Nat} {d : Decoded}
  {stop : UInt64} {a b : Nat}

/-! ## Going on in a stored block -/

theorem Buffer.byte {i buf : UInt64} {rest : Bits} (h : Buffer input i buf 0 rest) :
    rest = bitsOf (input.drop i.toNat) := by
  rw [h.place, bitsOf_drop]; rfl

theorem append_take (out : Array UInt8) (l : List UInt8) (j k : Nat) :
    out ++ (l.take j).toArray ++ ((l.drop j).take k).toArray = out ++ (l.take (j + k)).toArray := by
  rw [Array.append_assoc, List.append_toArray, ← List.take_add]

theorem goOnStored_ends (t : Input n) (output : Output c) (m : Mem n c size)
    (hc : stop.toNat ≤ c.toNat) {out : Array UInt8} {rest : Bits}
    (hold : Holds old first m out) (room : out.size ≤ stop.toNat) (status : m.now.work 3104 = going)
    (hat : At t.bytes c.toNat m.now.work out rest d) (mode : m.now.work 3110 = 2)
    (paid : m.rounds + 128 * rest.length + a ≤ b + 4 * out.size) :
    Left t.bytes old first d stop.toNat a b rest.length 0 m.now.work
      (goOnStored t output stop m hc) := by
  obtain ⟨i, buf, count, o, mode', left, distance, hk, ho, hb, hpart⟩ := hat
  rw [hk.mode] at mode
  subst mode
  rcases hpart with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h0, hi, hroom, goal⟩
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · subst h0
    have hrest := hb.byte
    have hn := t.sized
    have := n.toNat_lt
    have := c.toNat_lt
    unfold goOnStored
    simp only [Mem.withWork_eq]
    rw [show (inputAt : UInt64).toNat = 3107 from rfl, show (writtenAt : UInt64).toNat = 3106 from rfl,
      show (leftAt : UInt64).toNat = 3111 from rfl]
    have s0 : Step m (((m.noteWork inputAt (by decide)).noteWork writtenAt (by decide)).noteWork leftAt
        (by decide)) 0 (fun _ => False) := ((Step.refl.note _ _).note _ _).note _ _
    simp only [Mem.now_noteWork, hk.i, hk.o, hk.left]
    generalize ((m.noteWork inputAt _).noteWork writtenAt _).noteWork leftAt _ = m1 at s0 ⊢
    have en := sub_toNat (x := n) (y := i) (by omega)
    have es := sub_toNat (x := stop) (y := o) (by omega)
    have hguard : i ≤ n ∧ left ≤ n - i ∧ o ≤ stop := by
      refine ⟨?_, ?_, ?_⟩ <;> rw [UInt64.le_iff_toNat_le] <;> omega
    rw [dif_pos hguard]
    have hold1 := hold.step s0
    have r1 := s0.rounds
    have same1 : ∀ j, ¬ Scratch j → m1.now.work j = m.now.work j := fun j _ => s0.same j (fun h => h)
    have status1 := (s0.same 3104 (fun h => h)).trans status
    have len : ∀ j, (bitsOf (t.bytes.drop j)).length = 8 * (t.bytes.length - j) := fun j => by
      rw [length_bitsOf, List.length_drop]
    have lrest := len i.toNat
    rw [← hrest] at lrest
    by_cases hl : left ≤ stop - o
    · have hl' : left.toNat ≤ (stop - o).toNat := hl
      rw [dif_pos hl]
      have r := copyInput_ends t output left i o m1 (by constructor <;> omega)
      dsimp only
      generalize copyInput t output left i o m1 _ = m2 at r ⊢
      rw [ho] at r
      have rr := r.rounds
      have h2 := hold1.append (by omega) r
      have ei : (i + left).toNat = i.toNat + left.toNat := toNat_add_of_le (z := n) (by omega)
      have eo : (o + left).toNat = o.toNat + left.toNat := toNat_add_of_le (z := c) (by omega)
      obtain ⟨k1, k2⟩ := keep_ends m2 (i + left) 0 0 (o + left) 0 0 0
      have kr := k2.rounds
      have es2 : (out ++ ((t.bytes.drop i.toNat).take left.toNat).toArray).size =
          out.size + left.toNat := by
        simp only [Array.size_append, List.size_toArray, List.length_take, List.length_drop]; omega
      have lrest2 := len (i.toNat + left.toNat)
      refine ⟨fun j hj => ?_, _, _, h2.step k2, by omega, ?_, ?_, .inl ⟨?_, ?_, ?_, goal, _, _, _, ?_, ?_⟩⟩
      · rw [k2.same j fun e => hj (.inr (.inr (by omega))), r.work]; exact same1 j hj
      · omega
      · omega
      · rw [k2.same _ (by decide), r.work]; exact status1
      · omega
      · omega
      · rw [es2, ← ho, ← eo, UInt64.ofNat_toNat]; exact k1
      · rw [← ei]; exact Buffer.empty (by omega)
    · have hl' : ¬ left.toNat ≤ (stop - o).toNat := hl
      rw [dif_neg hl]
      have r := copyInput_ends t output (stop - o) i o m1 (by constructor <;> omega)
      dsimp only
      generalize copyInput t output (stop - o) i o m1 _ = m2 at r ⊢
      rw [ho] at r
      have rr := r.rounds
      have h2 := hold1.append (by omega) r
      have ei : (i + (stop - o)).toNat = i.toNat + (stop - o).toNat :=
        toNat_add_of_le (z := n) (by omega)
      have elen := sub_toNat (x := left) (y := stop - o) (by omega)
      obtain ⟨k1, k2⟩ := keep_ends m2 (i + (stop - o)) 0 0 stop 2 (left - (stop - o)) 0
      obtain ⟨h1, h3⟩ := answer_ends (keep m2 (i + (stop - o)) 0 0 stop 2 (left - (stop - o)) 0) 1
      have s := (k2.mono (s' := fun j => 3104 ≤ j ∧ j ≤ 3112) (by omega)).trans
        (h3.mono (s' := fun j => 3104 ≤ j ∧ j ≤ 3112) (by omega))
      have kr := s.rounds
      have es2 : (out ++ ((t.bytes.drop i.toNat).take (stop - o).toNat).toArray).size =
          out.size + (stop - o).toNat := by
        simp only [Array.size_append, List.size_toArray, List.length_take, List.length_drop]; omega
      have lrest2 := len (i + (stop - o)).toNat
      refine ⟨fun j hj => ?_, _, _, h2.step s, by omega, ?_, ?_, .inr (.inl ⟨h1, by omega, ?_,
        _, _, _, _, _, _, _, k1.congr fun j _ _ => h3.same j (by omega), by omega,
        Buffer.empty (by omega), .inr (.inr ⟨rfl, rfl, by omega, by omega, ?_⟩)⟩)⟩
      · rw [s.same j fun e => hj (.inr (.inr e)), r.work]; exact same1 j hj
      · omega
      · omega
      · rw [goal]
        simp only [Array.size_append, List.size_toArray, List.length_take, List.length_drop]; omega
      · rw [goal, ei, ← List.drop_drop, append_take, elen]
        congr 3 <;> [skip; congr 1] <;> [congr 1; skip] <;> omega

/-! ## Headers -/

/-- What the work area holds from one block to the next, beside the state: the bases, the end of the
input, and the tables of the fixed codes if the flag says so. -/
structure Lasting (input : List UInt8) (work : Nat → UInt64) : Prop where
  /-- The bases. -/
  bases : Bases work
  /-- The end of the input. -/
  tail : Tail work input
  /-- The flag. -/
  fixed : work 3114 = 1 → HasTables work fixedCodes

/-- The rounds set aside for building the tables of the fixed codes, while they are not there. -/
def owed (work : Nat → UInt64) : Nat := if work 3114 = 1 then 0 else 2525

/-- What reading a header leaves, where `whole` is what the specification makes of all that follows. `a`,
`b` and `bits` are as in `Left`. -/
def Opened (input : List UInt8) (old : Nat → UInt8) (first : Nat) (out : Array UInt8) (whole : Decoded)
    (last : UInt64) (a b bits : Nat) (m : Mem n c size) : Prop :=
  Holds old first m out ∧ ∃ rest, rest.length ≤ bits ∧
    (m.now.work 3104 = going ∧ Lasting input m.now.work ∧ m.now.work 3113 = last ∧
        m.rounds + owed m.now.work + 128 * rest.length + a ≤ b + 4 * out.size ∧
        (∃ d, At input c.toNat m.now.work out rest d ∧ whole = afterBlock c.toNat (last ≠ 0) d) ∧
        (m.now.work 3110 = 1 ∨ m.now.work 3110 = 2 ∧ rest.length + 32 ≤ bits) ∨
      m.rounds + 128 * rest.length + a ≤ b + 4 * out.size + 2500 ∧
        ∃ why, refusalOf (m.now.work 3104) = some why ∧ whole = (out, .error why))

end LeanGz.Core.Inflate
