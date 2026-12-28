-- SPDX-License-Identifier: MIT
import LeanGz.Inflate.Refinement.State

/-!
# The symbols of a block

`goOnCompressed_ends`: going on in a compressed block does what the specification's `readItems` does,
up to the call's limit.
-/

namespace LeanGz.Core.Inflate

open LeanGz.Core.Codes (size Step Built read_spec)

variable {n c : UInt64} {input : List UInt8} {old : Nat → UInt8} {first : Nat} {d : Decoded}
  {stop : UInt64} {a b bits : Nat} {words : Nat → UInt64} {codes : LeanGz.Codes}

/-- In the middle of a block, with `slack` rounds not paid for yet. -/
structure Middle (input : List UInt8) (old : Nat → UInt8) (first : Nat) (d : Decoded)
    (stop : UInt64) (a b bits : Nat) (words : Nat → UInt64) (codes : LeanGz.Codes) (slack : Nat)
    (o : UInt64) (m : Mem n c size) (out : Array UInt8) (rest : Bits) : Prop where
  /-- `o` bytes are out. -/
  written : o.toNat = out.size
  /-- They are not too many. -/
  room : out.size ≤ stop.toNat
  /-- They are in memory. -/
  holds : Holds old first m out
  /-- The other words are as they were. -/
  same : ∀ j, ¬ Scratch j → m.now.work j = words j
  /-- There is no answer yet. -/
  status : m.now.work 3104 = going
  /-- What the specification still does. -/
  goal : d = readItems codes c.toNat rest out
  /-- No bit comes back. -/
  fewer : rest.length ≤ bits
  /-- The work so far is paid for. -/
  paid : m.rounds + 128 * rest.length + a ≤ b + 2 * out.size + slack

theorem Middle.step {slack slack' k : Nat} {o : UInt64} {m m' : Mem n c size} {out : Array UInt8}
    {rest : Bits} {s : Nat → Prop}
    (h : Middle input old first d stop a b bits words codes slack o m out rest) (hs : Step m m' k s)
    (hk : slack + k ≤ slack') (h1 : ∀ j, s j → Scratch j) (h2 : ¬ s 3104) :
    Middle input old first d stop a b bits words codes slack' o m' out rest where
  written := h.written
  room := h.room
  holds := h.holds.step hs
  same j hj := (hs.same j fun h => hj (h1 j h)).trans (h.same j hj)
  status := (hs.same _ h2).trans h.status
  goal := h.goal
  fewer := h.fewer
  paid := by have := h.paid; rw [hs.rounds]; omega

/-- Stops with a refusal. -/
theorem Middle.refuse {slack : Nat} {o : UInt64} {m : Mem n c size} {out : Array UInt8}
    {rest : Bits} {least : Nat}
    (h : Middle input old first d stop a b bits words codes slack o m out rest)
    (hs : slack ≤ 32) {status : UInt64} {why : Refusal} (hw : refusalOf status = some why)
    (hd : readItems codes c.toNat rest out = (out, .error why)) :
    Left input old first d stop.toNat a b bits least words (answer m status) := by
  obtain ⟨h1, h2⟩ := answer_ends m status
  have := h.paid
  refine ⟨fun j hj => (h2.same j fun e => hj (.inr (.inr (by omega)))).trans (h.same j hj), out, rest,
    h.holds.step h2, h.room, h.fewer, ?_, .inr (.inr ⟨why, by rw [h1]; exact hw, h.goal.trans hd⟩)⟩
  rw [h2.rounds]; omega

theorem scratch_keep {j : Nat} (h : 3106 ≤ j ∧ j ≤ 3112) : Scratch j := .inr (.inr (by omega))

/-- Stops because the call may write no more. -/
theorem Middle.more {slack : Nat} {o i buf count left distance : UInt64} {m : Mem n c size}
    {out : Array UInt8} {rest : Bits} {least : Nat}
    (holds : Holds old first m out) (written : o.toNat = out.size) (full : out.size = stop.toNat)
    (same : ∀ j, ¬ Scratch j → m.now.work j = words j) (fewer : rest.length ≤ bits)
    (paid : m.rounds + 128 * rest.length + a ≤ b + 2 * out.size + slack) (hs : slack ≤ 32)
    (hb : Buffer input i buf count rest) (tables : HasTables words codes)
    (hd : left.toNat = 0 ∨ 1 ≤ distance.toNat ∧ distance.toNat ≤ out.size)
    (hc : out.size + left.toNat ≤ c.toNat)
    (goal : d = readItems codes c.toNat rest (copyMatch out distance.toNat left.toNat))
    (longer : stop.toNat < d.1.size) :
    Left input old first d stop.toNat a b bits least words
      (answer (keep m i buf count o 1 left distance) 1) := by
  obtain ⟨k1, k2⟩ := keep_ends m i buf count o 1 left distance
  obtain ⟨h1, h2⟩ := answer_ends (keep m i buf count o 1 left distance) 1
  have s := (k2.mono (s' := fun j => 3104 ≤ j ∧ j ≤ 3112) (by omega)).trans
    (h2.mono (s' := fun j => 3104 ≤ j ∧ j ≤ 3112) (by omega))
  refine ⟨fun j hj => (s.same j fun e => hj (.inr (.inr e))).trans (same j hj), out, rest,
    holds.step s, by omega, fewer, by rw [s.rounds]; omega, .inr (.inl ⟨h1, full, longer,
      i, buf, count, o, 1, left, distance, ?_, written, hb, .inr (.inl ⟨rfl, hd, hc, codes, ?_, goal⟩)⟩)⟩
  · exact k1.congr fun j _ _ => h2.same j (by omega)
  · refine tables.congr fun j h3 h4 h5 => ?_
    rw [s.same j (by omega), same j (by unfold Scratch; omega)]

/-- What the loop over symbols keeps. -/
def Turn (input : List UInt8) (old : Nat → UInt8) (first : Nat) (d : Decoded) (stop : UInt64)
    (a b bits : Nat) (words : Nat → UInt64) (codes : LeanGz.Codes) (left i buf count o : UInt64)
    (m : Mem n c size) : Prop :=
  ∃ out rest, Middle input old first d stop a b bits words codes 0 o m out rest ∧
    Buffer input i buf count rest ∧ stop.toNat + 1 ≤ left.toNat + out.size

/-- What a round of it does. -/
def TurnEnds (input : List UInt8) (old : Nat → UInt8) (first : Nat) (d : Decoded) (stop : UInt64)
    (a b bits : Nat) (words : Nat → UInt64) (codes : LeanGz.Codes) {known : Known} {left : UInt64} :
    Round n c size known (Mem n c size) left → Prop
  | .again i buf count o m _ =>
    Turn input old first d stop a b bits words codes left i buf count o m
  | .stop m => Left input old first d stop.toNat a b bits 1 words m

/-- **One literal or match.** -/
theorem item_ends {left : UInt64} (enough : Bool) (output : Output c) (i buf count o : UInt64)
    (m : Mem n c size) (hc : stop.toNat ≤ c.toNat) (h) {out : Array UInt8} {rest : Bits}
    (mid : Middle input old first d stop a b bits words codes 1 o m out rest)
    (hw : Window input 56 i buf count rest) (he : enough = true → 56 ≤ count.toNat)
    (hbase : Bases words) (tables : HasTables words codes)
    (hleft : stop.toNat ≤ left.toNat + out.size) :
    TurnEnds input old first d stop a b bits words codes
      (item (left := left) enough output i buf count o m hc h) := by
  have hcs := c.toNat_lt
  have tab := tables
  obtain ⟨ll, dl, rfl, l1, d1, l2, d2, l3, d3, l4, d4⟩ := tab
  have keepsame : ∀ j, j < 2720 → j ≠ 2048 → j ≠ 2640 → m.now.work j = words j :=
    fun j h1 h2 h3 => mid.same j (by unfold Scratch; omega)
  obtain ⟨entry, m1, k, er, hr, _, hk, s1⟩ := read_spec 2047 buf rest m Codes.literals
    (by decide) l1 (.inl l2) l3
    (l4.congr l3 (fun j _ _ => keepsame j (by omega) (by omega) (by omega))
      (fun j _ _ => keepsame j (by omega) (by omega) (by omega)))
    (fun j hj => hw.exact_ j (by omega))
  rw [show (11 : UInt64).toNat = 11 from rfl] at hk
  rw [show (2048 : UInt64).toNat = 2048 from rfl] at s1
  have mid1 := mid.step s1 (slack' := 5) (by omega) (fun j e => .inl e) (by decide)
  unfold item
  rw [er]
  have eb := and_15 entry
  have es := shift_4 entry
  have hb15 : entry.toNat % 16 < 16 := Nat.mod_lt _ (by decide)
  have ht := hw.there (entry.toNat % 16) (by omega)
  have refuse : ∀ {status why}, refusalOf status = some why →
      readItem ⟨codeOf ll, codeOf dl⟩ rest = .error why →
      Left input old first d stop.toNat a b bits 1 words (answer m1 status) := fun h1 h2 =>
    mid1.refuse (by decide) h1 (by rw [readItems_eq, h2])
  by_cases h0 : entry = 0
  · rw [ite_eq_left h0]
    exact refuse (why := .badSymbol) rfl (by rw [readItem, hr, ite_eq_left (by rw [h0]; rfl)])
  have h0' : entry.toNat ≠ 0 := fun e => h0 (UInt64.toNat_inj.mp e)
  rw [ite_eq_right h0]
  rw [ite_eq_right h0'] at hr
  dsimp only
  rw [lacks_eq he (by omega), eb]
  by_cases hc1 : count.toNat < entry.toNat % 16
  · simp only [hc1, decide_true, ite_true]
    exact refuse (why := .truncated) rfl (by rw [readItem, hr, ite_eq_left (ht.mpr hc1)])
  simp only [hc1, decide_false, ite_false, Bool.false_eq_true]
  rw [ite_eq_right fun h => hc1 (ht.mp h)] at hr
  have shorter := Code.read_shorter hr
  have w1 := hw.drop (k := entry &&& 15) (by omega) (ready' := 33) (by omega)
  have ec1 := sub_toNat (x := count) (y := entry &&& 15) (by omega)
  have he1 : enough = true → 33 ≤ (count - (entry &&& 15)).toNat := fun h => by
    have := he h; omega
  rw [eb] at w1
  generalize buf >>> (entry &&& 15) = buf1 at w1 ⊢
  generalize count - (entry &&& 15) = count1 at w1 he1 ⊢
  generalize rest.drop (entry.toNat % 16) = rest1 at hr shorter w1 ⊢
  have written := mid1.written
  have room := mid1.room
  have paid := mid1.paid
  have fewer := mid1.fewer
  have goal := mid1.goal
  by_cases hlit : entry < 4096
  · have hlit' : entry.toNat < 4096 := hlit
    rw [ite_eq_left hlit]
    have hitem : readItem ⟨codeOf ll, codeOf dl⟩ rest =
        .ok (.literal (entry >>> 4).toUInt8, rest1) := by
      rw [readItem, hr]
      dsimp only
      rw [ite_eq_left (by omega), ← es]
      congr 3
    rw [readItems_eq, hitem] at goal
    dsimp only at goal
    by_cases hlt : o < stop
    · have hlt' : o.toNat < stop.toNat := hlt
      rw [dite_eq_left hlt]
      rw [ite_eq_right (by omega)] at goal
      have eo : (o + 1).toNat = o.toNat + 1 :=
        toNat_add_of_le (z := stop) (by simp only [UInt64.reduceToNat]; omega)
      refine ⟨out.push (entry >>> 4).toUInt8, rest1, ⟨?_, ?_, mid1.holds.byte _ _ _ _ written,
        by rw [Mem.work_putByte]; exact mid1.same, by rw [Mem.work_putByte]; exact mid1.status, goal,
        by omega, ?_⟩, w1.toBuffer, ?_⟩
      · rw [Array.size_push]; omega
      · rw [Array.size_push]; omega
      · rw [Array.size_push, Mem.rounds_putByte]
        omega
      · rw [Array.size_push]; omega
    · have hge : stop.toNat ≤ o.toNat := Nat.le_of_not_lt hlt
      rw [dite_eq_right hlt]
      by_cases hsc : stop < c
      · have hsc' : stop.toNat < c.toNat := hsc
        rw [ite_eq_left hsc]
        rw [ite_eq_right (by omega)] at goal
        refine Middle.more (codes := ⟨codeOf ll, codeOf dl⟩) mid1.holds written (by omega) mid1.same
          fewer paid (by decide) hw.toBuffer tables (.inl rfl) (by simp only [UInt64.toNat_zero]; omega)
          mid1.goal ?_
        have := (readItems_extends ⟨codeOf ll, codeOf dl⟩ c.toNat rest1
          (out.push (entry >>> 4).toUInt8)).1
        rw [← goal, Array.size_push] at this
        omega
      · have hsc' : c.toNat ≤ stop.toNat := Nat.le_of_not_lt hsc
        rw [ite_eq_right hsc]
        refine mid1.refuse (why := .outputFull) (by decide) rfl ?_
        rw [readItems_eq, hitem]
        exact ite_eq_left (by omega)
  · have hlit' : ¬ entry.toNat < 4096 := hlit
    rw [ite_eq_right hlit]
    by_cases hend : entry >>> 4 = 256
    · rw [ite_eq_left hend]
      have hend' : entry.toNat / 16 = 256 := by rw [← es, hend]; rfl
      have hitem : readItem ⟨codeOf ll, codeOf dl⟩ rest = .ok (.finish, rest1) := by
        rw [readItem, hr]
        dsimp only
        rw [ite_eq_right (by omega), ite_eq_left hend']
      rw [readItems_eq, hitem] at goal
      obtain ⟨k1, k2⟩ := keep_ends m1 i buf1 count1 o 0 0 0
      have k0 : (keep m1 i buf1 count1 o 0 0 0).rounds = m1.rounds := k2.rounds
      refine ⟨fun j hj => (k2.same j fun e => hj (scratch_keep e)).trans (mid1.same j hj), out, rest1,
        mid1.holds.step k2, room, by omega, by omega, .inl ⟨?_, by omega, by omega, goal, ?_⟩⟩
      · rw [k2.same _ (by decide)]; exact mid1.status
      · rw [← written, UInt64.ofNat_toNat]
        exact ⟨i, buf1, count1, k1, w1.toBuffer⟩
    · have hend' : entry.toNat / 16 ≠ 256 := fun e => hend (UInt64.toNat_inj.mp (es.trans e))
      rw [ite_eq_right hend]
      have base1 : Bases m1.now.work := by
        constructor
        · intro k e hk'
          have := (List.getElem?_eq_some_iff.mp hk').1
          have : k < 29 := this
          rw [mid1.same _ (by unfold Scratch; omega)]; exact hbase.lengths k e hk'
        · intro k e hk'
          have := (List.getElem?_eq_some_iff.mp hk').1
          have : k < 30 := this
          rw [mid1.same _ (by unfold Scratch; omega)]; exact hbase.distances k e hk'
      have hitem : readItem ⟨codeOf ll, codeOf dl⟩ rest = readCopy (codeOf dl) (entry.toNat / 16) rest1 := by
        rw [readItem, hr]
        dsimp only
        rw [ite_eq_right (by omega), ite_eq_right hend']
      obtain ⟨m2, k', hk', s2, hcase⟩ := readMatch_ends enough (entry >>> 4 - 257) m1
        (fun why m => (Round.stop (answer m why) : Round n c size (Under stop) (Mem n c size) left))
        (fun length distance buf count m =>
          if hd : 1 ≤ distance ∧ distance ≤ o then
            have es := sub_toNat h
            if hl : length ≤ stop - o then
              have hl : length.toNat ≤ (stop - o).toNat := hl
              .again i buf count (o + length) (copyBack output o distance length m hd (by omega)) (by
                rw [Under, toNat_add_of_le (z := stop) (by omega)]; omega)
            else if c - o < length then .stop (answer m 9)
            else .stop (answer (keep (copyBack output o distance (stop - o) m hd (by omega))
              i buf count stop 1 (length - (stop - o)) distance) 1)
          else .stop (answer m 8)) (s := entry.toNat / 16) (by
            rw [sub_toNat (y := 257) (by simp only [UInt64.reduceToNat]; omega), es]; rfl)
        w1 he1 base1 d1 d2 d3
        (d4.congr d3 (fun j _ _ => mid1.same j (by unfold Scratch; omega))
          (fun j _ _ => mid1.same j (by unfold Scratch; omega)))
      have mid2 := mid1.step s2 (slack' := 12) (by omega) (fun j e => .inr (.inl e)) (by decide)
      rcases hcase with ⟨why, code, e1, e2, e3⟩ |
        ⟨length, distance, buf2, count2, rest2, e1, e2, e3, e4, e5, e6, e7⟩
      · rw [e3]
        exact mid2.refuse (by decide) e2 (by rw [readItems_eq, hitem, e1])
      · rw [e7]
        rw [e1] at hitem
        have goal2 := mid2.goal
        rw [readItems_eq, hitem] at goal2
        dsimp only at goal2
        have paid2 := mid2.paid
        have esub := sub_toNat h
        by_cases hd : 1 ≤ distance ∧ distance ≤ o
        · have hd' : 1 ≤ distance.toNat ∧ distance.toNat ≤ o.toNat := hd
          rw [dite_eq_left hd]
          rw [ite_eq_right (by omega)] at goal2
          by_cases hl : length ≤ stop - o
          · have hl' : length.toNat ≤ (stop - o).toNat := hl
            rw [dite_eq_left hl]
            rw [ite_eq_right (by omega)] at goal2
            have r := copyBack_ends output o distance length m2 hd' (by omega)
            have eo : (o + length).toNat = o.toNat + length.toNat :=
              toNat_add_of_le (z := stop) (by omega)
            dsimp only
            generalize copyBack output o distance length m2 _ _ = m3 at r ⊢
            rw [written] at r
            have rr := r.rounds
            refine ⟨_, rest2, ⟨?_, ?_, mid2.holds.copy hd'.1 (by omega) r, ?_, ?_, goal2, by omega, ?_⟩,
              e2, ?_⟩
            · rw [copyMatch_size]; omega
            · rw [copyMatch_size]; omega
            · intro j hj; rw [r.work]; exact mid2.same j hj
            · rw [r.work]; exact mid2.status
            · rw [copyMatch_size]; omega
            · rw [copyMatch_size]; omega
          · have hl' : ¬ length.toNat ≤ (stop - o).toNat := hl
            have ec := sub_toNat (x := c) (y := o) (by omega)
            rw [dite_eq_right hl]
            by_cases hfull : c - o < length
            · have hfull' : (c - o).toNat < length.toNat := hfull
              rw [ite_eq_left hfull]
              refine mid2.refuse (why := .outputFull) (by decide) rfl ?_
              rw [readItems_eq, hitem]
              dsimp only
              rw [ite_eq_right (by omega), ite_eq_left (by omega)]
            · have hfull' : length.toNat ≤ (c - o).toNat := Nat.le_of_not_lt hfull
              rw [ite_eq_right hfull]
              rw [ite_eq_right (by omega)] at goal2
              have r := copyBack_ends output o distance (stop - o) m2 hd' (by omega)
              generalize copyBack output o distance (stop - o) m2 _ _ = m3 at r ⊢
              rw [written] at r
              have rr := r.rounds
              have elen := sub_toNat (x := length) (y := stop - o) (by omega)
              refine Middle.more (codes := ⟨codeOf ll, codeOf dl⟩) (rest := rest2) (slack := 12)
                (mid2.holds.copy hd'.1 (by omega) r) ?_ ?_
                (fun j hj => by rw [r.work]; exact mid2.same j hj) (by omega) ?_ (by decide) e2
                tables (.inr ⟨hd'.1, ?_⟩) ?_ ?_ ?_
              · rw [copyMatch_size]; omega
              · rw [copyMatch_size]; omega
              · rw [copyMatch_size]; omega
              · rw [copyMatch_size]; omega
              · rw [copyMatch_size]; omega
              · rw [copyMatch_add, show (stop - o).toNat + (length - (stop - o)).toNat = length.toNat by
                  omega]
                exact goal2
              · have := (readItems_extends ⟨codeOf ll, codeOf dl⟩ c.toNat rest2
                  (copyMatch out distance.toNat length.toNat)).1
                rw [← goal2, copyMatch_size] at this
                omega
        · have hd' : ¬ (1 ≤ distance.toNat ∧ distance.toNat ≤ o.toNat) := hd
          rw [dite_eq_right hd]
          refine mid2.refuse (why := .distanceTooFar) (by decide) rfl ?_
          rw [readItems_eq, hitem]
          exact ite_eq_left (by omega)

/-- **Symbols**, from the middle of a block. -/
theorem symbols_ends (t : Input n) (output : Output c) (i buf count o : UInt64) (m : Mem n c size)
    (hs : c.toNat < 2 ^ 63) (hc : stop.toNat ≤ c.toNat) (h) {out : Array UInt8} {rest : Bits}
    (mid : Middle t.bytes old first d stop a b bits words codes 0 o m out rest)
    (hb : Buffer t.bytes i buf count rest) (hbase : Bases words) (htail : Tail words t.bytes)
    (tables : HasTables words codes) :
    Left t.bytes old first d stop.toNat a b bits 1 words
      (symbols t output stop i buf count o m hc h) := by
  unfold symbols
  have es := sub_toNat h
  have hw := mid.written
  have := stop.toNat_lt
  refine loop_rule (Turn t.bytes old first d stop a b bits words codes)
    (Left t.bytes old first d stop.toNat a b bits 1 words) ?_ ?_ h ⟨out, rest, mid, hb, ?_⟩
  · rintro left i buf count o m h0 h ⟨out, rest, mid, hb, hl⟩
    have e := toNat_pred h0
    have mid1 : Middle t.bytes old first d stop a b bits words codes 1 o m.tick out rest :=
      mid.step (Step.refl (s := fun _ => False)).tick (Nat.le_refl _) (fun _ h => h.elim) (fun h => h)
    have goes : ∀ {enough : Bool} {i buf count : UInt64} {m' : Mem n c size},
        Window t.bytes 56 i buf count rest → (enough = true → 56 ≤ count.toNat) →
        Step m.tick m' 0 (fun _ => False) →
        TurnEnds t.bytes old first d stop a b bits words codes
          (item (left := left - 1) enough output i buf count o m' hc h) := fun hw he hs =>
      item_ends _ output _ _ _ o _ hc h (mid1.step hs (by omega) (fun _ h => h.elim) (fun h => h))
        hw he hbase tables (by omega)
    by_cases hi : i < safe n
    · rw [dite_eq_left hi]
      obtain ⟨i', buf', count', m', e1, h1, h2, h3⟩ := refillWord_ends t i buf count m.tick (safe_le hi) hb
      rw [e1]
      have g := goes h1 (enough := true) (fun _ => h2) h3
      generalize item _ _ _ _ _ _ _ _ _ = r at g ⊢
      cases r <;> exact g
    · rw [dite_eq_right hi]
      obtain ⟨i', buf', count', m', e1, h1, h3⟩ := refillEnd_ends t.bytes t.sized i buf count m.tick hi hb
        (fun j h1 h2 => by rw [mid1.same _ (by unfold Scratch; omega)]; exact htail j h1 h2)
      rw [e1]
      have g := goes h1 (enough := false) (fun h => by cases h) h3
      generalize item _ _ _ _ _ _ _ _ _ = r at g ⊢
      cases r <;> exact g
  · rintro i buf count o m h ⟨out, rest, mid, hb, hl⟩
    have := mid.room
    simp only [UInt64.toNat_zero] at hl
    omega
  · rw [toNat_add_of_le (z := 0xffffffffffffffff) (by
      rw [es]; simp only [UInt64.reduceToNat]; omega), es, UInt64.toNat_one]
    omega

/-- **Going on in a compressed block.** -/
theorem goOnCompressed_ends (t : Input n) (output : Output c) (m : Mem n c size)
    (hs : c.toNat < 2 ^ 63) (hc : stop.toNat ≤ c.toNat) {out : Array UInt8} {rest : Bits}
    (hold : Holds old first m out) (room : out.size ≤ stop.toNat) (status : m.now.work 3104 = going)
    (hat : At t.bytes c.toNat m.now.work out rest d) (mode : m.now.work 3110 = 1)
    (hbase : Bases m.now.work) (htail : Tail m.now.work t.bytes)
    (paid : m.rounds + 128 * rest.length + a ≤ b + 2 * out.size) :
    Left t.bytes old first d stop.toNat a b rest.length 1 m.now.work
      (goOnCompressed t output stop m hc) := by
  obtain ⟨i, buf, count, o, mode', left, distance, hk, ho, hb, hpart⟩ := hat
  rw [hk.mode] at mode
  subst mode
  rcases hpart with ⟨h, _⟩ | ⟨_, hd, hroom, codes, tables, goal⟩ | ⟨h, _⟩
  · exact absurd h (by decide)
  · unfold goOnCompressed withBits
    simp only [Mem.withWork_eq]
    rw [show (inputAt : UInt64).toNat = 3107 from rfl, show (bufferAt : UInt64).toNat = 3108 from rfl,
      show (countAt : UInt64).toNat = 3109 from rfl, show (writtenAt : UInt64).toNat = 3106 from rfl,
      show (leftAt : UInt64).toNat = 3111 from rfl, show (distanceAt : UInt64).toNat = 3112 from rfl]
    have s0 : Step m ((((((m.noteWork inputAt (by decide)).noteWork bufferAt (by decide)).noteWork
        countAt (by decide)).noteWork writtenAt (by decide)).noteWork leftAt (by decide)).noteWork
        distanceAt (by decide)) 0 (fun _ => False) :=
      (((((Step.refl.note _ _).note _ _).note _ _).note _ _).note _ _).note _ _
    simp only [Mem.now_noteWork, hk.i, hk.buf, hk.count, hk.o, hk.left, hk.distance]
    generalize (((((m.noteWork inputAt _).noteWork bufferAt _).noteWork countAt _).noteWork
      writtenAt _).noteWork leftAt _).noteWork distanceAt _ = m1 at s0 ⊢
    have h : o.toNat ≤ stop.toNat := by omega
    rw [dite_eq_left (show o ≤ stop from h)]
    have hold1 := hold.step s0
    have r1 := s0.rounds
    have same1 : ∀ j, ¬ Scratch j → m1.now.work j = m.now.work j := fun j _ => s0.same j (fun h => h)
    have status1 := (s0.same 3104 (fun h => h)).trans status
    by_cases h0 : left = 0
    · rw [ite_eq_left h0]
      subst h0
      exact symbols_ends t output i buf count o m1 hs hc h ⟨ho, room, hold1, same1, status1, goal,
        Nat.le_refl _, by omega⟩ hb hbase htail tables
    · have h0' : left.toNat ≠ 0 := fun e => h0 (UInt64.toNat_inj.mp e)
      have hd' : 1 ≤ distance.toNat ∧ distance.toNat ≤ o.toNat := by omega
      have es := sub_toNat h
      rw [ite_eq_right h0, dite_eq_left (show 1 ≤ distance ∧ distance ≤ o from hd')]
      by_cases hl : left ≤ stop - o
      · have hl' : left.toNat ≤ (stop - o).toNat := hl
        rw [dite_eq_left hl]
        have r := copyBack_ends output o distance left m1 hd' (by omega)
        have eo : (o + left).toNat = o.toNat + left.toNat :=
          toNat_add_of_le (z := stop) (by omega)
        generalize copyBack output o distance left m1 _ _ = m2 at r ⊢
        rw [ho] at r
        have rr := r.rounds
        refine symbols_ends t output i buf count (o + left) m2 hs hc _ ⟨?_, ?_,
          hold1.copy hd'.1 (by omega) r, fun j hj => ?_, ?_, goal, Nat.le_refl _, ?_⟩ hb hbase htail tables
        · rw [copyMatch_size]; omega
        · rw [copyMatch_size]; omega
        · rw [r.work]; exact same1 j hj
        · rw [r.work]; exact status1
        · rw [copyMatch_size]; omega
      · have hl' : ¬ left.toNat ≤ (stop - o).toNat := hl
        rw [dite_eq_right hl]
        have r := copyBack_ends output o distance (stop - o) m1 hd' (by omega)
        generalize copyBack output o distance (stop - o) m1 _ _ = m2 at r ⊢
        rw [ho] at r
        have rr := r.rounds
        have elen := sub_toNat (x := left) (y := stop - o) (by omega)
        refine Middle.more (codes := codes) (rest := rest) (slack := 0)
          (hold1.copy hd'.1 (by omega) r) ?_ ?_
          (fun j hj => by rw [r.work]; exact same1 j hj) (Nat.le_refl _) ?_ (by decide) hb
          tables (.inr ⟨hd'.1, ?_⟩) ?_ ?_ ?_
        · rw [copyMatch_size]; omega
        · rw [copyMatch_size]; omega
        · rw [copyMatch_size]; omega
        · rw [copyMatch_size]; omega
        · rw [copyMatch_size]; omega
        · rw [copyMatch_add, show (stop - o).toNat + (left - (stop - o)).toNat = left.toNat by omega]
          exact goal
        · have := (readItems_extends codes c.toNat rest (copyMatch out distance.toNat left.toNat)).1
          rw [← goal, copyMatch_size] at this
          omega
  · exact absurd h (by decide)

end LeanGz.Core.Inflate
