-- SPDX-License-Identifier: MIT
import LeanGz.Inflate.Refinement.State

/-!
# Stored blocks, and the headers of the simple kinds

`goOnStored_ends`: going on in a stored block copies its bytes, up to the call's limit.
`headerStored_ends` and `headerFixed_ends`: the headers of stored blocks and of blocks with the fixed
codes leave the state that the block starts from, or the specification's refusal.
-/

namespace LeanGz.Core.Inflate

open LeanGz.Core.Codes (size Step Built lengthsIn)

variable {n c : UInt64} {input : List UInt8} {old : Nat → UInt8} {first : Nat} {d : Decoded}
  {stop : UInt64} {a b : Nat}

/-! ## Going on in a stored block -/

theorem Buffer.byte {i buf : UInt64} {rest : Bits} (h : Buffer input i buf 0 rest) :
    rest = bitsOf (input.drop i.toNat) := by
  rw [h.place, bitsOf_drop]; rfl

theorem append_take (out : Array UInt8) (l : List UInt8) (j k : Nat) :
    out ++ (l.take j).toArray ++ ((l.drop j).take k).toArray = out ++ (l.take (j + k)).toArray := by
  apply Array.ext'
  simp [List.take_add]

theorem goOnStored_ends (t : Input n) (output : Output c) (m : Mem n c size)
    (hc : stop.toNat ≤ c.toNat) {out : Array UInt8} {rest : Bits}
    (hold : Holds old first m out) (room : out.size ≤ stop.toNat) (status : m.now.work 3104 = going)
    (hat : At t.bytes c.toNat m.now.work out rest d) (mode : m.now.work 3110 = 2)
    (paid : m.rounds + 128 * rest.length + a ≤ b + 2 * out.size) :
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
    rw [dite_eq_left hguard]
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
      rw [dite_eq_left hl]
      have r := copyInput_ends t output left i o m1 (by constructor <;> omega)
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
      refine ⟨fun j hj => ?_, _, _, h2.step k2, by omega, ?_, ?_, .inl ⟨?_, ?_, ?_, goal, i + left, 0, 0, ?_, ?_⟩⟩
      · rw [k2.same j fun e => hj (.inr (.inr (by omega))), r.work]; exact same1 j hj
      · omega
      · omega
      · rw [k2.same _ (by decide), r.work]; exact status1
      · omega
      · omega
      · rw [es2, ← ho, ← eo, UInt64.ofNat_toNat]; exact k1
      · rw [← ei]; exact Buffer.empty (by omega)
    · have hl' : ¬ left.toNat ≤ (stop - o).toNat := hl
      rw [dite_eq_right hl]
      have r := copyInput_ends t output (stop - o) i o m1 (by constructor <;> omega)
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
      · have h := append_take out (t.bytes.drop i.toNat) (stop - o).toNat (left - (stop - o)).toNat
        rw [List.drop_drop] at h
        rw [goal, ei, h, elen,
          show (stop - o).toNat + (left.toNat - (stop - o).toNat) = left.toNat by omega,
          show i.toNat + (stop - o).toNat + (left.toNat - (stop - o).toNat) =
            i.toNat + left.toNat by omega]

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

theorem Lasting.congr_below {work work' : Nat → UInt64} (h : Lasting input work)
    (same : ∀ j, j < 3120 → ¬ Scratch j → work' j = work j) : Lasting input work' where
  bases := by
    refine ⟨fun k e he => ?_, fun k e he => ?_⟩
    · have : k < 29 := (List.getElem?_eq_some_iff.mp he).1
      rw [same _ (by omega) (by unfold Scratch; omega)]; exact h.bases.lengths k e he
    · have : k < 30 := (List.getElem?_eq_some_iff.mp he).1
      rw [same _ (by omega) (by unfold Scratch; omega)]; exact h.bases.distances k e he
  tail j h1 h2 := by rw [same _ (by omega) (by unfold Scratch; omega)]; exact h.tail j h1 h2
  fixed hf := (h.fixed (by rw [← same _ (by omega) (by unfold Scratch; omega)]; exact hf)).congr
    fun j _ _ _ => same j (by omega) (by unfold Scratch; omega)

theorem Lasting.congr {work work' : Nat → UInt64} (h : Lasting input work)
    (same : ∀ j, ¬ Scratch j → work' j = work j) : Lasting input work' :=
  h.congr_below fun j _ => same j

/-- The rounds set aside for building the tables of the fixed codes, while they are not there. -/
noncomputable def owed (work : Nat → UInt64) : Nat := if work 3114 = 1 then 0 else 2525

/-- What reading a header leaves, where `whole` is what the specification makes of all that follows. `a`,
`b` and `bits` are as in `Left`. -/
def Opened (input : List UInt8) (old : Nat → UInt8) (first : Nat) (out : Array UInt8) (whole : Decoded)
    (last : UInt64) (a b bits : Nat) (m : Mem n c size) : Prop :=
  Holds old first m out ∧ ∃ rest, rest.length ≤ bits ∧
    (m.now.work 3104 = going ∧ Lasting input m.now.work ∧ m.now.work 3113 = last ∧
        m.rounds + owed m.now.work + 128 * rest.length + a ≤ b + 2 * out.size ∧
        (∃ d, At input c.toNat m.now.work out rest d ∧ whole = afterBlock c.toNat (last ≠ 0) d) ∧
        (m.now.work 3110 = 1 ∨ m.now.work 3110 = 2 ∧ rest.length + 32 ≤ bits) ∨
      m.rounds + 128 * rest.length + a ≤ b + 2 * out.size + 2500 ∧
        ∃ why, refusalOf (m.now.work 3104) = some why ∧ whole = (out, .error why))

/-- A refusal in a header. -/
theorem Opened.refuse {out : Array UInt8} {whole : Decoded} {last : UInt64} {bits : Nat}
    {m : Mem n c size} {rest : Bits} (hold : Holds old first m out) (fewer : rest.length ≤ bits)
    (paid : m.rounds + 128 * rest.length + a ≤ b + 2 * out.size + 2500) {status : UInt64}
    {why : Refusal} (hw : refusalOf status = some why) (e : whole = (out, .error why)) :
    Opened input old first out whole last a b bits (answer m status) := by
  obtain ⟨h1, h2⟩ := answer_ends m status
  exact ⟨hold.step h2, rest, fewer, .inr ⟨by rw [h2.rounds]; omega, why, by rw [h1]; exact hw, e⟩⟩

theorem and_low (x : UInt64) (k : Nat) (mask : UInt64) (h : mask.toNat = 2 ^ k - 1) :
    (x &&& mask).toNat = x.toNat % 2 ^ k := by
  rw [UInt64.toNat_and, h]; exact Nat.and_two_pow_sub_one_eq_mod _ _

/-- **The lengths of a stored block.** -/
theorem headerStored_ends (hn : input.length = n.toNat) (hs : n.toNat < 2 ^ 63)
    {i buf count o last : UInt64} {m : Mem n c size} {out : Array UInt8} {rest : Bits} {whole : Decoded}
    {bits : Nat}
    (hold : Holds old first m out) (written : o.toNat = out.size) (room : out.size ≤ c.toNat)
    (hw : Window input 53 i buf count rest) (lasting : Lasting input m.now.work)
    (status : m.now.work 3104 = going) (hlast : m.now.work 3113 = last)
    (fewer : rest.length ≤ bits)
    (paid : m.rounds + owed m.now.work + 128 * rest.length + a ≤ b + 2 * out.size)
    (hwhole : whole = afterBlock c.toNat (last ≠ 0) (readBlock 0 c.toNat rest out)) :
    Opened input old first out whole last a b bits (headerStored i buf count o m) := by
  have refuse : ∀ {status why}, refusalOf status = some why → takeStored rest = .error why →
      Opened input old first out whole last a b bits (answer m status) := fun h1 h2 =>
    .refuse hold fewer (by omega) h1 (by rw [hwhole, readBlock, h2]; rfl)
  have hlen := hw.length
  have hsmall := hw.small
  have hin := hw.inside
  have hwithin := hw.within
  have e7 : (count &&& 7).toNat = count.toNat % 8 := and_low count 3 7 rfl
  have ealign : align rest = rest.drop (count &&& 7).toNat := by
    rw [align, e7]; congr 1; omega
  have w1 := hw.drop (k := count &&& 7) (by omega) (ready' := 46) (by omega)
  have ec := sub_toNat (x := count) (y := count &&& 7) (by omega)
  have l1 := w1.length
  unfold headerStored
  dsimp only
  rw [← ealign] at w1 l1
  have stored : takeStored rest = takeStored rest := rfl
  conv at stored => rhs; simp only [takeStored]
  generalize buf >>> (count &&& 7) = buf1 at w1 ⊢
  generalize count - (count &&& 7) = count1 at w1 ec l1 ⊢
  generalize align rest = rest1 at w1 l1 stored
  have n1 := w1.number (k := 16) (by omega)
  have t32 := w1.there 32 (by omega)
  by_cases h32 : count1 < 32
  · have h32' : count1.toNat < 32 := h32
    rw [ite_eq_left h32]
    refine refuse (why := .truncated) rfl ?_
    rw [stored, n1]
    by_cases h16 : count1.toNat < 16
    · rw [ite_eq_left h16]; rfl
    · rw [ite_eq_right h16]
      simp only [bind, Except.bind]
      rw [takeNumber_eq, List.length_drop, ite_eq_left (by omega)]
  have h32' : ¬ count1.toNat < 32 := h32
  rw [ite_eq_right h32]
  rw [ite_eq_right (by omega)] at n1
  have w2 := w1.drop (k := 16) (by simp only [UInt64.reduceToNat]; omega) (ready' := 30)
    (by simp only [UInt64.reduceToNat]; omega)
  have e16 : (16 : UInt64).toNat = 16 := rfl
  rw [e16] at w2
  have ec16 := sub_toNat (x := count1) (y := 16) (by omega)
  have n2 := w2.number (k := 16) (by omega)
  rw [ite_eq_right (by omega), List.drop_drop] at n2
  have el : (buf1 &&& 0xffff).toNat = buf1.toNat % 2 ^ 16 := and_low _ 16 _ rfl
  have ek : ((buf1 >>> 16) &&& 0xffff).toNat = (buf1 >>> 16).toNat % 2 ^ 16 := and_low _ 16 _ rfl
  rw [n1] at stored
  simp only [bind, Except.bind, n2] at stored
  rw [← el, ← ek] at stored
  have hl16 : (buf1 &&& 0xffff).toNat < 65536 := by rw [el]; exact Nat.mod_lt _ (by decide)
  have hk16 : ((buf1 >>> 16) &&& 0xffff).toNat < 65536 := by rw [ek]; exact Nat.mod_lt _ (by decide)
  generalize buf1 &&& 0xffff = length at stored hl16 ⊢
  generalize (buf1 >>> 16) &&& 0xffff = complement at stored hk16 ⊢
  have esum : (length + complement).toNat = length.toNat + complement.toNat :=
    toNat_add_of_le (z := 0xfffff) (by simp only [UInt64.reduceToNat]; omega)
  by_cases hsum : length + complement = 0xffff
  · have hsum' : length.toNat + complement.toNat = 0xffff := by rw [← esum, hsum]; rfl
    rw [ite_eq_right (fun h => h hsum)]
    simp only [hsum', ne_eq, not_true, ite_false] at stored
    have e3 : ((count1 - 32) >>> 3).toNat = (count1.toNat - 32) / 8 := by
      rw [UInt64.toNat_shiftRight, sub_toNat (y := 32) (by simp only [UInt64.reduceToNat]; omega)]
      exact Nat.shiftRight_eq_div_pow _ 3
    have ei := sub_toNat (x := i) (y := (count1 - 32) >>> 3) (by omega)
    generalize i - ((count1 - 32) >>> 3) = i1 at ei ⊢
    have erest : rest1.drop (16 + 16) = bitsOf (input.drop i1.toNat) := by
      rw [w1.place, List.drop_drop, bitsOf_drop]; congr 1; omega
    rw [erest, takeBytes_eq, List.length_drop] at stored
    have en := sub_toNat (x := n) (y := i1) (by omega)
    by_cases hin1 : n - i1 < length
    · have hin1' : (n - i1).toNat < length.toNat := hin1
      rw [ite_eq_left hin1]
      exact refuse (why := .truncated) rfl (by rw [stored, ite_eq_left (by omega)])
    have hin1' : length.toNat ≤ (n - i1).toNat := Nat.le_of_not_lt hin1
    rw [ite_eq_right hin1]
    rw [ite_eq_right (by omega)] at stored
    have elen : ((input.drop i1.toNat).take length.toNat).length = length.toNat := by
      rw [List.length_take, List.length_drop]; omega
    have ecap := sub_toNat (x := c) (y := o) (by omega)
    have block : readBlock 0 c.toNat rest out = if c.toNat < out.size + length.toNat then
        (out, .error .outputFull)
        else (out ++ ((input.drop i1.toNat).take length.toNat).toArray,
          .ok (bitsOf ((input.drop i1.toNat).drop length.toNat))) := by
      rw [readBlock, stored]; simp only [elen]
    by_cases hfull : c - o < length
    · have hfull' : (c - o).toNat < length.toNat := hfull
      rw [ite_eq_left hfull]
      exact .refuse hold fewer (by omega) (why := .outputFull) rfl (by
        rw [hwhole, block, ite_eq_left (by omega)]; rfl)
    have hfull' : length.toNat ≤ (c - o).toNat := Nat.le_of_not_lt hfull
    rw [ite_eq_right hfull]
    rw [ite_eq_right (by omega), List.drop_drop] at block
    obtain ⟨k1, k2⟩ := keep_ends m i1 0 0 o 2 length 0
    have kr := k2.rounds
    have same : ∀ j, j < 3106 ∨ 3112 < j → (keep m i1 0 0 o 2 length 0).now.work j = m.now.work j :=
      fun j hj => k2.same j (by omega)
    have hblen : (bitsOf (input.drop i1.toNat)).length = 8 * (input.length - i1.toNat) := by
      rw [length_bitsOf, List.length_drop]
    refine ⟨hold.step k2, _, ?_, .inl ⟨(same _ (by omega)).trans status, ?_,
      (same _ (by omega)).trans hlast, ?_, ⟨_, ⟨_, _, _, _, _, _, _, k1, written,
        Buffer.empty (by omega), .inr (.inr ⟨rfl, rfl, by omega, by omega, rfl⟩)⟩, ?_⟩, .inr ⟨k1.mode, ?_⟩⟩⟩
    · omega
    · exact lasting.congr fun j hj => same j (by unfold Scratch at hj; omega)
    · rw [show owed (keep m i1 0 0 o 2 length 0).now.work = owed m.now.work by
        unfold owed; rw [same _ (by omega)]]
      omega
    · rw [hwhole, block]
    · omega
  · have hsum' : ¬ length.toNat + complement.toNat = 0xffff := fun h => hsum (UInt64.toNat_inj.mp
      (esum.trans h))
    rw [ite_eq_left hsum]
    refine refuse (why := .badStoredLength) rfl ?_
    rw [stored]
    simp only [hsum', ne_eq, not_false_eq_true, ite_true]
    rfl

/-! ## The fixed codes -/

theorem store_ends (first' count : UInt64) (value : UInt64 → UInt64) (m : Mem n c size) (h) :
    Step m (store first' count value m h) count.toNat
        (fun j => first'.toNat ≤ j ∧ j < first'.toNat + count.toNat) ∧
      ∀ k : UInt64, k.toNat < count.toNat →
        (store first' count value m h).now.work (first'.toNat + k.toNat) = value k := by
  have hsize : size.toNat = 3120 := rfl
  unfold store
  refine loop_rule (fun left k _ _ _ m' => k.toNat + left.toNat = count.toNat ∧
      Step m m' k.toNat (fun j => first'.toNat ≤ j ∧ j < first'.toNat + count.toNat) ∧
      ∀ k' : UInt64, k'.toNat < k.toNat → m'.now.work (first'.toNat + k'.toNat) = value k')
    (fun m' => Step m m' count.toNat (fun j => first'.toNat ≤ j ∧ j < first'.toNat + count.toNat) ∧
      ∀ k : UInt64, k.toNat < count.toNat → m'.now.work (first'.toNat + k.toNat) = value k) ?_ ?_ _
    ⟨Nat.zero_add _, .refl, fun k hk => absurd hk (Nat.not_lt_zero _)⟩
  · rintro left k _ _ _ m' h0 _ ⟨hk, hs, hv⟩
    have e := toNat_pred h0
    have e1 : (k + 1).toNat = k.toNat + 1 :=
      toNat_add_of_le (z := count) (by simp only [UInt64.reduceToNat]; omega)
    have ea : (first' + k).toNat = first'.toNat + k.toNat := toNat_add_of_le (z := size) (by omega)
    refine ⟨by omega, ?_, fun k' hk' => ?_⟩
    · rw [e1]; exact hs.tick.set _ _ _ (by rw [ea]; omega)
    · rw [Mem.work_setWork, ea]
      by_cases he : k'.toNat = k.toNat
      · rw [ite_eq_left (by omega), UInt64.toNat_inj.mp he]
      · rw [ite_eq_right (by omega), Mem.now_tick]; exact hv k' (by omega)
  · rintro k _ _ _ m' _ ⟨hk, hs, hv⟩
    simp only [UInt64.toNat_zero, Nat.add_zero] at hk
    rw [hk] at hs hv
    exact ⟨hs, hv⟩

/-- The code lengths of the fixed codes. -/
noncomputable def fixedLiterals : List Nat :=
  .replicate 144 8 ++ .replicate 112 9 ++ .replicate 24 7 ++ .replicate 8 8

theorem fixed_literals :
    (List.range 288).map (fun k => (fixedLength (.ofNat k)).toNat % 16) = fixedLiterals := by
  decide +kernel

theorem fixed_distances : (List.range 32).map (fun k => (fixedLength (.ofNat (288 + k))).toNat % 16) =
    List.replicate 32 5 := by decide +kernel

theorem fixed_good : codesOf fixedLiterals (.replicate 32 5) = .ok fixedCodes :=
  ite_eq_left (by decide +kernel)

theorem Lasting.fixedTables {work : Nat → UInt64}
    (h1 : Built work 0 2048 11 fixedLiterals) (h2 : Built work 2384 2640 8 (.replicate 32 5)) :
    HasTables work fixedCodes :=
  ⟨fixedLiterals, .replicate 32 5, rfl, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, h1, h2⟩

/-- The place in both, as `keep` left it. -/
structure Place (work : Nat → UInt64) (i buf count o : UInt64) : Prop where
  /-- Word 3107. -/
  i : work 3107 = i
  /-- Word 3108. -/
  buf : work 3108 = buf
  /-- Word 3109. -/
  count : work 3109 = count
  /-- Word 3106. -/
  o : work 3106 = o

/-- **The end of a header** with two codes: symbols follow. -/
theorem started_ends {codes : LeanGz.Codes} {fixed i buf count o last : UInt64} {m : Mem n c size}
    {out : Array UInt8} {rest : Bits} {whole : Decoded} {bits : Nat}
    (hold : Holds old first m out) (written : o.toNat = out.size) (room : out.size ≤ c.toNat)
    (place : Place m.now.work i buf count o) (hb : Buffer input i buf count rest)
    (hbase : Bases m.now.work) (htail : Tail m.now.work input) (tables : HasTables m.now.work codes)
    (hfixed : fixed = 1 → codes = fixedCodes)
    (status : m.now.work 3104 = going) (hlast : m.now.work 3113 = last)
    (fewer : rest.length ≤ bits)
    (paid : m.rounds + (if fixed = 1 then 0 else 2525) + 128 * rest.length + a ≤ b + 2 * out.size)
    (hwhole : whole = afterBlock c.toNat (last ≠ 0) (readItems codes c.toNat rest out)) :
    Opened input old first out whole last a b bits (started 1 fixed m) := by
  have e : started 1 fixed m = (((m.setWork modeAt 1 (by decide)).setWork leftAt 0
    (by decide)).setWork distanceAt 0 (by decide)).setWork fixedAt fixed (by decide) := rfl
  have s : Step m (started 1 fixed m) 0 (fun j => 3110 ≤ j ∧ j ≤ 3112 ∨ j = 3114) := by
    rw [e]
    exact (((Step.refl.set _ _ _ (by decide)).set _ _ _ (by decide)).set _ _ _ (by decide)).set _ _ _
      (by decide)
  have w0 : (started 1 fixed m).now.work 3110 = 1 := by rw [e]; word
  have w1 : (started 1 fixed m).now.work 3111 = 0 := by rw [e]; word
  have w2 : (started 1 fixed m).now.work 3112 = 0 := by rw [e]; word
  have w4 : (started 1 fixed m).now.work 3114 = fixed := by rw [e]; word
  clear e
  generalize started 1 fixed m = m' at s w0 w1 w2 w4 ⊢
  have same : ∀ j, j < 3110 ∨ j = 3113 ∨ j = 3115 → m'.now.work j = m.now.work j :=
    fun j hj => s.same j (by omega)
  have tables' : HasTables m'.now.work codes := tables.congr fun j _ _ _ => same j (by omega)
  refine ⟨hold.step s, rest, fewer, .inl ⟨(same _ (by omega)).trans status, ⟨⟨fun k e he => ?_,
    fun k e he => ?_⟩, fun j h1 h2 => ?_, fun h => ?_⟩, (same _ (by omega)).trans hlast, ?_,
    ⟨_, ⟨i, buf, count, o, 1, 0, 0, ⟨?_, ?_, ?_, ?_, w0, w1, w2⟩, written, hb,
      .inr (.inl ⟨rfl, .inl rfl, room, codes, tables', rfl⟩)⟩, hwhole⟩, .inl w0⟩⟩
  · have : k < 29 := (List.getElem?_eq_some_iff.mp he).1
    rw [same _ (by omega)]; exact hbase.lengths k e he
  · have : k < 30 := (List.getElem?_eq_some_iff.mp he).1
    rw [same _ (by omega)]; exact hbase.distances k e he
  · rw [same _ (by omega)]; exact htail j h1 h2
  · rw [w4] at h; exact hfixed h ▸ tables'
  · rw [s.rounds, owed, w4]; exact paid
  · exact (same _ (by omega)).trans place.i
  · exact (same _ (by omega)).trans place.buf
  · exact (same _ (by omega)).trans place.count
  · exact (same _ (by omega)).trans place.o

/-- **The header of a block with the fixed codes.** Their tables are built only if they are not
there. -/
theorem headerFixed_ends {i buf count o last : UInt64} {m : Mem n c size}
    {out : Array UInt8} {rest : Bits} {whole : Decoded} {bits : Nat}
    (hold : Holds old first m out) (written : o.toNat = out.size) (room : out.size ≤ c.toNat)
    (place : Place m.now.work i buf count o) (hb : Buffer input i buf count rest)
    (lasting : Lasting input m.now.work)
    (status : m.now.work 3104 = going) (hlast : m.now.work 3113 = last)
    (fewer : rest.length ≤ bits)
    (paid : m.rounds + owed m.now.work + 128 * rest.length + a ≤ b + 2 * out.size)
    (hwhole : whole = afterBlock c.toNat (last ≠ 0) (readBlock 1 c.toNat rest out)) :
    Opened input old first out whole last a b bits (headerFixed m) := by
  unfold headerFixed
  simp only [Mem.withWork_eq]
  rw [show (fixedAt : UInt64).toNat = 3114 from rfl]
  have s0 : Step m (m.noteWork fixedAt (by decide)) 0 (fun _ => False) := Step.refl.note _ _
  have n0 : (m.noteWork fixedAt (by decide)).now = m.now := Mem.now_noteWork ..
  generalize m.noteWork fixedAt _ = m1 at s0 n0 ⊢
  have r0 := s0.rounds
  by_cases h1 : m.now.work 3114 = 1
  · rw [ite_eq_left h1]
    rw [owed, ite_eq_left h1] at paid
    refine started_ends (codes := fixedCodes) (hold.step s0) written room ?_ hb ?_ ?_ ?_ (fun _ => rfl)
      ?_ ?_ fewer (by rw [ite_eq_left rfl]; omega) hwhole <;> rw [n0]
    · exact place
    · exact lasting.bases
    · exact lasting.tail
    · exact lasting.fixed h1
    · exact status
    · exact hlast
  · rw [ite_eq_right h1]
    rw [owed, ite_eq_right h1] at paid
    obtain ⟨s1, v1⟩ := store_ends Codes.lengthsAt 320 fixedLength m1 (by decide)
    generalize store Codes.lengthsAt 320 fixedLength m1 _ = m2 at s1 v1 ⊢
    obtain ⟨v, m3, k, e, hcase, hk, s2⟩ := Codes.buildBlock_ends 288 32 m2
      (fun good m => started good 1 m) (by decide) (by decide)
    rw [e]
    rw [show (Codes.lengthsAt : UInt64).toNat = 2720 from rfl,
      show (320 : UInt64).toNat = 320 from rfl] at s1 v1
    have value : ∀ j, j < 320 → (m2.now.work (2720 + j)).toNat % 16 =
        (fixedLength (.ofNat j)).toNat % 16 := fun j hj => by
      have ej : (UInt64.ofNat j).toNat = j := UInt64.toNat_ofNat_of_lt' (by show j < 2 ^ 64; omega)
      have := v1 (.ofNat j) (by omega)
      rw [ej] at this
      rw [this]
    have l1 : lengthsIn m2.now.work 2720 (288 : UInt64).toNat = fixedLiterals := by
      rw [← fixed_literals]
      exact List.map_congr_left fun j hj => value j (by
        have : j < 288 := List.mem_range.mp hj; omega)
    have l2 : lengthsIn m2.now.work (2720 + (288 : UInt64).toNat) (32 : UInt64).toNat =
        List.replicate 32 5 := by
      rw [← fixed_distances]
      refine List.map_congr_left fun j hj => ?_
      have : j < 32 := List.mem_range.mp hj
      rw [show 2720 + (288 : UInt64).toNat + j = 2720 + (288 + j) from Nat.add_assoc _ _ _]
      exact value _ (by omega)
    simp only [l1, l2, fixed_good] at hcase
    rcases hcase with ⟨rfl, _, b1, b2⟩ | ⟨_, h⟩
    · have s := (s0.mono (s' := fun j => j < 3040) (fun _ h => h.elim)).trans
        ((s1.mono (s' := fun j => j < 3040) (by omega)).trans
          (s2.mono (s' := fun j => j < 3040) (by omega)))
      have same : ∀ j, 3040 ≤ j → m3.now.work j = m.now.work j := fun j hj => s.same j (by omega)
      have hk' : k ≤ 2204 := hk
      have r := s.rounds
      refine started_ends (codes := fixedCodes) (hold.step s) written room ⟨?_, ?_, ?_, ?_⟩ hb
        ⟨fun k e he => ?_, fun k e he => ?_⟩ (fun j h1 h2 => ?_) (Lasting.fixedTables b1 b2)
        (fun _ => rfl) ?_ ?_ fewer (by rw [ite_eq_left rfl]; omega) hwhole <;> rw [same _ (by omega)]
      · exact place.i
      · exact place.buf
      · exact place.count
      · exact place.o
      · exact lasting.bases.lengths k e he
      · exact lasting.bases.distances k e he
      · exact lasting.tail j h1 h2
      · exact status
      · exact hlast
    · cases h

end LeanGz.Core.Inflate
