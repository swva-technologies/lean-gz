-- SPDX-License-Identifier: MIT
import LeanGz.Inflate.Refinement.Blocks

/-!
# The header of a block with its own codes

`headerDynamic_ends`: the core reads the same code lengths as the specification's `readCodes`, and
builds the tables of both codes, or it refuses for the same reason. The bits of the header pay for that
work, and for building the tables of the fixed codes again.
-/

namespace LeanGz.Core.Inflate

open LeanGz.Core.Codes (size Step Built lengthsIn read_spec)

variable {n c : UInt64}

/-! ## The lengths of the length code -/

theorem orderOf_spec : ∀ k : UInt64, k.toNat < 19 →
    (orderOf k).toNat < 19 ∧ lengthOrder.idxOf (orderOf k).toNat = k.toNat := by
  have : ∀ k : Fin 19, (orderOf (.ofNat k.val)).toNat < 19 ∧
      lengthOrder.idxOf (orderOf (.ofNat k.val)).toNat = k.val := by decide
  intro k hk
  have := this ⟨k.toNat, hk⟩
  simpa only [UInt64.ofNat_toNat] using this

theorem idxOf_order : ∀ s : Fin 19, ∀ k : Fin 19, lengthOrder.idxOf s.val = k.val →
    s.val = (orderOf (.ofNat k.val)).toNat := by decide

theorem getD_snoc (l : List Nat) (x j : Nat) :
    (l ++ [x]).getD j 0 = if j = l.length then x else l.getD j 0 := by
  simp only [List.getD_eq_getElem?_getD]
  by_cases h : j < l.length
  · rw [List.getElem?_append_left h, ite_eq_right (by omega)]
  · rw [List.getElem?_append_right (by omega)]
    split
    · next e => subst e; simp
    · rw [List.getElem?_eq_none (by simp only [List.length_singleton]; omega),
        List.getElem?_eq_none (l := l) (by omega)]

/-- The words that hold the place in the input. -/
structure Reading (input : List UInt8) (work : Nat → UInt64) (rest : Bits) : Prop where
  /-- They hold a buffer for `rest`. -/
  buffer : Buffer input (work 3107) (work 3108) (work 3109) rest

theorem keepBits_ends (m : Mem n c size) (i buf count : UInt64) :
    (keepBits m i buf count).now.work 3107 = i ∧ (keepBits m i buf count).now.work 3108 = buf ∧
      (keepBits m i buf count).now.work 3109 = count ∧
      Step m (keepBits m i buf count) 0 (fun j => 3107 ≤ j ∧ j ≤ 3109) :=
  ⟨by word, by word, by word, ((Step.refl.set _ _ _ (by decide)).set _ _ _ (by decide)).set _ _ _ (by decide)⟩

/-- The words that `readThrees` changes. -/
def ThreesUsed (j : Nat) : Prop := 2720 ≤ j ∧ j < 2752 ∨ j = 3104 ∨ 3107 ≤ j ∧ j ≤ 3109

theorem readThrees_ends (t : Input n) (wanted i buf count : UInt64) (m : Mem n c size) {rest : Bits}
    (hwanted : wanted.toNat ≤ 19) (hb : Buffer t.bytes i buf count rest)
    (htail : Tail m.now.work t.bytes) (status : m.now.work 3104 = going)
    (zero : ∀ s, s < 19 → m.now.work (2720 + s) = 0) :
    let m' := readThrees t wanted i buf count m
    ∃ k, k ≤ wanted.toNat ∧ Step m m' k ThreesUsed ∧
      ((∃ sent rest', takeThrees wanted.toNat rest = .ok (sent, rest') ∧ m'.now.work 3104 = going ∧
          Reading t.bytes m'.now.work rest' ∧ rest'.length + 3 * wanted.toNat = rest.length ∧
          lengthsIn m'.now.work 2720 19 =
            (List.range 19).map fun s => sent.getD (lengthOrder.idxOf s) 0) ∨
        takeThrees wanted.toNat rest = .error .truncated ∧ m'.now.work 3104 = 2) := by
  intro m'
  show ∃ k, _ ∧ Step m (readThrees t wanted i buf count m) k _ ∧ _
  unfold readThrees
  refine loop_rule (fun left i buf count k m' => ∃ sent rest', sent.length + left.toNat = wanted.toNat ∧
      k.toNat = sent.length ∧ Step m m' sent.length ThreesUsed ∧ Buffer t.bytes i buf count rest' ∧
      m'.now.work 3104 = going ∧ rest'.length + 3 * sent.length = rest.length ∧
      takeThrees wanted.toNat rest =
        (takeThrees left.toNat rest').map (fun x => (sent ++ x.1, x.2)) ∧
      ∀ s, s < 19 → (m'.now.work (2720 + s)).toNat = sent.getD (lengthOrder.idxOf s) 0 ∧
        (m'.now.work (2720 + s)).toNat < 16)
    (fun m' : Mem n c size => ∃ k, k ≤ wanted.toNat ∧ Step m m' k ThreesUsed ∧
      ((∃ sent rest', takeThrees wanted.toNat rest = .ok (sent, rest') ∧ m'.now.work 3104 = going ∧
          Reading t.bytes m'.now.work rest' ∧ rest'.length + 3 * wanted.toNat = rest.length ∧
          lengthsIn m'.now.work 2720 19 =
            (List.range 19).map fun s => sent.getD (lengthOrder.idxOf s) 0) ∨
        takeThrees wanted.toNat rest = .error .truncated ∧ m'.now.work 3104 = 2)) ?_ ?_ _
    ⟨[], rest, by simp, rfl, .refl, hb, status, rfl, by
      cases takeThrees wanted.toNat rest <;> rfl, fun s hs => by rw [zero s hs]; exact ⟨rfl, by decide⟩⟩
  · rintro left i buf count k m1 h0 _ ⟨sent, rest1, hl, hk, hst, hb, hs, hr, hspec, hv⟩
    have e := toNat_pred h0
    obtain ⟨i', buf', count', m2, e1, hw, s2⟩ := refill_ends t i buf count m1.tick hb
      (fun j h1 h2 => by
        rw [Mem.now_tick, hst.same _ (by unfold ThreesUsed; omega)]; exact htail j h1 h2)
    rw [e1]
    have st2 := hst.tick.trans (s2.mono (s' := ThreesUsed) (fun _ h => h.elim))
    have status2 : m2.now.work 3104 = going := (s2.same _ (fun h => h)).trans (by plain; exact hs)
    have hn := hw.number (k := 3) (by omega)
    rw [← e, takeThrees] at hspec
    simp only [bind, Except.bind, hn] at hspec
    by_cases h3 : count' < 3
    · have h3' : count'.toNat < 3 := h3
      rw [ite_eq_left h3]
      rw [ite_eq_left h3'] at hspec
      obtain ⟨a1, a2⟩ := answer_ends m2 2
      exact ⟨_, by omega, st2.trans (a2.mono (fun _ h => .inr (.inl h))), .inr ⟨hspec, a1⟩⟩
    · have h3' : ¬ count'.toNat < 3 := h3
      rw [ite_eq_right h3]
      rw [ite_eq_right h3'] at hspec
      have hk19 : k.toNat < 19 := by omega
      have ⟨o1, o2⟩ := orderOf_spec k hk19
      have w3 := hw.drop (k := 3) (by simp only [UInt64.reduceToNat]; omega) (ready' := 0) (by decide)
      have ea : (Codes.lengthsAt + orderOf k).toNat = 2720 + (orderOf k).toNat :=
        place_toNat (b := 32) (orderOf_lt k) (by decide)
      have e7 : (buf' &&& 7).toNat = buf'.toNat % 2 ^ 3 := and_low _ 3 _ rfl
      have ht := hw.there 3 (by omega)
      refine ⟨sent ++ [buf'.toNat % 2 ^ 3], rest1.drop 3, ?_, ?_, ?_, w3.toBuffer, ?_, ?_, ?_, ?_⟩
      · simp only [List.length_append, List.length_singleton]; omega
      · rw [toNat_add_of_le (z := 32) (by simp only [UInt64.reduceToNat]; omega)]
        simp only [List.length_append, List.length_singleton, UInt64.reduceToNat]; omega
      · simp only [List.length_append, List.length_singleton]
        exact (st2.cast (Nat.add_zero _)).set _ _ _ (by rw [ea]; exact .inl (by omega))
      · rw [Mem.work_setWork, ite_eq_right (by rw [ea]; omega)]; exact status2
      · simp only [List.length_append, List.length_singleton, List.length_drop]; omega
      · rw [hspec]
        cases h : takeThrees (left - 1).toNat (rest1.drop 3) <;>
          simp [h, Except.map, pure, Except.pure]
      · intro s hs19
        rw [Mem.work_setWork, ea, getD_snoc]
        by_cases hsk : s = (orderOf k).toNat
        · rw [ite_eq_left (by omega), hsk, o2, ite_eq_left hk, e7]
          exact ⟨rfl, Nat.lt_of_lt_of_le (Nat.mod_lt _ (by decide)) (by decide)⟩
        · rw [ite_eq_right (by omega), ite_eq_right fun h => hsk (by
            have := idxOf_order ⟨s, hs19⟩ ⟨k.toNat, hk19⟩ (by simp only; omega)
            simpa only [UInt64.ofNat_toNat] using this), s2.same _ (fun h => h)]
          rw [Mem.now_tick]; exact hv s hs19
  · rintro i buf count k m1 _ ⟨sent, rest1, hl, hk, hst, hb, hs, hr, hspec, hv⟩
    simp only [UInt64.toNat_zero, Nat.add_zero] at hl
    obtain ⟨b1, b2, b3, s3⟩ := keepBits_ends m1 i buf count
    refine ⟨_, Nat.le_of_eq hl, hst.trans (s3.mono fun j h => .inr (.inr h)), .inl ⟨sent, rest1, ?_, ?_,
      ⟨by rw [b1, b2, b3]; exact hb⟩, by omega, ?_⟩⟩
    · rw [hspec]; simp [takeThrees, Except.map]
    · rw [s3.same _ (by omega)]; exact hs
    · refine List.map_congr_left fun s hs => ?_
      have := List.mem_range.mp hs
      rw [s3.same _ (by omega), Nat.mod_eq_of_lt (hv s this).2, (hv s this).1]

/-! ## The code lengths -/

theorem lengthsIn_add (work : Nat → UInt64) (first a b : Nat) :
    lengthsIn work first (a + b) = lengthsIn work first a ++ lengthsIn work (first + a) b := by
  simp only [lengthsIn, List.range_add, List.map_append, List.map_map]
  congr 1
  exact List.map_congr_left fun j _ => by simp only [Function.comp_apply, Nat.add_assoc]

theorem lengthsIn_replicate {work : Nat → UInt64} {first b x : Nat}
    (h : ∀ i, i < b → (work (first + i)).toNat % 16 = x) :
    lengthsIn work first b = .replicate b x := by
  apply List.eq_replicate_iff.mpr
  refine ⟨Codes.lengthsIn_length _ _ _, fun y hy => ?_⟩
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hy
  exact h i (List.mem_range.mp hi)

/-- The words that `readLengths` changes. -/
def LengthsUsed (j : Nat) : Prop :=
  2720 ≤ j ∧ j < 3040 ∨ j = 2640 ∨ j = 3104 ∨ 3107 ≤ j ∧ j ≤ 3109

/-- What is true before each round: the lengths in `done` are there. -/
def LengthsGo (input : List UInt8) (code : Code) (total : Nat) (rest0 : Bits) (m : Mem n c size)
    (left i buf count k : UInt64) (m' : Mem n c size) : Prop :=
  ∃ done rest j, k.toNat = done.length ∧ done.length ≤ total ∧ total + 1 ≤ left.toNat + done.length ∧
    LeanGz.readLengths code total [] rest0 = LeanGz.readLengths code total done rest ∧
    lengthsIn m'.now.work 2720 done.length = done ∧ Buffer input i buf count rest ∧
    Step m m' j LengthsUsed ∧ m'.now.work 3104 = going ∧ rest.length ≤ rest0.length ∧
    j + 128 * rest.length + 6 * done.length ≤ 128 * rest0.length

/-- What `readLengths` leaves. -/
def LengthsEnd (input : List UInt8) (code : Code) (total : Nat) (rest0 : Bits) (m : Mem n c size)
    (m' : Mem n c size) : Prop :=
  ∃ rest j, Step m m' j LengthsUsed ∧ rest.length ≤ rest0.length ∧
    ((∃ all, LeanGz.readLengths code total [] rest0 = .ok (all, rest) ∧ all.length = total ∧
        lengthsIn m'.now.work 2720 total = all ∧ m'.now.work 3104 = going ∧
        Reading input m'.now.work rest ∧
        j + 128 * rest.length + 6 * total ≤ 128 * rest0.length + 1) ∨
      j + 128 * rest.length ≤ 128 * rest0.length + 20 ∧
      ∃ why, LeanGz.readLengths code total [] rest0 = .error why ∧
        refusalOf (m'.now.work 3104) = some why)

/-- What a round leaves. -/
def LengthsTurn (input : List UInt8) (code : Code) (total : Nat) (rest0 : Bits) (m : Mem n c size)
    {known : Known} {left : UInt64} : Round n c size known (Mem n c size) left → Prop
  | .again i buf count k m' _ => LengthsGo input code total rest0 m left i buf count k m'
  | .stop m' => LengthsEnd input code total rest0 m m'

theorem repeats : ∀ x : UInt64, 16 ≤ x.toNat → x.toNat < 19 →
    ((repeatWidth x).toNat, (repeatLeast x).toNat) =
      (if x.toNat = 16 then (2, 3) else if x.toNat = 17 then (3, 3) else (7, 11)) ∧
    2 ≤ (repeatWidth x).toNat ∧ (repeatWidth x).toNat ≤ 7 ∧
    7 * ((repeatLeast x).toNat + 2 ^ (repeatWidth x).toNat) ≤ 128 * (repeatWidth x).toNat + 105 := by
  have : ∀ k : Fin 19, 16 ≤ k.val → let x := UInt64.ofNat k.val
      ((repeatWidth x).toNat, (repeatLeast x).toNat) =
      (if k.val = 16 then (2, 3) else if k.val = 17 then (3, 3) else (7, 11)) ∧
    2 ≤ (repeatWidth x).toNat ∧ (repeatWidth x).toNat ≤ 7 ∧
    7 * ((repeatLeast x).toNat + 2 ^ (repeatWidth x).toNat) ≤ 128 * (repeatWidth x).toNat + 105 := by
    decide
  intro x h1 h2
  have := this ⟨x.toNat, h2⟩ h1
  simpa only [UInt64.ofNat_toNat] using this

/-- What is true in the middle of a round, after the lengths in `done`. -/
structure LengthsMid (input : List UInt8) (code : Code) (total : Nat) (rest0 : Bits)
    (m m' : Mem n c size) (left k : UInt64) (done : List Nat) (rest : Bits) (j slack : Nat) : Prop where
  /-- `k` lengths are there. -/
  place : k.toNat = done.length
  /-- They are not too many. -/
  most : done.length ≤ total
  /-- There are rounds for the others. -/
  left : total ≤ left.toNat + done.length
  /-- They are in memory. -/
  lengths : lengthsIn m'.now.work 2720 done.length = done
  /-- What changed. -/
  step : Step m m' j LengthsUsed
  /-- There is no answer yet. -/
  status : m'.now.work 3104 = going
  /-- No bit comes back. -/
  fewer : rest.length ≤ rest0.length
  /-- The rounds are paid for. -/
  paid : j + 128 * rest.length + 6 * done.length ≤ 128 * rest0.length + slack

theorem LengthsMid.refuse {input : List UInt8} {code : Code} {total : Nat} {rest0 : Bits}
    {m m' : Mem n c size} {left k : UInt64} {done : List Nat} {rest : Bits} {j slack : Nat}
    (h : LengthsMid input code total rest0 m m' left k done rest j slack) (hs : slack ≤ 20)
    {status : UInt64} {why : Refusal} (h1 : refusalOf status = some why)
    (h2 : LeanGz.readLengths code total [] rest0 = .error why) :
    LengthsEnd input code total rest0 m (answer m' status) := by
  obtain ⟨a1, a2⟩ := answer_ends m' status
  have := h.paid
  exact ⟨rest, j, (h.step.trans (a2.mono fun _ h => .inr (.inr (.inl h)))).cast (Nat.add_zero _),
    h.fewer, .inr ⟨by omega, why, h2, by rw [a1]; exact h1⟩⟩

theorem lengths_place {total k : UInt64} (ht : total.toNat ≤ 320) (hk : k.toNat < total.toNat) :
    (Codes.lengthsAt + k).toNat = 2720 + k.toNat :=
  place_toNat (b := 320) (by omega) (by decide)

/-- **A repeat.** `x` is the length that it repeats. -/
theorem putRepeat_ends {left total symbol times i buf count k : UInt64} {input : List UInt8}
    {code : Code} {rest0 rest rest1 : Bits} {m0 m : Mem n c size} {done : List Nat} {j x : Nat}
    (ht : total.toNat ≤ 320) (hk : k.toNat < total.toNat)
    (mid : LengthsMid input code total.toNat rest0 m0 m left k done rest j 9)
    (hb : Buffer input i buf count rest1)
    (htimes : 1 ≤ times.toNat)
    (paid : 7 * times.toNat + 128 * rest1.length + 9 ≤ 128 * rest.length)
    (hspec : LeanGz.readLengths code total.toNat [] rest0 =
      if total.toNat < done.length + times.toNat then .error .badCodeLengths
      else LeanGz.readLengths code total.toNat (done ++ .replicate times.toNat x) rest1)
    (h16 : symbol = 16 ∧ k ≠ 0 → (m.now.work (2720 + (k.toNat - 1))).toNat % 16 = x)
    (h0 : ¬ (symbol = 16 ∧ k ≠ 0) → x = 0) :
    LengthsTurn input code total.toNat rest0 m0
      (putRepeat (left := left) symbol times i buf count k m ht hk) := by
  have esub := sub_toNat (Nat.le_of_lt hk)
  have ek := lengths_place ht hk
  have hsize := mid.place
  have hpaid := mid.paid
  have hleft := mid.left
  have hf := mid.fewer
  unfold putRepeat
  by_cases hmany : total - k < times
  · have hmany' : (total - k).toNat < times.toNat := hmany
    rw [dite_eq_left hmany]
    exact mid.refuse (by decide) (why := .badCodeLengths) rfl (hspec.trans (ite_eq_left (by omega)))
  have hmany' : ¬ (total - k).toNat < times.toNat := hmany
  rw [dite_eq_right hmany]
  rw [ite_eq_right (by omega)] at hspec
  have ekt : (k + times).toNat = k.toNat + times.toNat := toNat_add_of_le (z := total) (by omega)
  have last : ∀ (m2 : Mem n c size) (value : UInt64) (h), Step m m2 0 (fun _ => False) →
      value.toNat % 16 = x →
      LengthsGo input code total.toNat rest0 m0 left i buf count
        (k + times) (store (Codes.lengthsAt + k) times (fun _ => value) m2 h) := by
    intro m2 value h s2 hvalue
    obtain ⟨s3, v3⟩ := store_ends (Codes.lengthsAt + k) times (fun _ => value) m2 h
    generalize store (Codes.lengthsAt + k) times (fun _ => value) m2 h = m3 at s3 v3 ⊢
    rw [ek] at s3 v3
    refine ⟨done ++ .replicate times.toNat x, rest1, j + 0 + times.toNat,
      ?_, ?_, ?_, hspec, ?_, hb, (mid.step.trans (s2.mono fun _ h => h.elim)).trans
        (s3.mono fun j hj => .inl (by omega)), ?_, by omega, ?_⟩ <;>
      try simp only [List.length_append, List.length_replicate]
    · omega
    · omega
    · omega
    · rw [lengthsIn_add]
      congr 1
      · rw [Codes.lengthsIn_congr (fun i hi => ?_)]
        · exact mid.lengths
        · rw [s3.same _ (by omega), s2.same _ (fun h => h)]
      · refine lengthsIn_replicate fun i hi => ?_
        have ei : (UInt64.ofNat i).toNat = i := UInt64.toNat_ofNat_of_lt' (by
          have := times.toNat_lt; show i < 2 ^ 64; omega)
        have := v3 (.ofNat i) (by omega)
        rw [ei, hsize] at this
        rw [this]; exact hvalue
    · rw [s3.same _ (by omega), s2.same _ (fun h => h)]; exact mid.status
    · omega
  by_cases h16k : symbol = 16 ∧ k ≠ 0
  · have hk1 : 1 ≤ k.toNat := Nat.one_le_iff_ne_zero.mpr fun e => h16k.2 (UInt64.toNat_inj.mp e)
    rw [dite_eq_left h16k]
    simp only [Mem.withWork_eq]
    have eat : (Codes.lengthsAt + k - 1).toNat = 2720 + (k.toNat - 1) := by
      rw [sub_toNat (by simp only [UInt64.reduceToNat]; omega), ek]
      simp only [UInt64.reduceToNat]; omega
    exact last _ _ _ (Step.refl.note _ _) (by rw [eat]; exact h16 h16k)
  · rw [dite_eq_right h16k]
    exact last m 0 _ .refl (h0 h16k).symm

/-- **What a symbol of the length code stands for.** -/
theorem putLength_ends {left total symbol i buf count k : UInt64} {input : List UInt8}
    {code : Code} {rest0 rest : Bits} {m0 m : Mem n c size} {done : List Nat} {j : Nat}
    (ht : total.toNat ≤ 320) (hk : k.toNat < total.toNat)
    (mid : LengthsMid input code total.toNat rest0 m0 m left k done rest j 9)
    {rest1 : Bits} (hw : Window input 41 i buf count rest1) (hfewer : rest1.length < rest.length)
    (hsym : symbol.toNat < 19)
    (hspec : LeanGz.readLengths code total.toNat [] rest0 =
      if symbol.toNat < 16 then LeanGz.readLengths code total.toNat (done ++ [symbol.toNat]) rest1
      else
        let (width, least) :=
          if symbol.toNat = 16 then (2, 3) else if symbol.toNat = 17 then (3, 3) else (7, 11)
        match takeNumber width rest1 with
        | .error why => .error why
        | .ok (extra, rest) =>
          match if symbol.toNat = 16 then done.getLast? else some 0 with
          | none => .error .badCodeLengths
          | some length =>
            if total.toNat < done.length + least + extra then .error .badCodeLengths
            else LeanGz.readLengths code total.toNat (done ++ .replicate (least + extra) length) rest) :
    LengthsTurn input code total.toNat rest0 m0
      (putLength (left := left) symbol i buf count k m ht hk) := by
  have ek := lengths_place ht hk
  have hsize := mid.place
  have hpaid := mid.paid
  have hleft := mid.left
  have hf := mid.fewer
  unfold putLength
  by_cases h16 : symbol < 16
  · have h16' : symbol.toNat < 16 := h16
    rw [ite_eq_left h16]
    rw [ite_eq_left h16'] at hspec
    have ek1 : (k + 1).toNat = k.toNat + 1 :=
      toNat_add_of_le (z := total) (by simp only [UInt64.reduceToNat]; omega)
    refine ⟨done ++ [symbol.toNat], rest1, j, ?_, ?_, ?_, hspec, ?_, hw.toBuffer,
      mid.step.set _ _ _ (by rw [ek]; exact .inl (by omega)), ?_, by omega, ?_⟩ <;>
      try simp only [List.length_append, List.length_singleton]
    · omega
    · omega
    · omega
    · rw [lengthsIn_add]
      congr 1
      · rw [Codes.lengthsIn_congr (fun i hi => ?_)]
        · exact mid.lengths
        · rw [Mem.work_setWork, ite_eq_right (by rw [ek]; omega)]
      · exact lengthsIn_replicate (b := 1) fun i hi => by
          rw [Mem.work_setWork, ite_eq_left (by rw [ek]; omega), Nat.mod_eq_of_lt (by omega)]
    · rw [Mem.work_setWork, ite_eq_right (by rw [ek]; omega)]; exact mid.status
    · omega
  have h16' : ¬ symbol.toNat < 16 := h16
  rw [ite_eq_right h16]
  rw [ite_eq_right h16'] at hspec
  obtain ⟨r1, r2, r3, r4⟩ := repeats symbol (by omega) hsym
  rw [← r1] at hspec
  dsimp only at hspec ⊢
  generalize repeatWidth symbol = width at r1 r2 r3 r4 hspec ⊢
  generalize repeatLeast symbol = least at r1 r4 hspec ⊢
  have hnum := hw.number (k := width.toNat) (by omega)
  rw [hnum] at hspec
  by_cases hc2 : count < width
  · have hc2' : count.toNat < width.toNat := hc2
    rw [ite_eq_left hc2]
    exact mid.refuse (by decide) (why := .truncated) rfl (by rw [hspec, ite_eq_left hc2'])
  have hc2' : ¬ count.toNat < width.toNat := hc2
  rw [ite_eq_right hc2]
  rw [ite_eq_right hc2'] at hspec
  dsimp only at hspec
  have h16iff : symbol = 16 ↔ symbol.toNat = 16 := by rw [← UInt64.toNat_inj]; rfl
  have k0iff : k = 0 ↔ done.length = 0 := by rw [← hsize, ← UInt64.toNat_inj]; rfl
  by_cases hbad : symbol = 16 ∧ k = 0
  · rw [ite_eq_left hbad]
    refine mid.refuse (by decide) (why := .badCodeLengths) rfl ?_
    rw [hspec, ite_eq_left (h16iff.mp hbad.1), List.eq_nil_iff_length_eq_zero.mpr (k0iff.mp hbad.2)]
    rfl
  rw [ite_eq_right hbad]
  -- What is repeated.
  obtain ⟨x, hx, hx1, hx2⟩ : ∃ x,
      (if symbol.toNat = 16 then done.getLast? else some 0) = some x ∧
      (symbol = 16 ∧ k ≠ 0 → (m.now.work (2720 + (k.toNat - 1))).toNat % 16 = x) ∧
      (¬ (symbol = 16 ∧ k ≠ 0) → x = 0) := by
    by_cases h : symbol.toNat = 16
    · have hne : done.length ≠ 0 := fun h' => hbad ⟨h16iff.mpr h, k0iff.mpr h'⟩
      refine ⟨(m.now.work (2720 + (k.toNat - 1))).toNat % 16, ?_, fun _ => rfl,
        fun h' => absurd ⟨h16iff.mpr h, fun e => hne (k0iff.mp e)⟩ h'⟩
      rw [ite_eq_left h, List.getLast?_eq_getElem?]
      conv => lhs; rw [← mid.lengths]
      rw [Codes.lengthsIn_length, lengthsIn, List.getElem?_map, List.getElem?_range (by omega), ← hsize]
      rfl
    · exact ⟨0, ite_eq_right h, fun h' => absurd (h16iff.mp h'.1) h, fun _ => rfl⟩
  rw [hx] at hspec
  dsimp only at hspec
  have lw := Window.lowest_toNat buf (k := width) (by omega)
  have small := Nat.mod_lt buf.toNat (Nat.two_pow_pos width.toNat)
  have p7 : 2 ^ width.toNat ≤ 2 ^ 7 := Nat.pow_le_pow_right (by decide) r3
  have least11 : least.toNat ≤ 11 ∧ 3 ≤ least.toNat := by
    have := congrArg Prod.snd r1
    simp only at this
    rw [this]
    split
    · decide
    · split <;> decide
  have et : (least + lowest buf width).toNat = least.toNat + buf.toNat % 2 ^ width.toNat := by
    rw [toNat_add_of_le (z := 65536) (by rw [lw]; simp only [UInt64.reduceToNat]; omega), lw]
  have there := hw.there width.toNat (by omega)
  have hdrop : (rest1.drop width.toNat).length = rest1.length - width.toNat := List.length_drop
  refine putRepeat_ends ht hk mid (hw.drop (k := width) (by omega) (ready' := 0) (by omega)).toBuffer
    (by omega) (by omega) ?_ hx1 hx2
  rw [hspec, et, Nat.add_assoc]

/-- **One code length or repeat.** -/
theorem lengthsItem_ends {left total : UInt64} {i buf count k : UInt64} {input : List UInt8}
    {rest0 : Bits} {lens : List Nat} {m0 m : Mem n c size} (ht : total.toNat ≤ 320)
    (hl : ∀ x ∈ lens, x ≤ longestWord) (hc : Complete lens) (hlen : lens.length = 19)
    (hbuilt : Built m0.now.work 2384 2640 7 lens)
    {done : List Nat} {rest : Bits} {j : Nat}
    (hspec : LeanGz.readLengths (codeOf lens) total.toNat [] rest0 =
      LeanGz.readLengths (codeOf lens) total.toNat done rest)
    (hw : Window input 56 i buf count rest)
    (mid : LengthsMid input (codeOf lens) total.toNat rest0 m0 m left k done rest j 1) :
    LengthsTurn input (codeOf lens) total.toNat rest0 m0
      (lengthsItem (left := left) i buf count k m ht) := by
  have hsize := mid.place
  have hpaid := mid.paid
  have hmost := mid.most
  unfold lengthsItem
  by_cases hend : total ≤ k
  · have hend' : total.toNat ≤ k.toNat := hend
    rw [dite_eq_left hend]
    have e : done.length = total.toNat := by omega
    obtain ⟨b1, b2, b3, s3⟩ := keepBits_ends m i buf count
    refine ⟨rest, j, (mid.step.trans (s3.mono fun j h => .inr (.inr (.inr h)))).cast (Nat.add_zero _),
      mid.fewer, .inl ⟨done, ?_, e, ?_, ?_, ⟨by rw [b1, b2, b3]; exact hw.toBuffer⟩, by omega⟩⟩
    · rw [hspec, readLengths_eq, ite_eq_left e]
    · rw [Codes.lengthsIn_congr (fun i _ => s3.same _ (by omega)), ← e]; exact mid.lengths
    · rw [s3.same _ (by omega)]; exact mid.status
  · have hend' : k.toNat < total.toNat := Nat.lt_of_not_le hend
    rw [dite_eq_right hend]
    rw [readLengths_eq _ _ done, ite_eq_right (by omega)] at hspec
    obtain ⟨entry, m1, j1, er, hr, _, hk1, s1⟩ := read_spec 127 buf rest m Codes.lengths
      (by decide) hl (.inl hc) (by rw [hlen]; decide)
      (hbuilt.congr (slots := 32) (by omega)
        (fun j _ _ => mid.step.same j (by unfold LengthsUsed; omega))
        (fun j _ _ => mid.step.same j (by unfold LengthsUsed; omega)))
      (fun j hj => hw.exact_ j (by omega))
    rw [show (7 : UInt64).toNat = 7 from rfl] at hk1
    rw [show (2640 : UInt64).toNat = 2640 from rfl] at s1
    have mid1 : LengthsMid input (codeOf lens) total.toNat rest0 m0 m1 left k done rest (j + j1) 9 :=
      { place := hsize, most := hmost, left := mid.left
        lengths := (Codes.lengthsIn_congr (fun i _ => s1.same _ (by omega))).trans mid.lengths
        step := mid.step.trans (s1.mono (s' := LengthsUsed) fun _ h => .inr (.inl h))
        status := (s1.same 3104 (by omega)).trans mid.status
        fewer := mid.fewer
        paid := by omega }
    rw [er]
    have eb := and_15 entry
    have es := shift_4 entry
    have hb15 : entry.toNat % 16 < 16 := Nat.mod_lt _ (by decide)
    have there := hw.there (entry.toNat % 16) (by omega)
    by_cases h0 : entry = 0
    · rw [ite_eq_left h0]
      rw [ite_eq_left (by rw [h0]; rfl)] at hr
      exact mid1.refuse (by decide) (why := .badSymbol) rfl (by rw [hspec, hr])
    have h0' : entry.toNat ≠ 0 := fun e => h0 (UInt64.toNat_inj.mp e)
    rw [ite_eq_right h0]
    rw [ite_eq_right h0'] at hr
    by_cases hc1 : count < entry &&& 15
    · have hc1' : count.toNat < (entry &&& 15).toNat := hc1
      rw [ite_eq_left hc1]
      rw [ite_eq_left (by omega)] at hr
      exact mid1.refuse (by decide) (why := .truncated) rfl (by rw [hspec, hr])
    have hc1' : ¬ count.toNat < (entry &&& 15).toNat := hc1
    rw [ite_eq_right hc1]
    rw [ite_eq_right (by omega)] at hr
    have shorter := Code.read_shorter hr
    have hsym : entry.toNat / 16 < 19 := hlen ▸ read_lt hr
    have w1 := hw.drop (k := entry &&& 15) (by omega) (ready' := 41) (by omega)
    rw [eb] at w1
    rw [hr] at hspec
    exact putLength_ends ht hend' mid1 w1 shorter (by omega) (by rw [es]; exact hspec)

/-- **The code lengths.** -/
theorem readLengths_ends (t : Input n) (total : UInt64) (m : Mem n c size) (ht : total.toNat ≤ 320)
    {rest : Bits} {lens : List Nat} (hl : ∀ x ∈ lens, x ≤ longestWord) (hc : Complete lens)
    (hlen : lens.length = 19) (hbuilt : Built m.now.work 2384 2640 7 lens)
    (hread : Reading t.bytes m.now.work rest) (htail : Tail m.now.work t.bytes)
    (status : m.now.work 3104 = going) :
    LengthsEnd t.bytes (codeOf lens) total.toNat rest m (readLengths t total m ht) := by
  unfold readLengths withBits
  simp only [Mem.withWork_eq]
  refine loop_rule (LengthsGo t.bytes (codeOf lens) total.toNat rest m)
    (LengthsEnd t.bytes (codeOf lens) total.toNat rest m) ?_ ?_ _
    ⟨[], rest, 0, rfl, Nat.zero_le _, ?_, rfl, rfl, by plain; exact hread.buffer,
      ((Step.refl.note _ _).note _ _).note _ _, by plain; exact status, Nat.le_refl _, by simp⟩
  · rintro left i buf count k m1 h0 _ ⟨done, rest1, j, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10⟩
    have e := toNat_pred h0
    obtain ⟨i', buf', count', m2, e1, hw, s2⟩ := refill_ends t i buf count m1.tick g6
      (fun j h1 h2 => by
        rw [Mem.now_tick, g7.same _ (by unfold LengthsUsed; omega)]; exact htail j h1 h2)
    rw [e1]
    have g := lengthsItem_ends (left := left - 1) (k := k) (m := m2) ht hl hc hlen hbuilt g4 hw
      { place := g1, most := g2, left := by omega
        lengths := (Codes.lengthsIn_congr (fun i _ => s2.same _ (fun h => h))).trans
          (by plain; exact g5)
        step := g7.tick.trans (s2.mono (fun _ h => h.elim))
        status := (s2.same _ (fun h => h)).trans (by plain; exact g8)
        fewer := g9
        paid := by omega }
    generalize lengthsItem _ _ _ _ _ _ = r at g ⊢
    cases r <;> exact g
  · rintro i buf count k m1 _ ⟨done, rest1, j, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10⟩
    simp only [UInt64.toNat_zero] at g3
    omega
  · rw [toNat_add_of_le (z := 1000) (by simp only [UInt64.reduceToNat]; omega)]
    exact Nat.le_refl _

/-! ## The header -/

/-- How many lengths there are. -/
theorem counts_ends {input : List UInt8} {i buf count : UInt64} {rest : Bits}
    (hw : Window input 56 i buf count rest) :
    readCounts rest = if count.toNat < 14 then .error .truncated
      else if 286 < ((buf &&& 31) + 257).toNat then .error .badCodeLengths
      else .ok ((((buf &&& 31) + 257).toNat, (((buf >>> 5) &&& 31) + 1).toNat,
        (((buf >>> 10) &&& 15) + 4).toNat), rest.drop 14) := by
  have a1 : (buf &&& 31).toNat = buf.toNat % 2 ^ 5 := and_low _ 5 _ rfl
  have a2 : ((buf >>> 5) &&& 31).toNat = (buf >>> 5).toNat % 2 ^ 5 := and_low _ 5 _ rfl
  have a3 : ((buf >>> 10) &&& 15).toNat = (buf >>> 5 >>> 5).toNat % 2 ^ 4 := by
    rw [and_low _ 4 _ rfl]
    congr 1
  have m1 := Nat.mod_lt buf.toNat (show 2 ^ 5 > 0 by decide)
  have m2 := Nat.mod_lt (buf >>> 5).toNat (show 2 ^ 5 > 0 by decide)
  have m3 := Nat.mod_lt (buf >>> 5 >>> 5).toNat (show 2 ^ 4 > 0 by decide)
  have b1 : ((buf &&& 31) + 257).toNat = buf.toNat % 2 ^ 5 + 257 := by
    rw [toNat_add_of_le (z := 1000) (by simp only [UInt64.reduceToNat]; omega), a1]; rfl
  have b2 : (((buf >>> 5) &&& 31) + 1).toNat = (buf >>> 5).toNat % 2 ^ 5 + 1 := by
    rw [toNat_add_of_le (z := 1000) (by simp only [UInt64.reduceToNat]; omega), a2]; rfl
  have b3 : (((buf >>> 10) &&& 15) + 4).toNat = (buf >>> 5 >>> 5).toNat % 2 ^ 4 + 4 := by
    rw [toNat_add_of_le (z := 1000) (by simp only [UInt64.reduceToNat]; omega), a3]; rfl
  rw [b1, b2, b3]
  have e5 : (5 : UInt64).toNat = 5 := rfl
  unfold readCounts
  simp only [bind, Except.bind]
  rw [hw.number (k := 5) (by omega)]
  by_cases h5 : count.toNat < 5
  · simp only [h5, ite_true, show count.toNat < 14 by omega]
  have w2 := hw.drop (k := 5) (by omega) (ready' := 51) (by omega)
  have c2 := sub_toNat (x := count) (y := 5) (by omega)
  rw [e5] at w2 c2
  simp only [h5, ite_false]
  rw [w2.number (k := 5) (by omega)]
  by_cases h10 : count.toNat < 10
  · simp only [show (count - 5).toNat < 5 by omega, ite_true, show count.toNat < 14 by omega]
  have w3 := w2.drop (k := 5) (by omega) (ready' := 46) (by omega)
  have c3 := sub_toNat (x := count - 5) (y := 5) (by omega)
  rw [e5] at w3 c3
  simp only [show ¬ (count - 5).toNat < 5 by omega, ite_false]
  rw [w3.number (k := 4) (by omega)]
  by_cases h14 : count.toNat < 14
  · simp only [show (count - 5 - 5).toNat < 4 by omega, ite_true, h14]
  simp only [show ¬ (count - 5 - 5).toNat < 4 by omega, ite_false, h14, List.drop_drop, Nat.reduceAdd]
  by_cases h : buf.toNat % 2 ^ 5 + 257 ≤ 286
  · rw [ite_eq_left h, ite_eq_right (by omega)]
  · rw [ite_eq_right h, ite_eq_left (by omega)]

/-- Codes that are accepted are acceptable. -/
theorem codesOf_ok {literals distances : List Nat} {codes : LeanGz.Codes}
    (h : codesOf literals distances = .ok codes) : literals.getD 256 0 ≠ 0 ∧ Complete literals ∧
      (Complete distances ∨ FewDistances distances) := by
  unfold codesOf at h
  split at h
  · assumption
  · cases h

theorem unlessAnswered_eq (m : Mem n c size) (next : Mem n c size → Mem n c size) :
    unlessAnswered m next = if m.now.work 3104 = going then next (m.noteWork statusAt (by decide))
      else m.noteWork statusAt (by decide) := by
  rw [unlessAnswered, Mem.withWork_eq]; rfl

/-- The words that the header changes, before its end. -/
def HeaderUsed (j : Nat) : Prop := j < 3040 ∨ j = 3104 ∨ 3107 ≤ j ∧ j ≤ 3109

/-- **The header of a block with its own codes.** -/
theorem headerDynamic_ends (t : Input n) {old : Nat → UInt8} {first a b : Nat}
    {i buf count o last : UInt64} {m : Mem n c size}
    {out : Array UInt8} {rest : Bits} {whole : Decoded} {bits : Nat}
    (hold : Holds old first m out) (written : o.toNat = out.size) (room : out.size ≤ c.toNat)
    (hw : Window t.bytes 56 i buf count rest) (hwritten : m.now.work 3106 = o)
    (lasting : Lasting t.bytes m.now.work)
    (status : m.now.work 3104 = going) (hlast : m.now.work 3113 = last)
    (fewer : rest.length ≤ bits)
    (paid : m.rounds + owed m.now.work + 128 * rest.length + a ≤ b + 2 * out.size)
    (hwhole : whole = afterBlock c.toNat (last ≠ 0) (readBlock 2 c.toNat rest out)) :
    Opened t.bytes old first out whole last a b bits (headerDynamic t i buf count m) := by
  have paid0 : m.rounds + 128 * rest.length + a ≤ b + 2 * out.size := by omega
  have failed : ∀ {why}, readCodes rest = .error why → whole = (out, .error why) := fun h => by
    rw [hwhole, readBlock, h]; rfl
  have counts := counts_ends hw
  have hcodes : readCodes rest = readCodes rest := rfl
  conv at hcodes => rhs; simp only [readCodes]
  rw [counts] at hcodes
  unfold headerDynamic
  by_cases h14 : count < 14
  · have h14' : count.toNat < 14 := h14
    rw [ite_eq_left h14]
    exact .refuse hold fewer (by omega) (why := .truncated) rfl (failed (by
      rw [hcodes, ite_eq_left h14']; rfl))
  have h14' : ¬ count.toNat < 14 := h14
  rw [ite_eq_right h14]
  rw [ite_eq_right h14'] at hcodes
  dsimp only
  have lbound : ((buf &&& 31) + 257).toNat ≥ 257 := by
    have : (buf &&& 31).toNat ≤ 31 := by rw [UInt64.toNat_and]; exact Nat.and_le_right
    rw [toNat_add_of_le (z := 1000) (by simp only [UInt64.reduceToNat]; omega)]
    simp only [UInt64.reduceToNat]; omega
  have dbound : (((buf >>> 5) &&& 31) + 1).toNat ≤ 32 := by
    have : ((buf >>> 5) &&& 31).toNat ≤ 31 := by rw [UInt64.toNat_and]; exact Nat.and_le_right
    rw [toNat_add_of_le (z := 1000) (by simp only [UInt64.reduceToNat]; omega)]
    simp only [UInt64.reduceToNat]; omega
  have nbound : 4 ≤ (((buf >>> 10) &&& 15) + 4).toNat ∧ (((buf >>> 10) &&& 15) + 4).toNat ≤ 19 := by
    have : ((buf >>> 10) &&& 15).toNat ≤ 15 := by rw [UInt64.toNat_and]; exact Nat.and_le_right
    rw [toNat_add_of_le (z := 1000) (by simp only [UInt64.reduceToNat]; omega)]
    simp only [UInt64.reduceToNat]; omega
  have w1 := hw.drop (k := 14) (by simp only [UInt64.reduceToNat]; omega) (ready' := 0) (by decide)
  rw [show (14 : UInt64).toNat = 14 from rfl] at w1
  have hdrop : (rest.drop 14).length = rest.length - 14 := List.length_drop
  have there := hw.there 14 (by omega)
  by_cases h286 : 286 < (buf &&& 31) + 257
  · have h286' : 286 < ((buf &&& 31) + 257).toNat := h286
    rw [dite_eq_left h286]
    exact .refuse hold fewer (by omega) (why := .badCodeLengths) rfl (failed (by
      rw [hcodes, ite_eq_left h286']; rfl))
  have h286' : ¬ 286 < ((buf &&& 31) + 257).toNat := h286
  rw [dite_eq_right h286]
  rw [ite_eq_right h286'] at hcodes
  simp only [bind, Except.bind] at hcodes
  generalize rest.drop 14 = rest1 at w1 hdrop hcodes
  -- The lengths of the length code.
  obtain ⟨s1, v1⟩ := store_ends Codes.lengthsAt 19 (fun _ => 0) m (by decide)
  generalize store Codes.lengthsAt 19 (fun _ => 0) m _ = m1 at s1 v1 ⊢
  rw [show (Codes.lengthsAt : UInt64).toNat = 2720 from rfl,
    show (19 : UInt64).toNat = 19 from rfl] at s1 v1
  have t1 : Tail m1.now.work t.bytes := fun j h1 h2 => by
    rw [s1.same _ (by omega)]; exact lasting.tail j h1 h2
  obtain ⟨k2, hk2, s2, hthrees⟩ := readThrees_ends t (((buf >>> 10) &&& 15) + 4) i (buf >>> 14)
    (count - 14) m1 nbound.2 w1.toBuffer t1 ((s1.same _ (by omega)).trans status) (fun s hs => by
      have := v1 (.ofNat s) (by rw [UInt64.toNat_ofNat_of_lt' (by show s < 2 ^ 64; omega)]; exact hs)
      rwa [UInt64.toNat_ofNat_of_lt' (by show s < 2 ^ 64; omega)] at this)
  generalize readThrees t (((buf >>> 10) &&& 15) + 4) i (buf >>> 14) (count - 14) m1 = m2
    at s2 hthrees ⊢
  have S2 := (s1.mono (s' := HeaderUsed) fun j h => .inl (by omega)).trans
    (s2.mono (s' := HeaderUsed) fun j h => by unfold ThreesUsed at h; unfold HeaderUsed; omega)
  have R2 := S2.rounds
  rw [unlessAnswered_eq]
  simp only [readLengthCode, bind, Except.bind] at hcodes
  rcases hthrees with ⟨sent, rest2, h1, h2, h3, h4, h5⟩ | ⟨h1, h2⟩
  rotate_left
  · rw [ite_eq_right (by rw [h2]; decide)]
    rw [h1] at hcodes
    exact ⟨hold.step (S2.note _ _), rest, fewer, .inr ⟨by
      rw [Mem.rounds_noteWork]; omega, .truncated, by
      plain; rw [h2]; rfl, failed hcodes⟩⟩
  rw [ite_eq_left h2]
  rw [h1] at hcodes
  dsimp only at hcodes
  rw [← h5] at hcodes
  -- Its tables.
  obtain ⟨v, m3, k3, e3, hcase, hk3, s3⟩ := Codes.buildLengths_ends (m2.noteWork statusAt (by decide))
    Prod.mk
  rw [Codes.buildLengths_next, e3]
  have S3 := ((S2.note statusAt (by decide)).trans (s3.mono (s' := HeaderUsed) fun j h => .inl (by omega)))
  have R3 := S3.rounds
  replace s3 := s3.after_note
  simp only [Mem.now_noteWork] at hcase ⊢
  rcases hcase with ⟨rfl, hcomplete, hbuilt⟩ | ⟨rfl, hcomplete⟩
  rotate_left
  · rw [ite_eq_left rfl]
    rw [ite_eq_right hcomplete] at hcodes
    exact .refuse (rest := rest) (hold.step S3) fewer (by omega) (why := .badCodeLengths) rfl
      (failed hcodes)
  rw [ite_eq_right (by decide)]
  rw [ite_eq_left hcomplete] at hcodes
  dsimp only at hcodes
  -- The lengths of the codes.
  generalize hlens : lengthsIn m2.now.work 2720 19 = lens at hcomplete hbuilt hcodes
  have hlens19 : lens.length = 19 := by rw [← hlens]; exact Codes.lengthsIn_length _ _ _
  have hlensle : ∀ x ∈ lens, x ≤ longestWord := by rw [← hlens]; exact Codes.lengthsIn_le _ _ _
  have etotal := toNat_add_of_le (x := (buf &&& 31) + 257) (y := ((buf >>> 5) &&& 31) + 1) (z := 1000)
    (Nat.le_trans (Nat.add_le_add (Nat.le_of_not_lt h286') dbound) (by decide))
  have hlengths : ∀ (total : UInt64) (ht : total.toNat ≤ 320) (d : Nat),
      total.toNat = ((buf &&& 31) + 257).toNat + d →
      LengthsEnd t.bytes (codeOf lens) total.toNat rest2 m3 (readLengths t total m3 ht) :=
    fun total ht _ _ => readLengths_ends t total m3 ht hlensle hcomplete hlens19 hbuilt ⟨by
      rw [s3.same _ (by omega), s3.same _ (by omega), s3.same _ (by omega)]; exact h3.buffer⟩
      (fun j h1 h2 => by
        rw [S3.same _ (by unfold HeaderUsed; omega)]; exact lasting.tail j h1 h2)
      ((s3.same _ (by omega)).trans h2)
  have hlengths := hlengths _ (by rw [etotal]; omega) _ etotal
  generalize readLengths t _ m3 _ = m4 at hlengths ⊢
  rw [etotal] at hlengths
  obtain ⟨rest3, k4, s4, f4, hcase⟩ := hlengths
  have S4 := S3.trans (s4.mono (s' := HeaderUsed) fun j h => by
    unfold LengthsUsed at h; unfold HeaderUsed; omega)
  have R4 := S4.rounds
  rw [unlessAnswered_eq]
  rcases hcase with ⟨all, g1, g2, g3, g4, g5, g6⟩ | ⟨g1, why, g2, g3⟩
  rotate_left
  · have : m4.now.work 3104 ≠ going := fun h => by rw [h] at g3; cases g3
    rw [ite_eq_right this]
    rw [g2] at hcodes
    exact ⟨hold.step (S4.note _ _), rest3, by omega, .inr ⟨by
      rw [Mem.rounds_noteWork]; omega, why, by plain; exact g3, failed hcodes⟩⟩
  rw [ite_eq_left g4]
  rw [g1] at hcodes
  dsimp only at hcodes
  -- The tables of the codes.
  obtain ⟨v, m5, k5, e5, hcase, hk5, s5⟩ := Codes.buildBlock_ends ((buf &&& 31) + 257)
    (((buf >>> 5) &&& 31) + 1) (m4.noteWork statusAt (by decide)) Prod.mk (by omega) dbound
  rw [Codes.buildBlock_next, e5]
  have S5 := ((S4.note statusAt (by decide)).trans (s5.mono (s' := HeaderUsed) fun j h => .inl (by omega)))
  have R5 := S5.rounds
  replace s5 := s5.after_note
  simp only [Mem.now_noteWork] at hcase ⊢
  rw [lengthsIn_add] at g3
  have l1 := Codes.lengthsIn_length m4.now.work 2720 ((buf &&& 31) + 257).toNat
  have l2 := Codes.lengthsIn_length m4.now.work (2720 + ((buf &&& 31) + 257).toNat)
    (((buf >>> 5) &&& 31) + 1).toNat
  have le1 := Codes.lengthsIn_le m4.now.work 2720 ((buf &&& 31) + 257).toNat
  have le2 := Codes.lengthsIn_le m4.now.work (2720 + ((buf &&& 31) + 257).toNat)
    (((buf >>> 5) &&& 31) + 1).toNat
  generalize lengthsIn m4.now.work 2720 ((buf &&& 31) + 257).toNat = lit at hcase g3 l1 le1
  generalize lengthsIn m4.now.work (2720 + ((buf &&& 31) + 257).toNat)
    (((buf >>> 5) &&& 31) + 1).toNat = dist at hcase g3 l2 le2
  rw [← g3, ← l1, List.take_left, List.drop_left] at hcodes
  rcases hcase with ⟨rfl, hok, b1, b2⟩ | ⟨rfl, hbad⟩
  rotate_left
  · have e : started 0 0 m5 = answer m5 6 := rfl
    rw [e]
    rw [hbad] at hcodes
    exact .refuse (rest := rest3) (hold.step S5) (by omega) (by omega) (why := .badCodeLengths) rfl
      (failed hcodes)
  rw [hok] at hcodes
  have same : ∀ j, 3040 ≤ j → j ≠ 3104 → ¬ (3107 ≤ j ∧ j ≤ 3109) → m5.now.work j = m.now.work j :=
    fun j h1 h2 h3 => S5.same j (by unfold HeaderUsed; omega)
  have good := codesOf_ok hok
  refine started_ends (codes := ⟨codeOf lit, codeOf dist⟩) (i := m4.now.work 3107)
    (buf := m4.now.work 3108) (count := m4.now.work 3109) (rest := rest3) (hold.step S5) written room
    ⟨s5.same _ (by omega), s5.same _ (by omega), s5.same _ (by omega),
      (same _ (by omega) (by omega) (by omega)).trans hwritten⟩ g5.buffer
    ⟨fun k e he => ?_, fun k e he => ?_⟩ (fun j h1 h2 => ?_)
    ⟨lit, dist, rfl, le1, le2, good.2.1, good.2.2, by omega, by omega, b1, b2⟩ (fun h => by cases h) ?_ ?_ (by omega)
    ?_ ?_
  · have : k < 29 := (List.getElem?_eq_some_iff.mp he).1
    rw [same _ (by omega) (by omega) (by omega)]; exact lasting.bases.lengths k e he
  · have : k < 30 := (List.getElem?_eq_some_iff.mp he).1
    rw [same _ (by omega) (by omega) (by omega)]; exact lasting.bases.distances k e he
  · rw [same _ (by omega) (by omega) (by omega)]; exact lasting.tail j h1 h2
  · rw [s5.same _ (by omega)]; exact g4
  · rw [same _ (by omega) (by omega) (by omega)]; exact hlast
  · rw [ite_eq_right (by decide)]; omega
  · rw [hwhole, readBlock, hcodes]; rfl

end LeanGz.Core.Inflate
