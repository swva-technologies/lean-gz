-- SPDX-License-Identifier: MIT
import LeanGz.Codes.Refinement.Build
import LeanGz.Inflate.Spec

/-!
# The code tables do what the specification says

`read_spec`: with tables that are `Built`, `read` gives the same symbol, the same rest and the same
refusal as the specification's `Code.read`, on every input. `buildBlock_ends`: a block's code lengths
are refused exactly if the specification's `codesOf` refuses them, and otherwise both of its codes
have their tables. Both also bound the rounds and say which words may have changed. That every load
and store is inside the work area needs no theorem here: a `Mem` carries that proof.
-/

namespace LeanGz.Core.Codes

variable {n c w : UInt64} {main aux p slots : UInt64}

/-! ## Reading -/

theorem readLong_ends {lengths : List Nat} (bits : UInt64) (m : Mem n c w)
    (h : Room w main aux p slots) (hl : ∀ x ∈ lengths, x ≤ longestWord)
    (hu : used lengths ≤ 2 ^ longestWord) (hlen : lengths.length ≤ slots.toNat)
    (hb : Built m.now.work main.toNat aux.toNat p.toNat lengths)
    (short : ∀ s, StartsWord lengths bits.toNat.testBit s → p.toNat < lengths.getD s 0) :
    let m' := readLong bits m h
    Right lengths (fun _ => True) bits.toNat.testBit (m'.now.work aux.toNat).toNat ∧
      ∃ k, k ≤ 15 - p.toNat ∧ Step m m' k (· = aux.toNat) := by
  have hw := w.toNat_lt
  have hin := h.inside
  have hmost := h.most
  have e15 : (15 - p).toNat = 15 - p.toNat := UInt64.toNat_sub_of_le 15 p
    (UInt64.le_iff_toNat_le.mpr hmost)
  have e1 : (p + 1).toNat = p.toNat + 1 := toNat_add_of_le (z := 32) (by
    simp only [UInt64.reduceToNat]; omega)
  intro m'
  show Right _ _ _ ((readLong bits m h).now.work _).toNat ∧ ∃ k, _ ∧ Step m (readLong bits m h) _ _
  unfold readLong
  refine loop_rule (fun left i _ _ _ m' => i.toNat + left.toNat = 16 ∧ 1 ≤ i.toNat ∧
      p.toNat + 1 ≤ i.toNat ∧
      (∀ s, StartsWord lengths bits.toNat.testBit s → i.toNat ≤ lengths.getD s 0) ∧
      Step m m' (i.toNat - (p.toNat + 1)) (· = aux.toNat) ∧ m'.now = m.now)
    (fun m' : Mem n c w =>
      Right lengths (fun _ => True) bits.toNat.testBit (m'.now.work aux.toNat).toNat ∧
      ∃ k, k ≤ 15 - p.toNat ∧ Step m m' k (· = aux.toNat)) ?_ ?_ _
    ⟨by omega, by omega, by omega, fun s hs => by have := short s hs; omega,
      Step.refl.cast (by omega), rfl⟩
  · rintro left i _ _ _ m' h0 _ ⟨hi, hi1, hip, hpast, hst, hnow⟩
    have e := toNat_pred h0
    have hsucc : (i + 1).toNat = i.toNat + 1 := toNat_add_of_le (z := 32) (by
      simp only [UInt64.reduceToNat]; omega)
    have a0 := h.at_ (i := i) (by omega)
    have a16 := h.address 16 i (by simp only [UInt64.reduceToNat]; omega)
    simp only [UInt64.reduceToNat] at a16
    have s16 : (16 - i).toNat = 16 - i.toNat :=
      UInt64.toNat_sub_of_le 16 i (by simp only [UInt64.le_iff_toNat_le, UInt64.reduceToNat]; omega)
    have hlimit := hb.measured.limit i.toNat hi1 (by omega)
    have hdiv := reversed_div bits (k := i.toNat) (by omega)
    have hlow := firstWord_le_high hpast
    have below : reversed bits < m'.now.work (aux + i).toNat ↔
        high bits.toNat.testBit i.toNat < firstWord lengths i.toNat + countOf lengths i.toNat := by
      rw [UInt64.lt_iff_toNat_lt, a0, hnow, hlimit, ← hdiv, Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)]
    simp only [Mem.withWork_eq, Mem.now_noteWork, Mem.now_tick]
    by_cases hlt : reversed bits < m'.now.work (aux + i).toNat
    · simp only [hlt, ↓reduceIte]
      have hlt' := below.mp hlt
      obtain ⟨s, hs1, hs2⟩ := exists_rank (lengths := lengths) (n := i.toNat)
        (r := high bits.toNat.testBit i.toNat - firstWord lengths i.toNat) (by omega)
      have hs0 : lengths.getD s 0 ≠ 0 := by omega
      have hplace : placeIn lengths s < lengths.length :=
        Nat.lt_of_lt_of_le ((placeIn_lt_iff hs0 (i.toNat + 1)).mpr (by omega)) (placeOf_le _ _)
      have hk : ((reversed bits >>> (16 - i)) + m'.now.work (aux + (16 + i)).toNat).toNat =
          placeIn lengths s := by
        have fits := firstWord_fits hu (n := i.toNat) (by show _ ≤ 15; omega)
        have p15 : 2 ^ i.toNat ≤ 2 ^ 15 := Nat.pow_le_pow_right (by decide) (by omega)
        have pl := placeOf_le lengths i.toNat
        have hshift : (reversed bits >>> (16 - i)).toNat = high bits.toNat.testBit i.toNat := by
          rw [UInt64.toNat_shiftRight, s16, Nat.mod_eq_of_lt (show 16 - i.toNat < 64 by omega),
            Nat.shiftRight_eq_div_pow, hdiv]
        rw [a16, hnow, hb.measured.shift i.toNat hi1 (by omega), UInt64.toNat_add, hshift,
          UInt64.toNat_sub, UInt64.toNat_ofNat_of_lt' (by show _ < 2 ^ 64; omega),
          UInt64.toNat_ofNat_of_lt' (by show _ < 2 ^ 64; omega), placeIn, hs1, hs2]
        rw [placeIn, hs1, hs2] at hplace
        omega
      have fits : (reversed bits >>> (16 - i)) + m'.now.work (aux + (16 + i)).toNat < slots :=
        UInt64.lt_iff_toNat_lt.mpr (by rw [hk]; omega)
      simp only [fits, ↓reduceDIte]
      have a48 := h.address 48 ((reversed bits >>> (16 - i)) + m'.now.work (aux + (16 + i)).toNat)
        (by rw [hk]; simp only [UInt64.reduceToNat]; omega)
      simp only [UInt64.reduceToNat] at a48
      rw [hk] at a48
      refine ⟨?_, _, ?_, (((hst.tick.note _ _).note _ _).note _ _).set _ _ _ rfl⟩
      · rw [Mem.work_setWork, ite_eq_left rfl, a48, hnow, hb.sorted s hs0]
        exact .inl ⟨s, trivial, ⟨hs0, by rw [valueOf, hs1, hs2]; omega⟩, rfl⟩
      · omega
    · simp only [hlt, ↓reduceIte]
      have hge := fun h => hlt (below.mpr h)
      refine ⟨by omega, by omega, by omega, fun s hs => ?_, ?_, by plain; exact hnow⟩
      · have h1 := hpast s hs
        have : lengths.getD s 0 ≠ i.toNat := fun e' => hge (by
          have h2 := hs.2; have h3 := valueOf_lt hs.1
          rw [e'] at h2 h3; omega)
        omega
      · exact (hst.tick.note _ _).cast (by omega)
  · rintro i _ _ _ m' _ ⟨hi, hi1, hip, hpast, hst, hnow⟩
    have hi' : i.toNat = 16 := by simpa using hi
    refine ⟨.inr ⟨by rw [Mem.work_setWork, ite_eq_left rfl]; rfl, fun s _ hs => ?_⟩, _, ?_,
      hst.set _ _ _ rfl⟩
    · have := hpast s hs
      have : lengths.getD s 0 ≤ 15 := getD_le hl s
      omega
    · omega

/-- **Reading.** With the tables of a code, what `read` goes on with is right for the next bits. So
`Right.read` says that it is what the specification's `Code.read` gives. The tables stay as they are. -/
theorem read_ends {α : Type} {lengths : List Nat} (mask bits : UInt64) (m : Mem n c w)
    (h : Room w main aux p slots) (hmask) (next : UInt64 → Mem n c w → α)
    (hl : ∀ x ∈ lengths, x ≤ longestWord) (hu : used lengths ≤ 2 ^ longestWord)
    (hlen : lengths.length ≤ slots.toNat)
    (hb : Built m.now.work main.toNat aux.toNat p.toNat lengths) :
    ∃ entry m' k, read mask bits m h hmask next = next entry m' ∧
      Right lengths (fun _ => True) bits.toNat.testBit entry.toNat ∧
      k ≤ 15 - p.toNat ∧ Step m m' k (· = aux.toNat) := by
  have hw := w.toNat_lt
  have hin := h.inside
  have hap := h.apart
  have hpos := Nat.two_pow_pos p.toNat
  have hidx : (bits &&& mask).toNat = bits.toNat % 2 ^ p.toNat := by
    rw [UInt64.toNat_and, hmask, Nat.and_two_pow_sub_one_eq_mod]
  have hlt := Nat.mod_lt bits.toNat hpos
  have ha : (main + (bits &&& mask)).toNat = main.toNat + bits.toNat % 2 ^ p.toNat := by
    rw [toNat_add_of_le (z := w) (by omega), hidx]
  have hsame : ∀ s, lengths.getD s 0 ≤ p.toNat →
      (StartsWord lengths (bits.toNat % 2 ^ p.toNat).testBit s ↔
        StartsWord lengths bits.toNat.testBit s) := fun s hs => by
    rw [StartsWord, StartsWord, high_congr fun j hj => ?_]
    rw [Nat.testBit_mod_two_pow, decide_eq_true (by omega), Bool.true_and]
  have ht := hb.table _ hlt
  unfold read
  simp only [Mem.withWork_eq]
  rw [← ha] at ht
  by_cases h0 : m.now.work (main + (bits &&& mask)).toNat = 0
  · rw [ite_eq_right (fun hne => hne h0)]
    have short : ∀ s, StartsWord lengths bits.toNat.testBit s → p.toNat < lengths.getD s 0 := by
      intro s hs
      refine Nat.lt_of_not_le fun hle => ?_
      rcases ht with ⟨t, t1, t2, t3⟩ | ⟨_, t1⟩
      · rw [h0] at t3
        have := t2.1
        have : (0 : UInt64).toNat = 0 := rfl
        omega
      · exact t1 s ((placeIn_lt_iff hs.1 _).mpr (by omega)) ((hsame s hle).mpr hs)
    obtain ⟨r1, k, hk, r2⟩ := readLong_ends bits
      (m.noteWork (main + (bits &&& mask)) (by rw [ha]; omega)) h hl hu hlen (by plain; exact hb) short
    exact ⟨_, _, k, rfl, r1, hk, (((Step.refl.note _ _).trans r2).cast (Nat.zero_add _)).note _ _⟩
  · rw [ite_eq_left h0]
    refine ⟨_, _, 0, rfl, ?_, Nat.zero_le _, Step.refl.note _ _⟩
    rcases ht with ⟨t, t1, t2, t3⟩ | ⟨t1, _⟩
    · have := (placeIn_lt_iff t2.1 _).mp t1
      exact .inl ⟨t, trivial, (hsame t (by omega)).mp t2, t3⟩
    · exact absurd (UInt64.toNat_inj.mp t1) h0

/-- Where `read` goes on does not change what it goes on with. -/
theorem read_next {α : Type} (mask bits : UInt64) (m : Mem n c w) (h : Room w main aux p slots)
    (hmask) (next : UInt64 → Mem n c w → α) : read mask bits m h hmask next =
      next (read mask bits m h hmask Prod.mk).1 (read mask bits m h hmask Prod.mk).2 := by
  unfold read
  simp only [Mem.withWork_eq]
  split <;> rfl

/-- **A symbol.** `bits` holds the next 15 bits of `rest`, with zeros after its end. With the tables of
an acceptable code, what `read` goes on with says what the specification reads: 0 for no word, and
otherwise 16 times the symbol, plus the length of its word. It takes at most `15 - p` rounds, and the
tables stay good. -/
theorem read_spec {lengths : List Nat} (mask bits : UInt64) (rest : Bits)
    (m : Mem n c w) (h : Room w main aux p slots) (hmask)
    (hl : ∀ x ∈ lengths, x ≤ longestWord) (ok : Complete lengths ∨ FewDistances lengths)
    (hlen : lengths.length ≤ slots.toNat)
    (hb : Built m.now.work main.toNat aux.toNat p.toNat lengths)
    (hbits : ∀ i, i < 15 → bits.toNat.testBit i = padded rest i) :
    ∃ entry m' k, (∀ {α : Type} (next : UInt64 → Mem n c w → α),
        read mask bits m h hmask next = next entry m') ∧
      (codeOf lengths).read rest =
        (if entry.toNat = 0 then .error .badSymbol
        else if rest.length < entry.toNat % 16 then .error .truncated
        else .ok (entry.toNat / 16, rest.drop (entry.toNat % 16))) ∧
      Built m'.now.work main.toNat aux.toNat p.toNat lengths ∧
      k ≤ 15 - p.toNat ∧ Step m m' k (· = aux.toNat) := by
  obtain ⟨entry, m', k, e, hr, hk, hst⟩ :=
    read_ends mask bits m h hmask Prod.mk hl (used_le hl ok) hlen hb
  have hap := h.apart
  refine ⟨entry, m', k, fun next => ?_, hr.read hl ok hbits, hb.congr hlen
    (fun j _ _ => hst.same j (by omega)) (fun j _ _ => hst.same j (by omega)), hk, hst⟩
  rw [read_next, e]

/-! ## The tables of a block -/

theorem buildBlock_next {α : Type} (count count' : UInt64) (m : Mem n c size)
    (next : UInt64 → Mem n c size → α) : buildBlock count count' m next =
      next (buildBlock count count' m Prod.mk).1 (buildBlock count count' m Prod.mk).2 := by
  unfold buildBlock
  simp only [Mem.withWork_eq]
  repeat' split
  all_goals rfl

theorem buildLengths_next {α : Type} (m : Mem n c size) (next : UInt64 → Mem n c size → α) :
    buildLengths m next = next (buildLengths m Prod.mk).1 (buildLengths m Prod.mk).2 := by
  unfold buildLengths
  simp only [Mem.withWork_eq]
  split <;> rfl

/-- **The codes of a block.** From its code lengths, `count` for literals and then `count'` for
distances, `buildBlock` goes on with 1 if the specification accepts them and with 0 if it refuses
them. If it accepts them, both codes have their tables. -/
theorem buildBlock_ends {α : Type} (count count' : UInt64) (m : Mem n c size)
    (next : UInt64 → Mem n c size → α) (h1 : count.toNat ≤ 288) (h2 : count'.toNat ≤ 32) :
    let literals := lengthsIn m.now.work 2720 count.toNat
    let distances := lengthsIn m.now.work (2720 + count.toNat) count'.toNat
    ∃ v m' k, buildBlock count count' m next = next v m' ∧
      (v = 1 ∧ codesOf literals distances = .ok ⟨codeOf literals, codeOf distances⟩ ∧
          Built m'.now.work 0 2048 11 literals ∧ Built m'.now.work 2384 2640 8 distances ∨
        v = 0 ∧ codesOf literals distances = .error .badCodeLengths) ∧
      k ≤ 3 * (count.toNat + count'.toNat) + 1244 ∧ Step m m' k (· < 2720) := by
  intro lit dist
  have r0 : (0 : UInt64).toNat = 0 := rfl
  have r2048 : (2048 : UInt64).toNat = 2048 := rfl
  have r2384 : (2384 : UInt64).toNat = 2384 := rfl
  have r2640 : (2640 : UInt64).toNat = 2640 := rfl
  have r2720 : (lengthsAt : UInt64).toNat = 2720 := rfl
  have refuse : ¬ (lit.getD 256 0 ≠ 0 ∧ Complete lit ∧ (Complete dist ∨ FewDistances dist)) →
      codesOf lit dist = .error .badCodeLengths := fun h => ite_eq_right h
  unfold buildBlock
  rw [dite_eq_left (UInt64.le_iff_toNat_le.mpr h1), dite_eq_left (UInt64.le_iff_toNat_le.mpr h2)]
  by_cases h3 : 256 < count
  · have h3' : 256 < count.toNat := UInt64.lt_iff_toNat_lt.mp h3
    rw [ite_eq_left h3]
    simp only [Mem.withWork_eq]
    have hend : (lengthOf (m.now.work (lengthsAt + 256).toNat)).toNat = lit.getD 256 0 := by
      rw [lengthOf_toNat, lengthsIn_getD _ _ h3']; rfl
    by_cases h4 : lengthOf (m.now.work (lengthsAt + 256).toNat) = 0
    · rw [ite_eq_left h4]
      rw [h4] at hend
      exact ⟨_, _, 0, rfl, .inr ⟨rfl, refuse fun h => h.1 hend.symm⟩, Nat.zero_le _,
        Step.refl.note _ _⟩
    · have h4' : lit.getD 256 0 ≠ 0 := fun e => h4 (UInt64.toNat_inj.mp (hend.trans e))
      rw [ite_eq_right h4]
      obtain ⟨v1, b1, k1, hk1, st1⟩ := build_ends lengthsAt count
        (m.noteWork (lengthsAt + 256) (by decide)) literals (by
          show 2720 + count.toNat ≤ 3120; omega) (.inr (by decide)) h1 (by decide)
      simp only [Mem.now_noteWork] at v1 b1
      rw [r2048] at v1 b1
      generalize build lengthsAt count (m.noteWork (lengthsAt + 256) _) literals _ = m1 at v1 b1 st1 ⊢
      have s1 : Step m m1 k1 (· < 2720) :=
        ((Step.refl.note (lengthsAt + 256) (by decide)).trans (st1.mono fun j hj => by
          simp only [UInt64.reduceToNat] at hj; omega)).cast (Nat.zero_add _)
      change m1.now.work 2048 = judged lit at v1
      change judged lit ≠ 0 → Built m1.now.work 0 2048 11 lit at b1
      rw [show (11 : UInt64).toNat = 11 from rfl] at hk1
      rw [r2048, v1]
      by_cases h5 : judged lit = 1
      · rw [ite_eq_left h5]
        have hc := judged_one.mp h5
        have b1 := b1 (by rw [h5]; decide)
        have hfirst : (lengthsAt + count).toNat = 2720 + count.toNat :=
          toNat_add_of_le (z := size) (by show 2720 + count.toNat ≤ 3120; omega)
        obtain ⟨v2, b2, k2, hk2, st2⟩ := build_ends (lengthsAt + count) count'
          (m1.noteWork 2048 (by decide)) distances (by
            rw [hfirst]; show 2720 + count.toNat + count'.toNat ≤ 3120; omega)
          (.inr (by rw [hfirst]; show 2640 + 48 + 32 ≤ _; omega)) h2 (by decide)
        simp only [Mem.now_noteWork] at v2 b2
        rw [r2640] at v2 b2
        generalize build (lengthsAt + count) count' (m1.noteWork 2048 _) distances _ = m2
          at v2 b2 st2 ⊢
        have hd : lengthsIn m1.now.work (lengthsAt + count).toNat count'.toNat = dist := by
          rw [hfirst]; exact lengthsIn_congr fun i _ => s1.same _ (by omega)
        change m2.now.work 2640 = judged (lengthsIn m1.now.work _ _) at v2
        change judged (lengthsIn m1.now.work _ _) ≠ 0 → Built m2.now.work 2384 2640 8
          (lengthsIn m1.now.work _ _) at b2
        rw [hd] at v2 b2
        have s2 : Step m m2 (k1 + k2) (· < 2720) := (s1.note 2048 (by decide)).trans
          (st2.mono fun j hj => by simp only [UInt64.reduceToNat] at hj; omega)
        have hk : k1 + k2 ≤ 3 * (count.toNat + count'.toNat) + 1244 := by
          rw [show (8 : UInt64).toNat = 8 from rfl] at hk2; omega
        rw [r2640, v2]
        by_cases h6 : judged dist = 0
        · rw [ite_eq_left h6]
          exact ⟨_, _, _, rfl, .inr ⟨rfl, refuse fun h => judged_ne.mpr h.2.2 h6⟩, hk,
            s2.note _ _⟩
        · rw [ite_eq_right h6]
          refine ⟨_, _, _, rfl, .inl ⟨rfl, ite_eq_left ⟨h4', hc, judged_ne.mp h6⟩, ?_, by plain; exact b2 h6⟩, hk,
            s2.note _ _⟩
          plain
          refine b1.congr (slots := 288) (by rw [lengthsIn_length]; exact h1)
            (fun j _ hj => (st2.same j ?_).trans (by plain))
            (fun j _ hj => (st2.same j ?_).trans (by plain)) <;>
          · simp only [UInt64.reduceToNat]; omega
      · rw [ite_eq_right h5]
        exact ⟨_, _, _, rfl, .inr ⟨rfl, refuse fun h => h5 (judged_one.mpr h.2.1)⟩, by omega,
          s1.note _ _⟩
  · rw [ite_eq_right h3]
    refine ⟨_, _, 0, rfl, .inr ⟨rfl, refuse fun h => h.1 ?_⟩, Nat.zero_le _, .refl⟩
    have : ¬ 256 < count.toNat := fun h => h3 (UInt64.lt_iff_toNat_lt.mpr h)
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [lengthsIn_length]; omega)]; rfl

/-- The code for the code lengths is accepted exactly if it is complete, as `readLengthCode` does. -/
theorem buildLengths_ends {α : Type} (m : Mem n c size) (next : UInt64 → Mem n c size → α) :
    let lengths := lengthsIn m.now.work 2720 19
    ∃ v m' k, buildLengths m next = next v m' ∧
      (v = 1 ∧ Complete lengths ∧ Built m'.now.work 2384 2640 7 lengths ∨
        v = 0 ∧ ¬ Complete lengths) ∧
      k ≤ 167 ∧ Step m m' k (· < 2720) := by
  obtain ⟨v1, b1, k1, hk1, st1⟩ := build_ends lengthsAt 19 m lengths (by decide) (.inr (by decide))
    (by decide) (by decide)
  intro len
  unfold buildLengths
  simp only [Mem.withWork_eq]
  generalize build lengthsAt 19 m lengths _ = m1 at v1 b1 st1 ⊢
  change m1.now.work 2640 = judged len at v1
  change judged len ≠ 0 → Built m1.now.work 2384 2640 7 len at b1
  have s1 : Step m m1 k1 (· < 2720) := st1.mono fun j hj => by
    simp only [UInt64.reduceToNat] at hj; omega
  rw [show (2640 : UInt64).toNat = 2640 from rfl, v1]
  by_cases h : judged len = 1
  · rw [ite_eq_left h]
    exact ⟨_, _, k1, rfl, .inl ⟨rfl, judged_one.mp h, by plain; exact b1 (by rw [h]; decide)⟩, hk1,
      s1.note 2640 (by decide)⟩
  · rw [ite_eq_right h]
    exact ⟨_, _, k1, rfl, .inr ⟨rfl, fun hc => h (judged_one.mpr hc)⟩, hk1,
      s1.note 2640 (by decide)⟩

end LeanGz.Core.Codes
