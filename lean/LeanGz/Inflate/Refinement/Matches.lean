-- SPDX-License-Identifier: MIT
import LeanGz.Codes.Refinement
import LeanGz.Inflate.Refinement.Buffer

/-!
# Reading a match

`readMatch_ends`: after the word of a length, the core reads the same length and distance as the
specification's `readCopy`, or refuses for the same reason.
-/

namespace LeanGz.Core.Inflate

open LeanGz.Core.Codes (size Step Built read_spec lengthsIn)

variable {n c : UInt64} {α : Type}

/-- What a word of status refuses, if it does. -/
noncomputable def refusalOf (status : UInt64) : Option Refusal :=
  if status = 2 then some .truncated
  else if status = 3 then some .badHeader
  else if status = 4 then some .badBlockType
  else if status = 5 then some .badStoredLength
  else if status = 6 then some .badCodeLengths
  else if status = 7 then some .badSymbol
  else if status = 8 then some .distanceTooFar
  else if status = 9 then some .outputFull
  else if status = 10 then some .wrongChecksum
  else if status = 11 then some .wrongLength
  else none

/-- The tables of the lengths and distances that symbols stand for are right. -/
structure Bases (work : Nat → UInt64) : Prop where
  /-- For lengths. -/
  lengths : ∀ k e, lengthTable[k]? = some e → (work (3040 + k)).toNat = 16 * e.1 + e.2
  /-- For distances. -/
  distances : ∀ k e, distanceTable[k]? = some e → (work (3072 + k)).toNat = 16 * e.1 + e.2

/-- The tables of a block's codes are right. -/
def HasTables (work : Nat → UInt64) (codes : LeanGz.Codes) : Prop :=
  ∃ literals distances, codes = ⟨codeOf literals, codeOf distances⟩ ∧
    (∀ x ∈ literals, x ≤ longestWord) ∧ (∀ x ∈ distances, x ≤ longestWord) ∧
    Complete literals ∧ (Complete distances ∨ FewDistances distances) ∧
    literals.length ≤ 288 ∧ distances.length ≤ 32 ∧
    Built work 0 2048 11 literals ∧ Built work 2384 2640 8 distances

/-- They do not use the words where a slow lookup leaves its answer. -/
theorem HasTables.congr {work work' : Nat → UInt64} {codes : LeanGz.Codes} (h : HasTables work codes)
    (same : ∀ j, j < 2720 → j ≠ 2048 → j ≠ 2640 → work' j = work j) : HasTables work' codes := by
  obtain ⟨l, d, e, h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  exact ⟨l, d, e, h1, h2, h3, h4, h5, h6,
    h7.congr h5 (fun j _ _ => same j (by omega) (by omega) (by omega))
      (fun j _ _ => same j (by omega) (by omega) (by omega)),
    h8.congr h6 (fun j _ _ => same j (by omega) (by omega) (by omega))
      (fun j _ _ => same j (by omega) (by omega) (by omega))⟩

theorem and_15 (x : UInt64) : (x &&& 15).toNat = x.toNat % 16 := by
  rw [UInt64.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod _ 4

theorem shift_4 (x : UInt64) : (x >>> 4).toNat = x.toNat / 16 := by
  rw [UInt64.toNat_shiftRight]; exact Nat.shiftRight_eq_div_pow _ 4

variable {input : List UInt8} {ready : Nat} {i buf count : UInt64} {rest : Bits}

theorem lacks_eq {enough : Bool} {need : UInt64} (he : enough = true → ready ≤ count.toNat)
    (hn : need.toNat ≤ ready) : lacks enough count need = decide (count.toNat < need.toNat) := by
  cases enough with
  | false => rfl
  | true => have := he rfl; exact (decide_eq_false (by omega)).symm

/-- The number that an entry of one of the two tables stands for. -/
theorem entry_ends (h : Window input ready i buf count rest) {table : List (Nat × Nat)} {k : Nat}
    {e : Nat × Nat} {base : UInt64} (ht : table[k]? = some e) (hb : base.toNat = 16 * e.1 + e.2)
    (h1 : e.1 < 2 ^ 15) (h2 : e.2 ≤ 13) (hr : e.2 ≤ ready) :
    (base &&& 15).toNat = e.2 ∧
    ((base >>> 4) + lowest buf (base &&& 15)).toNat = e.1 + buf.toNat % 2 ^ e.2 ∧
    readEntry table k rest = if count.toNat < e.2 then .error .truncated
      else .ok (((base >>> 4) + lowest buf (base &&& 15)).toNat, rest.drop e.2) := by
  have e1 : (base &&& 15).toNat = e.2 := by rw [and_15, hb]; omega
  have e2 : (base >>> 4).toNat = e.1 := by rw [shift_4, hb]; omega
  have small : buf.toNat % 2 ^ e.2 < 2 ^ 13 :=
    Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos _)) (Nat.pow_le_pow_right (by decide) h2)
  have e3 : ((base >>> 4) + lowest buf (base &&& 15)).toNat = e.1 + buf.toNat % 2 ^ e.2 := by
    have hl := Window.lowest_toNat buf (k := base &&& 15) (by omega)
    rw [e1] at hl
    rw [toNat_add_of_le (z := 65536) (by rw [hl, e2]; simp only [UInt64.reduceToNat]; omega), hl, e2]
  refine ⟨e1, e3, ?_⟩
  rw [e3, readEntry, ht]
  simp only [h.number hr]
  by_cases hc : count.toNat < e.2 <;> simp only [hc, ite_true, ite_false] <;> rfl

theorem lengthTable_bounds : ∀ e ∈ lengthTable, 3 ≤ e.1 ∧ e.1 < 2 ^ 15 ∧ e.2 ≤ 5 := by decide

theorem distanceTable_bounds : ∀ e ∈ distanceTable, 1 ≤ e.1 ∧ e.1 < 2 ^ 15 ∧ e.2 ≤ 13 := by decide

/-- **The rest of a match**, whose length has symbol `s`. -/
theorem readMatch_ends (enough : Bool) (symbol : UInt64) (m : Mem n c size)
    (fail : UInt64 → Mem n c size → α)
    (next : (length distance buf count : UInt64) → Mem n c size → α) {s : Nat}
    {distances : List Nat} (hsymbol : symbol.toNat = s - 257)
    (h : Window input 33 i buf count rest) (he : enough = true → 33 ≤ count.toNat)
    (hbase : Bases m.now.work) (hl : ∀ x ∈ distances, x ≤ longestWord)
    (ok : Complete distances ∨ FewDistances distances) (hlen : distances.length ≤ 32)
    (hb : Built m.now.work 2384 2640 8 distances) :
    ∃ m' k, k ≤ 7 ∧ Step m m' k (· = 2640) ∧
      ((∃ why code, readCopy (codeOf distances) s rest = .error why ∧ refusalOf code = some why ∧
          readMatch enough symbol buf count m fail next = fail code m') ∨
        ∃ length distance buf' count' rest',
          readCopy (codeOf distances) s rest = .ok (.copy length.toNat distance.toNat, rest') ∧
          Buffer input i buf' count' rest' ∧ rest'.length ≤ rest.length ∧
          3 ≤ length.toNat ∧ length.toNat < 2 ^ 16 ∧ 1 ≤ distance.toNat ∧
          readMatch enough symbol buf count m fail next = next length distance buf' count' m') := by
  unfold readMatch readCopy readLength
  rw [← hsymbol]
  by_cases hs : symbol < 29
  · have hs' : symbol.toNat < 29 := hs
    have ht : lengthTable[symbol.toNat]? = some lengthTable[symbol.toNat] :=
      List.getElem?_eq_getElem _
    generalize lengthTable[symbol.toNat] = e at ht
    have ⟨b1, b2, b3⟩ := lengthTable_bounds e (List.mem_of_getElem? ht)
    have hw := hbase.lengths _ _ ht
    rw [dite_eq_left hs]
    simp only [Mem.withWork_eq]
    rw [place_toNat (b := 29) hs (by decide), show (lengthsBase : UInt64).toNat = 3040 from rfl]
    generalize m.now.work (3040 + symbol.toNat) = base at hw ⊢
    have s1 := Step.refl (m := m) (s := (· = 2640)) |>.note (lengthsBase + symbol)
      (place_lt (b := 29) hs (by decide))
    generalize m.noteWork (lengthsBase + symbol) _ = m1 at s1 ⊢
    obtain ⟨e1, e2, e3⟩ := entry_ends h ht hw b2 (by omega) (by omega)
    rw [lacks_eq he (by omega), e1]
    simp only [e3, bind, Except.bind]
    by_cases hc : count.toNat < e.2
    · simp only [hc, decide_true, ite_true]
      exact ⟨m1, 0, by omega, s1, .inl ⟨_, 2, rfl, rfl, rfl⟩⟩
    · simp only [hc, decide_false, ite_false, Bool.false_eq_true]
      generalize hlength : (base >>> 4) + lowest buf (base &&& 15) = length at e2 ⊢
      have small : buf.toNat % 2 ^ e.2 < 2 ^ 5 :=
        Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos _)) (Nat.pow_le_pow_right (by decide) b3)
      have w1 := h.drop (k := base &&& 15) (by omega) (ready' := 28) (by omega)
      have ec := sub_toNat (x := count) (y := base &&& 15) (by omega)
      have he1 : enough = true → 28 ≤ (count - (base &&& 15)).toNat := fun h => by
        have := he h; omega
      rw [e1] at w1
      generalize buf >>> (base &&& 15) = buf1 at w1 ⊢
      generalize count - (base &&& 15) = count1 at w1 he1 ⊢
      have hd1 : (rest.drop e.2).length ≤ rest.length := by rw [List.length_drop]; omega
      generalize rest.drop e.2 = rest1 at w1 hd1 ⊢
      obtain ⟨entry, m2, k, er, hr, _, hk, s2⟩ := read_spec 255 buf1 rest1 m1 Codes.distances
        (by decide) hl ok hlen
        (hb.congr hlen (fun j _ _ => s1.same j (by omega))
          (fun j _ _ => s1.same j (by omega)))
        (fun j hj => w1.exact_ j (by omega))
      rw [show (8 : UInt64).toNat = 8 from rfl] at hk
      have s2 := s1.trans s2
      rw [er, hr]
      by_cases h0 : entry = 0
      · rw [ite_eq_left h0, ite_eq_left (by rw [h0]; rfl)]
        exact ⟨m2, _, by omega, s2, .inl ⟨_, 7, rfl, rfl, rfl⟩⟩
      · have h0' : entry.toNat ≠ 0 := fun e => h0 (UInt64.toNat_inj.mp e)
        have eb := and_15 entry
        have es := shift_4 entry
        have hb15 : entry.toNat % 16 < 16 := Nat.mod_lt _ (by decide)
        rw [ite_eq_right h0, ite_eq_right h0', lacks_eq he1 (by omega), eb]
        have ht1 := w1.there (entry.toNat % 16) (by omega)
        by_cases hc1 : count1.toNat < entry.toNat % 16
        · simp only [hc1, ht1.mpr hc1, decide_true, ite_true]
          exact ⟨m2, _, by omega, s2, .inl ⟨_, 2, rfl, rfl, rfl⟩⟩
        · have hc1' : ¬ rest1.length < entry.toNat % 16 := fun h => hc1 (ht1.mp h)
          simp only [hc1, hc1', decide_false, ite_false, Bool.false_eq_true]
          have w2 := w1.drop (k := entry &&& 15) (by omega) (ready' := 13) (by omega)
          have ec1 := sub_toNat (x := count1) (y := entry &&& 15) (by omega)
          have he2 : enough = true → 13 ≤ (count1 - (entry &&& 15)).toNat := fun h => by
            have := he1 h; omega
          rw [eb] at w2
          generalize buf1 >>> (entry &&& 15) = buf2 at w2 ⊢
          generalize count1 - (entry &&& 15) = count2 at w2 he2 ⊢
          have hd2 : (rest1.drop (entry.toNat % 16)).length ≤ rest1.length := by
            rw [List.length_drop]; omega
          generalize rest1.drop (entry.toNat % 16) = rest2 at w2 hd2 ⊢
          rw [← es]
          by_cases hs2 : entry >>> 4 < 30
          · have hs2' : (entry >>> 4).toNat < 30 := hs2
            have ht2 : distanceTable[(entry >>> 4).toNat]? = some distanceTable[(entry >>> 4).toNat] :=
              List.getElem?_eq_getElem _
            generalize distanceTable[(entry >>> 4).toNat] = e' at ht2
            have ⟨c1, c2, c3⟩ := distanceTable_bounds e' (List.mem_of_getElem? ht2)
            have hw2 := hbase.distances _ _ ht2
            rw [← s2.same _ (by omega)] at hw2
            rw [dite_eq_left hs2]
            rw [place_toNat (b := 30) hs2 (by decide), show (distancesBase : UInt64).toNat = 3072 from rfl]
            generalize m2.now.work (3072 + (entry >>> 4).toNat) = base2 at hw2 ⊢
            have s3 := s2.note (distancesBase + (entry >>> 4)) (place_lt (b := 30) hs2 (by decide))
            generalize m2.noteWork (distancesBase + (entry >>> 4)) _ = m3 at s3 ⊢
            obtain ⟨f1, f2, f3⟩ := entry_ends w2 ht2 hw2 c2 c3 (by omega)
            rw [lacks_eq he2 (by omega), f1, f3]
            by_cases hc2 : count2.toNat < e'.2
            · simp only [hc2, decide_true, ite_true]
              exact ⟨m3, _, by omega, s3, .inl ⟨_, 2, rfl, rfl, rfl⟩⟩
            · simp only [hc2, decide_false, ite_false, Bool.false_eq_true]
              have w3 := w2.drop (k := base2 &&& 15) (by omega) (ready' := 0) (by omega)
              rw [f1] at w3
              exact ⟨m3, _, by omega, s3, .inr ⟨length, _, _, _, _, rfl, w3.toBuffer, by
                rw [List.length_drop]; omega, by omega, by omega, by omega, rfl⟩⟩
          · have hs2' : ¬ (entry >>> 4).toNat < 30 := hs2
            rw [dite_eq_right hs2, readEntry, List.getElem?_eq_none (by
              show 30 ≤ _; omega)]
            exact ⟨m2, _, by omega, s2, .inl ⟨_, 7, rfl, rfl, rfl⟩⟩
  · have hs' : ¬ symbol.toNat < 29 := hs
    rw [dite_eq_right hs, readEntry, List.getElem?_eq_none (by show 29 ≤ _; omega)]
    exact ⟨m, 0, by omega, .refl, .inl ⟨_, 7, rfl, rfl, rfl⟩⟩

end LeanGz.Core.Inflate
