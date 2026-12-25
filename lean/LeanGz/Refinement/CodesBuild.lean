-- SPDX-License-Identifier: MIT
import LeanGz.Core.Codes
import LeanGz.Refinement.Memory
import LeanGz.Theorems.Codes

/-!
# Building the code tables

`build_ends`: `build` refuses exactly the lengths that make no acceptable code, and if it accepts
them the tables are `Built`. Each part has a theorem `…_ends` that says what memory then holds, how
many rounds were made and which words may have changed.
-/

namespace LeanGz.Core.Codes

variable {n c w : UInt64}

/-! ## What a part of the core leaves -/

/-- From `m` to `m'` there were `k` rounds, and only words of the work area in `changed` are not
what they were. -/
structure Step (m m' : Mem n c w) (k : Nat) (changed : Nat → Prop) : Prop where
  /-- The rounds. -/
  rounds : m'.rounds = m.rounds + k
  /-- It is the same call. -/
  before : m'.before = m.before
  /-- The output region is as it was. -/
  output : m'.now.output = m.now.output
  /-- So are the other words. -/
  same : ∀ j, ¬ changed j → m'.now.work j = m.now.work j
  /-- Nothing was read back from the output that was not there. -/
  backed : ∀ first o, Backed first o m.log → Backed first o m'.log

namespace Step

variable {m m' m'' : Mem n c w} {k k' : Nat} {s s' : Nat → Prop}

theorem refl : Step m m 0 s := ⟨rfl, rfl, rfl, fun _ _ => rfl, fun _ _ h => h⟩

theorem mono (h : Step m m' k s) (hs : ∀ j, s j → s' j) : Step m m' k s' :=
  ⟨h.rounds, h.before, h.output, fun j hj => h.same j fun hs' => hj (hs j hs'),
    h.backed⟩

theorem trans (h : Step m m' k s) (h' : Step m' m'' k' s) : Step m m'' (k + k') s :=
  ⟨by rw [h'.rounds, h.rounds, Nat.add_assoc], h'.before.trans h.before, h'.output.trans h.output,
    fun j hj => (h'.same j hj).trans (h.same j hj),
    fun _ _ hb => h'.backed _ _ (h.backed _ _ hb)⟩

theorem tick (h : Step m m' k s) : Step m m'.tick (k + 1) s :=
  ⟨by rw [Mem.rounds_tick, h.rounds, Nat.add_assoc], h.before, h.output, h.same, h.backed⟩

theorem note (h : Step m m' k s) (i : UInt64) (hi) : Step m (m'.noteWork i hi) k s :=
  ⟨h.rounds, h.before, h.output, h.same, fun _ _ hb => (h.backed _ _ hb).other _ (by simp)⟩

theorem input (h : Step m m' k s) (i length : UInt64) (hi) :
    Step m (m'.noteInput i length hi) k s :=
  ⟨h.rounds, h.before, h.output, h.same, fun _ _ hb => (h.backed _ _ hb).other _ (by simp)⟩

theorem set (h : Step m m' k s) (i v : UInt64) (hi) (hs : s i.toNat) :
    Step m (m'.setWork i v hi) k s :=
  ⟨h.rounds, h.before, h.output, fun j hj => by
    rw [Mem.work_setWork, ite_eq_right fun e => hj (by rw [e]; exact hs)]; exact h.same j hj,
    fun _ _ hb => (h.backed _ _ hb).other _ (by simp)⟩

theorem cast (h : Step m m' k s) (e : k = k') : Step m m' k' s := e ▸ h

end Step

variable {main aux p slots : UInt64}

theorem Room.address (h : Room w main aux p slots) (k x : UInt64)
    (hk : k.toNat + x.toNat < 48 + slots.toNat) :
    (aux + (k + x)).toNat = aux.toNat + k.toNat + x.toNat := by
  have e : (k + x).toNat = k.toNat + x.toNat :=
    toNat_add_of_le (z := w) (by have := h.inside; omega)
  rw [h.at_ (by omega), e, Nat.add_assoc]

/-! ## The code lengths -/

/-- The code lengths that `count` words from `first` hold. -/
def lengthsIn (work : Nat → UInt64) (first count : Nat) : List Nat :=
  (List.range count).map fun i => (work (first + i)).toNat % 16

theorem lengthsIn_length (work : Nat → UInt64) (first count : Nat) :
    (lengthsIn work first count).length = count := by simp [lengthsIn]

theorem lengthsIn_le (work : Nat → UInt64) (first count : Nat) :
    ∀ x ∈ lengthsIn work first count, x ≤ longestWord := by
  intro x hx
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
  exact Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))

theorem lengthsIn_getD (work : Nat → UInt64) (first : Nat) {count i : Nat} (h : i < count) :
    (lengthsIn work first count).getD i 0 = (work (first + i)).toNat % 16 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [lengthsIn_length]; exact h),
    Option.getD_some]
  simp [lengthsIn]

theorem lengthsIn_congr {work work' : Nat → UInt64} {first count : Nat}
    (h : ∀ i, i < count → work' (first + i) = work (first + i)) :
    lengthsIn work' first count = lengthsIn work first count := by
  apply List.map_congr_left
  intro i hi
  rw [h i (List.mem_range.mp hi)]

/-! ## Counting -/

theorem clear_ends (m : Mem n c w) (h : Room w main aux p slots) :
    Step m (clear m h) 16 (fun j => aux.toNat + 32 ≤ j ∧ j < aux.toNat + 48) ∧
      ∀ j, j < 16 → (clear m h).now.work (aux.toNat + 32 + j) = 0 := by
  unfold clear
  refine loop_rule (fun left i _ _ _ m' => i.toNat + left.toNat = 16 ∧
      Step m m' i.toNat (fun j => aux.toNat + 32 ≤ j ∧ j < aux.toNat + 48) ∧
      ∀ j, j < i.toNat → m'.now.work (aux.toNat + 32 + j) = 0)
    (fun m' => Step m m' 16 (fun j => aux.toNat + 32 ≤ j ∧ j < aux.toNat + 48) ∧
      ∀ j, j < 16 → m'.now.work (aux.toNat + 32 + j) = 0) ?_ ?_ _
    ⟨rfl, .refl, fun _ hj => absurd hj (Nat.not_lt_zero _)⟩
  · rintro left i _ _ _ m' h0 _ ⟨hi, hs, hz⟩
    have e := toNat_pred h0
    have hn : (i + 1).toNat = i.toNat + 1 := toNat_add_of_le (z := 16) (by
      simp only [UInt64.reduceToNat]; omega)
    have ha := h.address 32 i (by simp only [UInt64.reduceToNat]; omega)
    simp only [UInt64.reduceToNat] at ha
    refine ⟨by omega, ?_, fun j hj => ?_⟩
    · rw [hn]; exact hs.tick.set _ _ _ (by rw [ha]; omega)
    · rw [Mem.work_setWork, ha]
      split
      · rfl
      · exact hz j (by omega)
  · rintro i _ _ _ m' _ ⟨hi, hs, hz⟩
    have : i.toNat = 16 := by simpa using hi
    rw [this] at hs hz
    exact ⟨hs, hz⟩

theorem tally_ends (first count : UInt64) (m : Mem n c w) (h : Room w main aux p slots) (hf)
    (apart : first.toNat + count.toNat ≤ aux.toNat + 32 ∨ aux.toNat + 48 ≤ first.toNat)
    (hz : ∀ j, j < 16 → m.now.work (aux.toNat + 32 + j) = 0) :
    Step m (tally first count m h hf) count.toNat
        (fun j => aux.toNat + 32 ≤ j ∧ j < aux.toNat + 48) ∧
      ∀ j, j < 16 → ((tally first count m h hf).now.work (aux.toNat + 32 + j)).toNat =
        (lengthsIn m.now.work first.toNat count.toNat).count j := by
  have hw := w.toNat_lt
  have hin := h.inside
  generalize hL : lengthsIn m.now.work first.toNat count.toNat = lengths
  have hlen : lengths.length = count.toNat := hL ▸ lengthsIn_length _ _ _
  unfold tally
  refine loop_rule (fun left i _ _ _ m' => i.toNat + left.toNat = count.toNat ∧
      Step m m' i.toNat (fun j => aux.toNat + 32 ≤ j ∧ j < aux.toNat + 48) ∧
      ∀ j, j < 16 → (m'.now.work (aux.toNat + 32 + j)).toNat = (lengths.take i.toNat).count j)
    (fun m' => Step m m' count.toNat (fun j => aux.toNat + 32 ≤ j ∧ j < aux.toNat + 48) ∧
      ∀ j, j < 16 → (m'.now.work (aux.toNat + 32 + j)).toNat = lengths.count j) ?_ ?_ _
    ⟨by simp, .refl, fun j hj => by rw [hz j hj]; simp⟩
  · rintro left i _ _ _ m' h0 _ ⟨hi, hs, hc⟩
    have e := toNat_pred h0
    have hn : (i + 1).toNat = i.toNat + 1 := toNat_add_of_le (z := count) (by
      simp only [UInt64.reduceToNat]; omega)
    have hfi : (first + i).toNat = first.toNat + i.toNat := toNat_add_of_le (z := w) (by omega)
    have hx : (lengthOf (m'.now.work (first + i).toNat)).toNat = lengths.getD i.toNat 0 := by
      rw [lengthOf_toNat, hfi, hs.same _ (by omega), ← hL, lengthsIn_getD _ _ (by omega)]
    have h16 : (lengthOf (m'.now.work (first + i).toNat)).toNat < 16 := by
      rw [lengthOf_toNat]; exact Nat.mod_lt _ (by decide)
    have ha := h.address 32 (lengthOf (m'.now.work (first + i).toNat)) (by
      simp only [UInt64.reduceToNat]; omega)
    simp only [UInt64.reduceToNat] at ha
    refine ⟨by omega, ?_, fun j hj => ?_⟩
    · rw [hn]
      have here : aux.toNat + 32 ≤ (aux + (32 + lengthOf (m'.now.work (first + i).toNat))).toNat ∧
          (aux + (32 + lengthOf (m'.now.work (first + i).toNat))).toNat < aux.toNat + 48 := by
        rw [ha]; omega
      exact ((hs.tick.note _ _).note _ _).set _ _ _ here
    · rw [hn, take_succ_count j (by omega), ← hc j hj]
      show (if aux.toNat + 32 + j = (aux + (32 + lengthOf (m'.now.work (first + i).toNat))).toNat
        then m'.now.work (aux + (32 + lengthOf (m'.now.work (first + i).toNat))).toNat + 1
        else m'.now.work (aux.toNat + 32 + j)).toNat = _
      rw [ha, hx]
      by_cases hj' : lengths.getD i.toNat 0 = j
      · subst hj'
        rw [ite_eq_left rfl, ite_eq_left rfl]
        have h1 := hc _ hj
        have h2 : (lengths.take i.toNat).count (lengths.getD i.toNat 0) ≤ i.toNat :=
          Nat.le_trans (List.count_le_length) (by rw [List.length_take]; omega)
        rw [UInt64.toNat_add, UInt64.toNat_one, Nat.mod_eq_of_lt (by omega)]
      · rw [ite_eq_right (by omega), ite_eq_right hj']; rfl
  · rintro i _ _ _ m' _ ⟨hi, hs, hc⟩
    have : i.toNat = count.toNat := by simpa using hi
    rw [this] at hs hc
    refine ⟨hs, fun j hj => ?_⟩
    rw [hc j hj, List.take_of_length_le (by omega)]

/-! ## Limits and places -/

theorem placeOf_le (lengths : List Nat) (k : Nat) : placeOf lengths k ≤ lengths.length := by
  have : ∀ k, placeOf lengths k ≤ lengths.countP (· < k) := by
    intro k
    induction k with
    | zero => exact Nat.zero_le _
    | succ k ih =>
      have : lengths.countP (· < k + 1) = lengths.countP (· < k) + lengths.count k := by
        clear ih
        induction lengths with
        | nil => rfl
        | cons x l ih =>
          simp only [List.countP_cons, List.count_cons, decide_eq_true_eq, beq_iff_eq, ih]
          split <;> split <;> split <;> omega
      have h1 : countOf lengths k ≤ lengths.count k := by rw [countOf]; split <;> omega
      rw [placeOf]; omega
  exact Nat.le_trans (this k) List.countP_le_length

theorem firstWord_le (lengths : List Nat) (k : Nat) :
    firstWord lengths k + countOf lengths k ≤ 2 ^ k * placeOf lengths (k + 1) := by
  induction k with
  | zero => simp [firstWord, countOf]
  | succ k ih =>
    rw [firstWord, placeOf, Nat.mul_add, Nat.pow_succ, Nat.mul_comm _ 2, Nat.mul_assoc]
    have : countOf lengths (k + 1) ≤ 2 * (2 ^ k * countOf lengths (k + 1)) := by
      rw [← Nat.mul_assoc]
      exact Nat.le_mul_of_pos_left _ (Nat.mul_pos (by decide) (Nat.two_pow_pos _))
    rw [Nat.mul_add (2 ^ k)]
    omega

/-- The limits, and what turns a word's value into its place. -/
structure Measured (work : Nat → UInt64) (aux : Nat) (lengths : List Nat) : Prop where
  /-- The words of 16 bits below this start with a word of at most `k` bits. -/
  limit : ∀ k, 1 ≤ k → k < 16 →
    (work (aux + k)).toNat = (firstWord lengths k + countOf lengths k) * 2 ^ (16 - k)
  /-- The place of the first word of `k` bits, less its value. -/
  shift : ∀ k, 1 ≤ k → k < 16 →
    work (aux + 16 + k) = .ofNat (placeOf lengths k) - .ofNat (firstWord lengths k)

theorem measure_ends {α : Type} (lengths : List Nat) (hs : lengths.length < 2 ^ 40)
    (m : Mem n c w) (h : Room w main aux p slots) (next : UInt64 → UInt64 → Mem n c w → α)
    (hc : ∀ j, j < 16 → (m.now.work (aux.toNat + 32 + j)).toNat = lengths.count j) (Q : α → Prop)
    (hq : ∀ value total m', value.toNat = 2 * used lengths → total.toNat = placeOf lengths 16 →
      Measured m'.now.work aux.toNat lengths →
      (∀ k, 1 ≤ k → k < 16 → (m'.now.work (aux.toNat + 32 + k)).toNat = placeOf lengths k) →
      Step m m' 15 (fun j => aux.toNat ≤ j ∧ j < aux.toNat + 48) → Q (next value total m')) :
    Q (measure m h next) := by
  have hw := w.toNat_lt
  have hin := h.inside
  unfold measure
  refine loop_rule (fun left i value place _ m' => i.toNat + left.toNat = 16 ∧ 1 ≤ i.toNat ∧
      value.toNat = firstWord lengths i.toNat ∧ place.toNat = placeOf lengths i.toNat ∧
      (∀ k, 1 ≤ k → k < i.toNat →
        (m'.now.work (aux.toNat + k)).toNat =
          (firstWord lengths k + countOf lengths k) * 2 ^ (16 - k) ∧
        m'.now.work (aux.toNat + 16 + k) =
          .ofNat (placeOf lengths k) - .ofNat (firstWord lengths k) ∧
        (m'.now.work (aux.toNat + 32 + k)).toNat = placeOf lengths k) ∧
      (∀ j, i.toNat ≤ j → j < 16 →
        m'.now.work (aux.toNat + 32 + j) = m.now.work (aux.toNat + 32 + j)) ∧
      Step m m' (i.toNat - 1) (fun j => aux.toNat ≤ j ∧ j < aux.toNat + 48)) Q ?_ ?_ _
    ⟨rfl, Nat.le_refl _, rfl, rfl, fun k h1 h2 => by
      simp only [UInt64.reduceToNat] at h2; omega, fun _ _ _ => rfl, .refl⟩
  · rintro left i value place _ m' h0 _ ⟨hi, h1, hv, hp, hd, hr, hst⟩
    have e := toNat_pred h0
    have hn : (i + 1).toNat = i.toNat + 1 := toNat_add_of_le (z := 16) (by
      simp only [UInt64.reduceToNat]; omega)
    have a32 := h.address 32 i (by simp only [UInt64.reduceToNat]; omega)
    have a16 := h.address 16 i (by simp only [UInt64.reduceToNat]; omega)
    have a0 := h.at_ (i := i) (by omega)
    simp only [UInt64.reduceToNat] at a32 a16
    have hk : (m'.now.work (aux + (32 + i)).toNat).toNat = countOf lengths i.toNat := by
      rw [a32, hr _ (Nat.le_refl _) (by omega), hc _ (by omega), countOf, ite_eq_right (by omega)]
    have big := firstWord_le lengths i.toNat
    have small := placeOf_le lengths (i.toNat + 1)
    have whole : (firstWord lengths i.toNat + countOf lengths i.toNat) * 2 ^ (16 - i.toNat) ≤
        2 ^ 16 * 2 ^ 40 := by
      refine Nat.le_trans (Nat.mul_le_mul_right _ big) ?_
      rw [Nat.mul_right_comm, ← Nat.pow_add, show i.toNat + (16 - i.toNat) = 16 by omega]
      exact Nat.mul_le_mul_left _ (by omega)
    have part : firstWord lengths i.toNat + countOf lengths i.toNat ≤ 2 ^ 16 * 2 ^ 40 :=
      Nat.le_trans (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)) whole
    have sum : (value + m'.now.work (aux + (32 + i)).toNat).toNat =
        firstWord lengths i.toNat + countOf lengths i.toNat := by
      rw [UInt64.toNat_add, hv, hk, Nat.mod_eq_of_lt (by omega)]
    have s16 : (16 - i).toNat = 16 - i.toNat :=
      UInt64.toNat_sub_of_le 16 i (by simp only [UInt64.le_iff_toNat_le, UInt64.reduceToNat]; omega)
    refine ⟨by omega, by omega, ?_, ?_, fun k k1 k2 => ?_, fun j j1 j2 => ?_, ?_⟩
    · show (2 * (value + m'.now.work (aux + (32 + i)).toNat)).toNat = _
      rw [UInt64.toNat_mul, sum, hn, firstWord]
      exact Nat.mod_eq_of_lt (by simp only [UInt64.reduceToNat]; omega)
    · show (place + m'.now.work (aux + (32 + i)).toNat).toNat = _
      rw [UInt64.toNat_add, hp, hk, hn, placeOf, Nat.mod_eq_of_lt]
      rw [placeOf] at small; omega
    · simp only [Mem.work_setWork, a32, a16, a0]
      by_cases hki : k = i.toNat
      · subst hki
        refine ⟨?_, ?_, ?_⟩
        · rw [ite_eq_left rfl]
          show ((value + m'.now.work (aux + (32 + i)).toNat) <<< (16 - i)).toNat = _
          rw [UInt64.toNat_shiftLeft, s16, sum, Nat.mod_eq_of_lt (show 16 - i.toNat < 64 by omega),
            Nat.shiftLeft_eq]
          exact Nat.mod_eq_of_lt (by omega)
        · rw [ite_eq_right (by omega), ite_eq_left rfl, ← hp, ← hv, UInt64.ofNat_toNat, UInt64.ofNat_toNat]
        · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl, hp]
      · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
          ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
          ite_eq_right (by omega)]
        exact hd k k1 (by omega)
    · simp only [Mem.work_setWork, a32, a16, a0]
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
      exact hr j (by omega) j2
    · refine Step.cast ((((hst.tick.note _ _).set _ _ _ ?_).set _ _ _ ?_).set _ _ _ ?_) (by omega)
      · rw [a32]; omega
      · rw [a16]; omega
      · rw [a0]; omega
  · rintro i value place _ m' _ ⟨hi, h1, hv, hp, hd, hr, hst⟩
    have h16 : i.toNat = 16 := by simpa using hi
    rw [h16] at hv hp hd hst
    refine hq _ _ _ ?_ hp ⟨fun k k1 k2 => (hd k k1 k2).1, fun k k1 k2 => (hd k k1 k2).2.1⟩
      (fun k k1 k2 => (hd k k1 k2).2.2) hst
    rw [hv, used_eq]; rfl

/-! ## The order of the words -/

/-- Where a symbol's word is in the order of all words. -/
def placeIn (lengths : List Nat) (s : Nat) : Nat :=
  placeOf lengths (lengths.getD s 0) + rank lengths s

section
variable {lengths : List Nat} {s t : Nat}

theorem placeIn_lt_iff (h : lengths.getD s 0 ≠ 0) (k : Nat) :
    placeIn lengths s < placeOf lengths k ↔ lengths.getD s 0 < k := by
  have hr := rank_lt h
  constructor
  · intro hp
    refine Nat.lt_of_not_le fun hk => ?_
    have := placeOf_mono lengths hk
    rw [placeIn] at hp; omega
  · intro hk
    have := placeOf_mono lengths (Nat.succ_le_of_lt hk)
    rw [Nat.succ_eq_add_one, placeOf] at this
    rw [placeIn]; omega

theorem placeIn_inj (hs : lengths.getD s 0 ≠ 0) (ht : lengths.getD t 0 ≠ 0)
    (h : placeIn lengths s = placeIn lengths t) : s = t := by
  have e : lengths.getD s 0 = lengths.getD t 0 := by
    have h1 := (placeIn_lt_iff hs (lengths.getD t 0 + 1)).mp
      (h ▸ (placeIn_lt_iff ht _).mpr (Nat.lt_succ_self _))
    have h2 := (placeIn_lt_iff ht (lengths.getD s 0 + 1)).mp
      (h ▸ (placeIn_lt_iff hs _).mpr (Nat.lt_succ_self _))
    omega
  exact rank_inj hs e (by rw [placeIn, placeIn, e] at h; omega)

/-- Each place of the words of `k` bits is some symbol's. -/
theorem exists_place {k j : Nat} (h1 : placeOf lengths k ≤ j) (h2 : j < placeOf lengths (k + 1)) :
    k ≠ 0 ∧ ∃ s, lengths.getD s 0 = k ∧ placeIn lengths s = j := by
  rw [placeOf] at h2
  refine ⟨fun e => by rw [e, countOf, ite_eq_left rfl] at h2; rw [e] at h1; omega, ?_⟩
  obtain ⟨s, e, hr⟩ := exists_rank (lengths := lengths) (n := k) (r := j - placeOf lengths k) (by omega)
  exact ⟨s, e, by rw [placeIn, e, hr]; omega⟩

end

/-- The entries of all words are in order. -/
def Sorted (work : Nat → UInt64) (aux : Nat) (lengths : List Nat) : Prop :=
  ∀ s, lengths.getD s 0 ≠ 0 →
    (work (aux + 48 + placeIn lengths s)).toNat = 16 * s + lengths.getD s 0

theorem entry_toNat {i x : UInt64} (hi : i.toNat < 2 ^ 40) (hx : x.toNat < 16) :
    ((i <<< 4) ||| x).toNat = 16 * i.toNat + x.toNat := by
  have e : (i <<< 4).toNat = 2 ^ 4 * i.toNat := by
    rw [UInt64.toNat_shiftLeft, show (4 : UInt64).toNat % 64 = 4 from rfl, Nat.shiftLeft_eq,
      Nat.mod_eq_of_lt (by omega)]; omega
  rw [UInt64.toNat_or, e, ← Nat.two_pow_add_eq_or_of_lt (i := 4) hx]

theorem sort_ends (first count : UInt64) (m : Mem n c w) (h : Room w main aux p slots) (hf)
    (apart : first.toNat + count.toNat ≤ aux.toNat + 32 ∨ aux.toNat + 48 + slots.toNat ≤ first.toNat)
    (hcs : count.toNat ≤ slots.toNat) (hs : slots.toNat < 2 ^ 40)
    (hp : ∀ k, 1 ≤ k → k < 16 → (m.now.work (aux.toNat + 32 + k)).toNat =
      placeOf (lengthsIn m.now.work first.toNat count.toNat) k) :
    let lengths := lengthsIn m.now.work first.toNat count.toNat
    let m' := sort first count m h hf
    Step m m' count.toNat (fun j => aux.toNat + 32 ≤ j ∧ j < aux.toNat + 48 + slots.toNat) ∧
      (∀ k, 1 ≤ k → k < 16 →
        (m'.now.work (aux.toNat + 32 + k)).toNat = placeOf lengths (k + 1)) ∧
      Sorted m'.now.work aux.toNat lengths := by
  have hw := w.toNat_lt
  have hin := h.inside
  generalize hL : lengthsIn m.now.work first.toNat count.toNat = lengths at hp
  have hlen : lengths.length = count.toNat := hL ▸ lengthsIn_length _ _ _
  have hle : ∀ s, lengths.getD s 0 < 16 := fun s =>
    Nat.lt_succ_of_le (getD_le (hL ▸ lengthsIn_le _ _ _) s)
  intro _
  show Step m (sort first count m h hf) _ _ ∧ _
  unfold sort
  refine loop_rule (fun left i _ _ _ m' => i.toNat + left.toNat = count.toNat ∧
      Step m m' i.toNat (fun j => aux.toNat + 32 ≤ j ∧ j < aux.toNat + 48 + slots.toNat) ∧
      (∀ k, 1 ≤ k → k < 16 → (m'.now.work (aux.toNat + 32 + k)).toNat =
        placeOf lengths k + (lengths.take i.toNat).count k) ∧
      ∀ s, s < i.toNat → lengths.getD s 0 ≠ 0 →
        (m'.now.work (aux.toNat + 48 + placeIn lengths s)).toNat = 16 * s + lengths.getD s 0)
    (fun m' => Step m m' count.toNat
        (fun j => aux.toNat + 32 ≤ j ∧ j < aux.toNat + 48 + slots.toNat) ∧
      (∀ k, 1 ≤ k → k < 16 →
        (m'.now.work (aux.toNat + 32 + k)).toNat = placeOf lengths (k + 1)) ∧
      Sorted m'.now.work aux.toNat lengths) ?_ ?_ _
    ⟨by simp, .refl, fun k h1 h2 => by rw [hp k h1 h2]; simp, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  · rintro left i _ _ _ m' h0 _ ⟨hi, hst, hn, hd⟩
    have e := toNat_pred h0
    have hsucc : (i + 1).toNat = i.toNat + 1 := toNat_add_of_le (z := count) (by
      simp only [UInt64.reduceToNat]; omega)
    have hfi : (first + i).toNat = first.toNat + i.toNat := toNat_add_of_le (z := w) (by omega)
    have hx : (lengthOf (m'.now.work (first + i).toNat)).toNat = lengths.getD i.toNat 0 := by
      rw [lengthOf_toNat, hfi, hst.same _ (by omega), ← hL, lengthsIn_getD _ _ (by omega)]
    have step := fun k => take_succ_count (lengths := lengths) (s := i.toNat) k (by omega)
    simp only [Mem.withWork_eq, Mem.now_noteWork, Mem.now_tick]
    by_cases hz : lengthOf (m'.now.work (first + i).toNat) = 0
    · simp only [hz, ↓reduceIte]
      have hz' : lengths.getD i.toNat 0 = 0 := by rw [← hx, hz]; rfl
      refine ⟨by omega, hsucc ▸ hst.tick.note _ _, fun k k1 k2 => ?_, fun s hs' hs0 => ?_⟩
      · rw [hsucc, step k, ite_eq_right (by omega)]; exact hn k k1 k2
      · refine hd s ?_ hs0
        have : s ≠ i.toNat := fun e => hs0 (e ▸ hz')
        omega
    · simp only [hz, ↓reduceIte]
      have hz' : lengths.getD i.toNat 0 ≠ 0 := fun e => hz (UInt64.toNat_inj.mp (hx.trans e))
      have h16 := hle i.toNat
      have ha := h.address 32 (lengthOf (m'.now.work (first + i).toNat)) (by
        simp only [UInt64.reduceToNat]; omega)
      simp only [UInt64.reduceToNat] at ha
      rw [hx] at ha
      have hk := hn _ (by omega) h16
      have hpl : placeOf lengths (lengths.getD i.toNat 0) +
          (lengths.take i.toNat).count (lengths.getD i.toNat 0) = placeIn lengths i.toNat := rfl
      rw [hpl, ← ha] at hk
      have hroom : placeIn lengths i.toNat < lengths.length :=
        Nat.lt_of_lt_of_le ((placeIn_lt_iff hz' 16).mpr h16) (placeOf_le lengths 16)
      have fits : m'.now.work (aux + (32 + lengthOf (m'.now.work (first + i).toNat))).toNat <
          slots := UInt64.lt_iff_toNat_lt.mpr (by rw [hk]; omega)
      simp only [fits, ↓reduceDIte]
      have hb := h.address 48 (m'.now.work
        (aux + (32 + lengthOf (m'.now.work (first + i).toNat))).toNat) (by
          rw [hk]; simp only [UInt64.reduceToNat]; omega)
      simp only [UInt64.reduceToNat] at hb
      rw [hk] at hb
      have hent := entry_toNat (i := i) (x := lengthOf (m'.now.work (first + i).toNat))
        (by omega) (by omega)
      rw [hx] at hent
      refine ⟨by omega, ?_, fun k k1 k2 => ?_, fun s hs' hs0 => ?_⟩
      · rw [hsucc]
        exact (((hst.tick.note _ _).note _ _).set _ _ _ (by rw [ha]; omega)).set _ _ _
          (by rw [hb]; omega)
      · simp only [Mem.work_setWork, Mem.now_noteWork, Mem.now_tick]
        rw [hsucc, step k, hb, ite_eq_right (by omega), ha]
        by_cases hki : lengths.getD i.toNat 0 = k
        · subst hki
          rw [ite_eq_left rfl, ite_eq_left rfl, ← ha, UInt64.toNat_add, hk, UInt64.toNat_one,
            Nat.mod_eq_of_lt (by omega), ← hpl, Nat.add_assoc]
        · rw [ite_eq_right (by omega), ite_eq_right hki]; exact hn k k1 k2
      · simp only [Mem.work_setWork, Mem.now_noteWork, Mem.now_tick]
        rw [hb]
        by_cases hsi : s = i.toNat
        · subst hsi; rw [ite_eq_left rfl, hent]
        · rw [ite_eq_right (fun e => hsi (placeIn_inj hs0 hz' (by omega))), ha, ite_eq_right (by omega)]
          exact hd s (by omega) hs0
  · rintro i _ _ _ m' _ ⟨hi, hst, hn, hd⟩
    have : i.toNat = count.toNat := by simpa using hi
    rw [this] at hst hn hd
    refine ⟨hst, fun k k1 k2 => ?_, fun s hs => hd s (hlen ▸ lt_of_getD hs) hs⟩
    rw [hn k k1 k2, List.take_of_length_le (by omega), placeOf, countOf, ite_eq_right (by omega)]

/-! ## The main table -/

/-- The first `k` bits of a word, first one highest, are the top of the reversed word. -/
theorem reversed_div (x : UInt64) {k : Nat} (hk : k ≤ 16) :
    (reversed x).toNat / 2 ^ (16 - k) = high x.toNat.testBit k := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_div_two_pow, testBit_reversed, testBit_high]
  by_cases hi : i < k
  · rw [decide_eq_true hi, decide_eq_true (by omega), show 15 - (i + (16 - k)) = k - 1 - i by omega]
  · rw [decide_eq_false hi, decide_eq_false (by omega)]; rfl

/-- Of the indexes of `k` bits, one starts with a word of `k` bits. -/
theorem index_iff {v s : UInt64} {k i : Nat} (hk : k ≤ 15) (hs : s.toNat = 16 - k)
    (hv : v.toNat < 2 ^ k) (hi : i < 2 ^ k) :
    i = (reversed (v <<< s)).toNat ↔ high i.testBit k = v.toNat := by
  have bit : ∀ j, (reversed (v <<< s)).toNat.testBit j =
      (decide (j < k) && v.toNat.testBit (k - 1 - j)) := fun j => by
    rw [testBit_reversed, UInt64.toNat_shiftLeft, hs, Nat.mod_eq_of_lt (show 16 - k < 64 by omega),
      Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft]
    by_cases hj : j < k
    · rw [decide_eq_true hj, decide_eq_true (show j < 16 by omega),
        decide_eq_true (show 15 - j < 64 by omega), decide_eq_true (show 15 - j ≥ 16 - k by omega),
        show 15 - j - (16 - k) = k - 1 - j by omega]; rfl
    · by_cases hj' : j < 16
      · rw [decide_eq_false hj, decide_eq_false (show ¬ 15 - j ≥ 16 - k by omega)]; simp
      · rw [decide_eq_false hj, decide_eq_false hj']; rfl
  constructor
  · rintro e
    apply Nat.eq_of_testBit_eq
    intro j
    rw [testBit_high, e, bit]
    by_cases hj : j < k
    · rw [decide_eq_true hj, decide_eq_true (show k - 1 - j < k by omega),
        show k - 1 - (k - 1 - j) = j by omega]; rfl
    · rw [decide_eq_false hj, Bool.false_and]
      exact (Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hv
        (Nat.pow_le_pow_right (by decide) (by omega)))).symm
  · intro e
    apply Nat.eq_of_testBit_eq
    intro j
    rw [bit, ← e, testBit_high]
    by_cases hj : j < k
    · rw [decide_eq_true hj, decide_eq_true (show k - 1 - j < k by omega),
        show k - 1 - (k - 1 - j) = j by omega]; rfl
    · rw [decide_eq_false hj, Bool.false_and]
      exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hi
        (Nat.pow_le_pow_right (by decide) (by omega)))

/-- The main table has the right entry for each value of `k` bits, where only the words in the first
`j` places count. -/
def Table (work : Nat → UInt64) (main : Nat) (lengths : List Nat) (k j : Nat) : Prop :=
  ∀ i, i < 2 ^ k →
    Right lengths (fun s => placeIn lengths s < j) i.testBit (work (main + i)).toNat

theorem place_ends {lengths : List Nat} (n' k stop : UInt64) (m : Mem n c w)
    (h : Room w main aux p slots) (hn) (hl : ∀ x ∈ lengths, x ≤ longestWord)
    (hu : used lengths ≤ 2 ^ longestWord) (hlen : lengths.length ≤ slots.toNat) (h1 : 1 ≤ n'.toNat)
    (hk : k.toNat = placeOf lengths n'.toNat) (hstop : stop.toNat = placeOf lengths (n'.toNat + 1))
    (hm : Measured m.now.work aux.toNat lengths) (hs : Sorted m.now.work aux.toNat lengths)
    (ht : Table m.now.work main.toNat lengths n'.toNat k.toNat) :
    let m' := place n' k stop m h hn
    Step m m' (countOf lengths n'.toNat)
        (fun j => main.toNat ≤ j ∧ j < main.toNat + 2 ^ n'.toNat) ∧
      Table m'.now.work main.toNat lengths n'.toNat stop.toNat := by
  have hw := w.toNat_lt
  have hin := h.inside
  have hap := h.apart
  have hp := h.most
  have hpow := Nat.pow_le_pow_right (n := 2) (by decide) hn
  have hmono : placeOf lengths (n'.toNat + 1) = placeOf lengths n'.toNat + countOf lengths n'.toNat := rfl
  have htop := placeOf_le lengths (n'.toNat + 1)
  have fits := firstWord_fits hu (n := n'.toNat) (Nat.le_trans hn hp)
  have p15 : 2 ^ n'.toNat ≤ 2 ^ 15 := Nat.pow_le_pow_right (by decide) (by omega)
  have ha := h.address 16 n' (by simp only [UInt64.reduceToNat]; omega)
  simp only [UInt64.reduceToNat] at ha
  have hsub : (stop - k).toNat = countOf lengths n'.toNat := by
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega))]; omega
  intro m'
  show Step m (place n' k stop m h hn) _ _ ∧ Table (place n' k stop m h hn).now.work _ _ _ _
  unfold place
  simp only [Mem.withWork_eq]
  refine loop_rule (fun left i value _ _ m' => i.toNat + left.toNat = stop.toNat ∧
      k.toNat ≤ i.toNat ∧ value.toNat + k.toNat = firstWord lengths n'.toNat + i.toNat ∧
      Step m m' (i.toNat - k.toNat) (fun j => main.toNat ≤ j ∧ j < main.toNat + 2 ^ n'.toNat) ∧
      Table m'.now.work main.toNat lengths n'.toNat i.toNat)
    (fun m' => Step m m' (countOf lengths n'.toNat)
        (fun j => main.toNat ≤ j ∧ j < main.toNat + 2 ^ n'.toNat) ∧
      Table m'.now.work main.toNat lengths n'.toNat stop.toNat) ?_ ?_ _
    ⟨by omega, Nat.le_refl _, ?_, by rw [Nat.sub_self]; exact Step.refl.note _ _, ht⟩
  · rintro left i value _ _ m' h0 _ ⟨hi, hki, hv, hst, htab⟩
    have e := toNat_pred h0
    have hsucc : (i + 1).toNat = i.toNat + 1 := toNat_add_of_le (z := stop) (by
      simp only [UInt64.reduceToNat]; omega)
    have vsucc : (value + 1).toNat = value.toNat + 1 := by
      rw [UInt64.toNat_add, UInt64.toNat_one, Nat.mod_eq_of_lt (by omega)]
    rw [dite_eq_left (UInt64.lt_iff_toNat_lt.mpr (by omega))]
    simp only [Mem.now_tick]
    obtain ⟨hn0, s, hs1, hs2⟩ := exists_place (lengths := lengths) (k := n'.toNat) (j := i.toNat)
      (by omega) (by omega)
    have hs0 : lengths.getD s 0 ≠ 0 := by omega
    have hval : value.toNat = valueOf lengths s := by
      rw [placeIn, hs1] at hs2; rw [valueOf, hs1]; omega
    have hfit := valueOf_fits hl hu hs0
    rw [hs1, ← hval] at hfit
    have he := h.address 48 i (by simp only [UInt64.reduceToNat]; omega)
    simp only [UInt64.reduceToNat] at he
    have hent : (m'.now.work (aux + (48 + i)).toNat).toNat = 16 * s + lengths.getD s 0 := by
      rw [he, hst.same _ (by omega), ← hs2]; exact hs s hs0
    have hsh : (16 - n').toNat = 16 - n'.toNat := UInt64.toNat_sub_of_le 16 n'
      (by simp only [UInt64.le_iff_toNat_le, UInt64.reduceToNat]; omega)
    have hidx := index_lt (p := n') value (by omega)
    have hto : (main + reversed (value <<< (16 - n'))).toNat =
        main.toNat + (reversed (value <<< (16 - n'))).toNat :=
      toNat_add_of_le (z := w) (by omega)
    refine ⟨by omega, by omega, by omega, ?_, fun j hj => ?_⟩
    · exact ((hst.tick.note _ _).set _ _ _ (by rw [hto]; omega)).cast (by omega)
    · simp only [Mem.work_setWork, Mem.now_noteWork, Mem.now_tick]
      rw [hto, hsucc]
      have iff_ := index_iff (i := j) (by omega) hsh hfit hj
      by_cases hji : j = (reversed (value <<< (16 - n'))).toNat
      · rw [ite_eq_left (by omega)]
        exact .inl ⟨s, by omega, ⟨hs0, by rw [hs1, iff_.mp hji, hval]⟩, hent⟩
      · rw [ite_eq_right (by omega)]
        rcases htab j hj with ⟨t, t1, t2, t3⟩ | ⟨z, t1⟩
        · exact .inl ⟨t, by omega, t2, t3⟩
        · refine .inr ⟨z, fun t t2 t3 => ?_⟩
          by_cases ht' : placeIn lengths t < i.toNat
          · exact t1 t ht' t3
          · have : t = s := placeIn_inj t3.1 hs0 (by omega)
            subst this
            have := t3.2
            rw [hs1, ← hval] at this
            exact hji (iff_.mpr this)
  · rintro i value _ _ m' _ ⟨hi, hki, hv, hst, htab⟩
    have : i.toNat = stop.toNat := by simpa using hi
    rw [this] at hst htab
    exact ⟨hst.cast (by omega), htab⟩
  · rw [ha, hm.shift _ h1 (by omega), ← hk]
    have f1 := UInt64.toNat_ofNat_of_lt' (n := firstWord lengths n'.toNat) (by
      show _ < 2 ^ 64; omega)
    have : k - (UInt64.ofNat k.toNat - UInt64.ofNat (firstWord lengths n'.toNat)) =
        UInt64.ofNat (firstWord lengths n'.toNat) := by
      rw [UInt64.ofNat_toNat]
      apply UInt64.toNat_inj.mp
      rw [UInt64.toNat_sub, UInt64.toNat_sub, f1]
      have := k.toNat_lt
      omega
    rw [this, f1]

theorem double_ends (pairs : UInt64) (m : Mem n c w) (h : Room w main aux p slots) (hs) :
    let m' := double pairs m h hs
    Step m m' pairs.toNat (fun j => main.toNat + 2 * pairs.toNat ≤ j ∧
        j < main.toNat + 4 * pairs.toNat) ∧
      ∀ i, i < 2 * pairs.toNat → m'.now.work (main.toNat + 2 * pairs.toNat + i) =
        m.now.work (main.toNat + i) := by
  have hw := w.toNat_lt
  have hin := h.inside
  have hap := h.apart
  intro m'
  show Step m (double pairs m h hs) _ _ ∧ ∀ i, _ → (double pairs m h hs).now.work _ = _
  unfold double
  refine loop_rule (fun left i to _ _ m' => ∃ k, i.toNat = main.toNat + 2 * k ∧
      to.toNat = main.toNat + 2 * pairs.toNat + 2 * k ∧ k + left.toNat = pairs.toNat ∧
      Step m m' k (fun j => main.toNat + 2 * pairs.toNat ≤ j ∧
        j < main.toNat + 4 * pairs.toNat) ∧
      ∀ i, i < 2 * k → m'.now.work (main.toNat + 2 * pairs.toNat + i) =
        m.now.work (main.toNat + i))
    (fun m' => Step m m' pairs.toNat (fun j => main.toNat + 2 * pairs.toNat ≤ j ∧
        j < main.toNat + 4 * pairs.toNat) ∧
      ∀ i, i < 2 * pairs.toNat → m'.now.work (main.toNat + 2 * pairs.toNat + i) =
        m.now.work (main.toNat + i)) ?_ ?_ _
    ⟨0, rfl, ?_, Nat.zero_add _, .refl, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  · rintro left i to _ _ m' h0 _ ⟨k, hi, hto, hk, hst, hd⟩
    have e := toNat_pred h0
    have at_ : ∀ x k : UInt64, x.toNat + k.toNat ≤ main.toNat + 2 ^ p.toNat →
        (x + k).toNat = x.toNat + k.toNat := fun x k hx => toNat_add_of_le (z := w) (by omega)
    have i1 := at_ i 1 (by simp only [UInt64.reduceToNat]; omega)
    have i2 := at_ i 2 (by simp only [UInt64.reduceToNat]; omega)
    have t1 := at_ to 1 (by simp only [UInt64.reduceToNat]; omega)
    have t2 := at_ to 2 (by simp only [UInt64.reduceToNat]; omega)
    simp only [UInt64.reduceToNat] at i1 i2 t1 t2
    simp only [Mem.withWork_eq, Mem.now_noteWork, Mem.now_tick]
    refine ⟨k + 1, by omega, by omega, by omega, ?_, fun j hj => ?_⟩
    · exact (((hst.tick.note _ _).note _ _).set _ _ _ (by omega)).set _ _ _ (by rw [t1]; omega)
    · simp only [Mem.work_setWork, Mem.now_noteWork, Mem.now_tick]
      rw [t1, i1, hto, hi]
      by_cases j1 : j = 2 * k + 1
      · rw [ite_eq_left (by omega), hst.same _ (by omega)]; congr 1; omega
      · rw [ite_eq_right (by omega)]
        by_cases j0 : j = 2 * k
        · rw [ite_eq_left (by omega), hst.same _ (by omega)]; congr 1; omega
        · rw [ite_eq_right (by omega)]; exact hd j (by omega)
  · rintro i to _ _ m' _ ⟨k, hi, hto, hk, hst, hd⟩
    have : k = pairs.toNat := by simpa using hk
    subst this
    exact ⟨hst, hd⟩
  · have e : (2 * pairs).toNat = 2 * pairs.toNat := by
      rw [UInt64.toNat_mul]; exact Nat.mod_eq_of_lt (by simp only [UInt64.reduceToNat]; omega)
    rw [toNat_add_of_le (z := w) (by omega), e]; rfl

/-- A table that is copied after itself is right for one more bit. -/
theorem Table.double {work work' : Nat → UInt64} {main k : Nat} {lengths : List Nat}
    (h : Table work main lengths k (placeOf lengths (k + 1)))
    (low : ∀ i, i < 2 ^ k → work' (main + i) = work (main + i))
    (copy : ∀ i, i < 2 ^ k → work' (main + 2 ^ k + i) = work (main + i)) :
    Table work' main lengths (k + 1) (placeOf lengths (k + 1)) := by
  intro i hi
  rw [Nat.pow_succ] at hi
  by_cases hlow : i < 2 ^ k
  · rw [low i hlow]; exact h i hlow
  · have hsame : ∀ s, placeIn lengths s < placeOf lengths (k + 1) →
        (StartsWord lengths (i - 2 ^ k).testBit s ↔ StartsWord lengths i.testBit s) := by
      intro s hs
      by_cases h0 : lengths.getD s 0 = 0
      · exact ⟨fun x => absurd h0 x.1, fun x => absurd h0 x.1⟩
      · have hlt := (placeIn_lt_iff h0 _).mp hs
        rw [StartsWord, StartsWord, high_congr (f := (i - 2 ^ k).testBit) (g := i.testBit) fun j hj => ?_]
        have : i - 2 ^ k = i % 2 ^ k := by
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        rw [this, Nat.testBit_mod_two_pow, decide_eq_true (by omega), Bool.true_and]
    have e : main + i = main + 2 ^ k + (i - 2 ^ k) := by omega
    rw [e, copy _ (by omega)]
    rcases h (i - 2 ^ k) (by omega) with ⟨s, s1, s2, s3⟩ | ⟨z, z1⟩
    · exact .inl ⟨s, s1, (hsame s s1).mp s2, s3⟩
    · exact .inr ⟨z, fun s s1 s2 => z1 s s1 ((hsame s s1).mpr s2)⟩

theorem fill_ends {lengths : List Nat} (m : Mem n c w) (h : Room w main aux p slots)
    (hl : ∀ x ∈ lengths, x ≤ longestWord) (hu : used lengths ≤ 2 ^ longestWord)
    (hlen : lengths.length ≤ slots.toNat) (hs : slots.toNat < 2 ^ 40)
    (hm : Measured m.now.work aux.toNat lengths) (hsort : Sorted m.now.work aux.toNat lengths)
    (hp : ∀ k, 1 ≤ k → k < 16 →
      (m.now.work (aux.toNat + 32 + k)).toNat = placeOf lengths (k + 1)) :
    let m' := fill m h
    (∃ k, k ≤ lengths.length + 2 ^ (p.toNat - 1) + p.toNat ∧
      Step m m' k (fun j => main.toNat ≤ j ∧ j < main.toNat + 2 ^ p.toNat)) ∧
      Table m'.now.work main.toNat lengths p.toNat (placeOf lengths (p.toNat + 1)) := by
  have hw := w.toNat_lt
  have hin := h.inside
  have hap := h.apart
  have hmost := h.most
  have hleast := h.least
  have two : 2 ≤ 2 ^ p.toNat := Nat.pow_le_pow_right (n := 2) (by decide) hleast
  have p15 : 2 ^ p.toNat ≤ 2 ^ 15 := Nat.pow_le_pow_right (by decide) hmost
  -- What the parts leave alone.
  have keep : ∀ {m' : Mem n c w} {k}, Step m m' k (fun j => main.toNat ≤ j ∧
      j < main.toNat + 2 ^ p.toNat) → Measured m'.now.work aux.toNat lengths ∧
      Sorted m'.now.work aux.toNat lengths ∧ ∀ k, 1 ≤ k → k < 16 →
        (m'.now.work (aux.toNat + 32 + k)).toNat = placeOf lengths (k + 1) := fun hst =>
    ⟨⟨fun k k1 k2 => by rw [hst.same _ (by omega)]; exact hm.limit k k1 k2,
      fun k k1 k2 => by rw [hst.same _ (by omega)]; exact hm.shift k k1 k2⟩,
      fun s s1 => by rw [hst.same _ (by omega)]; exact hsort s s1,
      fun k k1 k2 => by rw [hst.same _ (by omega)]; exact hp k k1 k2⟩
  have one := toNat_add_of_le (x := main) (y := 1) (z := w) (by
    simp only [UInt64.reduceToNat]; omega)
  simp only [UInt64.reduceToNat] at one
  have a33 := h.at_ (i := 33) (by simp only [UInt64.reduceToNat]; omega)
  simp only [UInt64.reduceToNat] at a33
  intro m'
  show (∃ k, _ ∧ Step m (fill m h) _ _) ∧ Table (fill m h).now.work _ _ _ _
  unfold fill
  simp only [Mem.withWork_eq]
  generalize hm0 : (m.setWork main 0 _).setWork (main + 1) 0 _ = m0
  have s0 : Step m m0 0 (fun j => main.toNat ≤ j ∧ j < main.toNat + 2 ^ p.toNat) := by
    rw [← hm0]
    exact (Step.refl.set _ _ _ (by omega)).set _ _ _ (by rw [one]; omega)
  have t0 : Table m0.now.work main.toNat lengths 1 0 := fun i hi => by
    refine .inr ⟨?_, fun _ h => absurd h (Nat.not_lt_zero _)⟩
    rw [← hm0, Mem.work_setWork, Mem.work_setWork, one]
    by_cases hi1 : i = 1
    · rw [ite_eq_left (by omega)]; rfl
    · rw [ite_eq_right (by omega), ite_eq_left (by omega)]; rfl
  obtain ⟨k1, k2, k3⟩ := keep s0
  have hstop : (m0.now.work (aux + 33).toNat).toNat = placeOf lengths 2 := by
    rw [a33]; exact k3 1 (by decide) (by decide)
  have p1 := place_ends (lengths := lengths) 1 0 (m0.now.work (aux + 33).toNat)
    (m0.noteWork (aux + 33) (h.lt (by simp only [UInt64.reduceToNat]; omega))) h hleast hl hu hlen
    (Nat.le_refl _) rfl hstop k1 k2 t0
  obtain ⟨st1, tb1⟩ := p1
  rw [hstop] at tb1
  have st1 := (s0.note (aux + 33) (h.lt (by simp only [UInt64.reduceToNat]; omega))).trans
    (st1.mono fun j hj => ⟨hj.1, Nat.lt_of_lt_of_le hj.2 (Nat.add_le_add_left two _)⟩)
  refine loop_rule (fun left i pairs k _ m' => i.toNat + left.toNat = p.toNat + 1 ∧ 2 ≤ i.toNat ∧
      2 * pairs.toNat = 2 ^ (i.toNat - 1) ∧ k.toNat = placeOf lengths i.toNat ∧
      Step m m' (placeOf lengths i.toNat + (i.toNat - 2) + (pairs.toNat - 1))
        (fun j => main.toNat ≤ j ∧ j < main.toNat + 2 ^ p.toNat) ∧
      Table m'.now.work main.toNat lengths (i.toNat - 1) (placeOf lengths i.toNat))
    (fun m' => (∃ k, k ≤ lengths.length + 2 ^ (p.toNat - 1) + p.toNat ∧
        Step m m' k (fun j => main.toNat ≤ j ∧ j < main.toNat + 2 ^ p.toNat)) ∧
      Table m'.now.work main.toNat lengths p.toNat (placeOf lengths (p.toNat + 1))) ?_ ?_ _ ?_
  · rintro left i pairs k _ m' h0 hknown ⟨hi, hi2, hpairs, hk, hst, htab⟩
    have e := toNat_pred h0
    have hisucc : (i + 1).toNat = i.toNat + 1 := toNat_add_of_le (z := 32) (by
      simp only [UInt64.reduceToNat]; omega)
    have hpow : 2 ^ i.toNat = 4 * pairs.toNat := by
      rw [show i.toNat = i.toNat - 1 + 1 by omega, Nat.pow_succ, ← hpairs]; omega
    have hile := Nat.pow_le_pow_right (n := 2) (by decide) (show i.toNat ≤ p.toNat by omega)
    have hps : (2 * pairs).toNat = 2 * pairs.toNat := by
      rw [UInt64.toNat_mul]; exact Nat.mod_eq_of_lt (by simp only [UInt64.reduceToNat]; omega)
    have a32 := h.address 32 i (by simp only [UInt64.reduceToNat]; omega)
    simp only [UInt64.reduceToNat] at a32
    obtain ⟨dst, dcopy⟩ := double_ends pairs m'.tick h (by omega)
    generalize double pairs m'.tick h _ = m1 at dst dcopy ⊢
    have dst' : Step m m1 _ _ := hst.tick.trans (dst.mono fun j hj => by omega)
    obtain ⟨k1, k2, k3⟩ := keep dst'
    have hstop : (m1.now.work (aux + (32 + i)).toNat).toNat = placeOf lengths (i.toNat + 1) := by
      rw [a32]; exact k3 _ (by omega) (by omega)
    have htab' : Table m1.now.work main.toNat lengths i.toNat (placeOf lengths i.toNat) := by
      have := Table.double (work' := m1.now.work) (k := i.toNat - 1)
        (by rw [Nat.sub_add_cancel (by omega)]; exact htab)
        (fun j hj => dst.same _ (by omega)) (fun j hj => by
          rw [← hpairs]; exact dcopy j (by omega))
      rwa [Nat.sub_add_cancel (by omega)] at this
    obtain ⟨pst, ptab⟩ := place_ends (lengths := lengths) i k (m1.now.work (aux + (32 + i)).toNat)
      (m1.noteWork (aux + (32 + i)) (by rw [a32]; omega)) h (by omega) hl hu hlen (by omega) hk hstop
      k1 k2 (by rw [hk]; exact htab')
    have pst' := (dst'.note (aux + (32 + i)) (by rw [a32]; omega)).trans
      (pst.mono fun j hj => ⟨hj.1, by omega⟩)
    refine ⟨by omega, by omega, ?_, by rw [hisucc]; exact hstop, ?_, ?_⟩
    · rw [hisucc, hps, Nat.add_sub_cancel, hpow]; omega
    · refine pst'.cast ?_
      rw [hisucc, hps, placeOf]; omega
    · rw [hisucc, Nat.add_sub_cancel]; rw [hstop] at ptab; exact ptab
  · rintro i pairs k _ m' _ ⟨hi, hi2, hpairs, hk, hst, htab⟩
    have hi' : i.toNat = p.toNat + 1 := by simpa using hi
    rw [hi'] at hst htab hpairs
    refine ⟨⟨_, ?_, hst⟩, htab⟩
    have := placeOf_le lengths (p.toNat + 1)
    rw [Nat.add_sub_cancel] at hpairs
    have : 2 ^ p.toNat = 2 * 2 ^ (p.toNat - 1) := by
      rw [← Nat.pow_succ', Nat.succ_eq_add_one, Nat.sub_add_cancel hleast]
    omega
  · have e : (p - 1).toNat = p.toNat - 1 := UInt64.toNat_sub_of_le p 1 hleast
    refine ⟨?_, Nat.le_refl _, rfl, hstop, st1.cast ?_, tb1⟩
    · rw [e]; simp only [UInt64.reduceToNat]; omega
    · simp only [UInt64.reduceToNat, placeOf, show countOf lengths 0 = 0 from rfl]; omega

/-! ## Building -/

/-- **The tables of a code.** `main`, `aux` and `p` are as in `Room`. -/
structure Built (work : Nat → UInt64) (main aux p : Nat) (lengths : List Nat) : Prop where
  /-- The main table is right for the words of at most `p` bits. -/
  table : Table work main lengths p (placeOf lengths (p + 1))
  /-- The limits and shifts are those of the code. -/
  measured : Measured work aux lengths
  /-- All words are in order. -/
  sorted : Sorted work aux lengths

/-- Word `aux` is not part of the tables, nor is anything outside them. -/
theorem Built.congr {work work' : Nat → UInt64} {main aux p slots : Nat} {lengths : List Nat}
    (h : Built work main aux p lengths) (hlen : lengths.length ≤ slots)
    (low : ∀ j, main ≤ j → j < main + 2 ^ p → work' j = work j)
    (high : ∀ j, aux < j → j < aux + 48 + slots → work' j = work j) :
    Built work' main aux p lengths where
  table i hi := by rw [low _ (by omega) (by omega)]; exact h.table i hi
  measured :=
    ⟨fun k k1 k2 => by rw [high _ (by omega) (by omega)]; exact h.measured.limit k k1 k2,
      fun k k1 k2 => by rw [high _ (by omega) (by omega)]; exact h.measured.shift k k1 k2⟩
  sorted s hs := by
    have h1 : placeIn lengths s < lengths.length := by
      have := placeOf_le lengths (lengths.getD s 0 + 1)
      have := (placeIn_lt_iff hs _).mpr (Nat.lt_succ_self _)
      rw [Nat.succ_eq_add_one] at this; omega
    rw [high _ (by omega) (by omega)]; exact h.sorted s hs

/-- What the core says of some lengths. -/
def judged (lengths : List Nat) : UInt64 :=
  if Complete lengths then 1 else if FewDistances lengths then 2 else 0

theorem verdict_eq {lengths : List Nat} (hl : ∀ x ∈ lengths, x ≤ longestWord)
    (hs : lengths.length < 2 ^ 40) {value total : UInt64} (hv : value.toNat = 2 * used lengths)
    (ht : total.toNat = placeOf lengths 16) : verdict value total = judged lengths := by
  have hle := placeOf_le lengths 16
  have e15 : (total <<< 15).toNat = placeOf lengths 16 * 2 ^ 15 := by
    rw [UInt64.toNat_shiftLeft, show (15 : UInt64).toNat % 64 = 15 from rfl, Nat.shiftLeft_eq, ht,
      Nat.mod_eq_of_lt (by omega)]
  have few := fewDistances_iff hl
  have full : 2 ^ longestWord = 32768 := rfl
  unfold verdict judged
  by_cases h1 : value = 65536
  · have : value.toNat = 65536 := by rw [h1]; rfl
    have hc : Complete lengths := by show used lengths = 2 ^ longestWord; omega
    rw [ite_eq_left h1, ite_eq_left hc]
  · have h1' : value.toNat ≠ 65536 := fun e => h1 (UInt64.toNat_inj.mp e)
    have hc : ¬ Complete lengths := by show ¬ used lengths = 2 ^ longestWord; omega
    rw [ite_eq_right h1, ite_eq_right hc]
    by_cases h2 : value = total <<< 15
    · have := congrArg UInt64.toNat h2
      rw [ite_eq_left h2]
      by_cases h3 : total ≤ 1
      · have := UInt64.le_iff_toNat_le.mp h3
        simp only [UInt64.reduceToNat] at this
        rw [ite_eq_left h3, ite_eq_left (few.mpr ⟨by omega, by omega⟩)]
      · rw [ite_eq_right h3, ite_eq_right fun h => h3 (UInt64.le_iff_toNat_le.mpr (by
          have := (few.mp h).2; simp only [UInt64.reduceToNat]; omega))]
    · rw [ite_eq_right h2, ite_eq_right fun h => h2 (UInt64.toNat_inj.mp (by
        have := (few.mp h).1; omega))]

theorem judged_ne {lengths : List Nat} :
    judged lengths ≠ 0 ↔ Complete lengths ∨ FewDistances lengths := by
  unfold judged
  split
  · next h => exact ⟨fun _ => .inl h, fun _ => by decide⟩
  · next h => split
              · next h' => exact ⟨fun _ => .inr h', fun _ => by decide⟩
              · next h' => exact ⟨fun h => absurd rfl h, fun x => (x.elim h h').elim⟩

theorem judged_one {lengths : List Nat} : judged lengths = 1 ↔ Complete lengths := by
  unfold judged
  split
  · next h => exact ⟨fun _ => h, fun _ => rfl⟩
  · next h => split
              · exact ⟨fun e => absurd e (by decide), fun x => absurd x h⟩
              · exact ⟨fun e => absurd e (by decide), fun x => absurd x h⟩

/-- **Building.** The verdict is `judged`. Unless it is 0, the tables are those of the code. The rounds
are at most three for each length, half the main table, and 46. -/
theorem build_ends (first count : UInt64) (m : Mem n c w) (h : Room w main aux p slots) (hf)
    (apart : first.toNat + count.toNat ≤ main.toNat ∨ aux.toNat + 48 + slots.toNat ≤ first.toNat)
    (hcs : count.toNat ≤ slots.toNat) (hs : slots.toNat < 2 ^ 40) :
    let lengths := lengthsIn m.now.work first.toNat count.toNat
    let m' := build first count m h hf
    m'.now.work aux.toNat = judged lengths ∧
      (judged lengths ≠ 0 → Built m'.now.work main.toNat aux.toNat p.toNat lengths) ∧
      ∃ k, k ≤ 3 * count.toNat + 2 ^ (p.toNat - 1) + 46 ∧
        Step m m' k (fun j => main.toNat ≤ j ∧ j < main.toNat + 2 ^ p.toNat ∨
          aux.toNat ≤ j ∧ j < aux.toNat + 48 + slots.toNat) := by
  have hw := w.toNat_lt
  have hin := h.inside
  have hap := h.apart
  have hmost := h.most
  have hpos := Nat.two_pow_pos p.toNat
  have hpos' := Nat.two_pow_pos (p.toNat - 1)
  generalize hL : lengthsIn m.now.work first.toNat count.toNat = lengths
  have hlen : lengths.length = count.toNat := hL ▸ lengthsIn_length _ _ _
  have hl : ∀ x ∈ lengths, x ≤ longestWord := hL ▸ lengthsIn_le _ _ _
  intro _ m'
  show (build first count m h hf).now.work _ = _ ∧ (_ → Built (build first count m h hf).now.work
    _ _ _ _) ∧ ∃ k, _ ∧ Step m (build first count m h hf) _ _
  unfold build
  obtain ⟨cst, cz⟩ := clear_ends m h
  generalize clear m h = m1 at cst cz ⊢
  have hL1 : lengthsIn m1.now.work first.toNat count.toNat = lengths :=
    (lengthsIn_congr fun i hi => cst.same _ (by omega)).trans hL
  obtain ⟨tst, tc⟩ := tally_ends first count m1 h hf (by omega) cz
  rw [hL1] at tc
  dsimp only
  generalize tally first count m1 h hf = m2 at tst tc ⊢
  have st2 := cst.trans tst
  have weak : ∀ j, aux.toNat + 32 ≤ j ∧ j < aux.toNat + 48 →
      main.toNat ≤ j ∧ j < main.toNat + 2 ^ p.toNat ∨
        aux.toNat ≤ j ∧ j < aux.toNat + 48 + slots.toNat := fun j hj => by omega
  have st2 := st2.mono weak
  refine measure_ends lengths (by omega) m2 h _ tc
    (fun m' : Mem n c w => m'.now.work aux.toNat = judged lengths ∧
      (judged lengths ≠ 0 → Built m'.now.work main.toNat aux.toNat p.toNat lengths) ∧
      ∃ k, k ≤ 3 * count.toNat + 2 ^ (p.toNat - 1) + 46 ∧
        Step m m' k (fun j => main.toNat ≤ j ∧ j < main.toNat + 2 ^ p.toNat ∨
          aux.toNat ≤ j ∧ j < aux.toNat + 48 + slots.toNat)) ?_
  intro value total m3 hv ht hm3 hp3 mst
  have st3 := st2.trans (mst.mono fun j hj => by omega)
  rw [verdict_eq hl (by omega) hv ht]
  split
  · next h0 =>
    refine ⟨?_, fun hn => absurd h0 hn, _, ?_, st3.set _ _ _ (by omega)⟩
    · rw [Mem.work_setWork, ite_eq_left rfl, h0]
    · omega
  · next h0 =>
    have ok := judged_ne.mp h0
    have hu := used_le hl ok
    have hL3 : lengthsIn m3.now.work first.toNat count.toNat = lengths :=
      (lengthsIn_congr fun i hi => st3.same _ (by omega)).trans hL
    obtain ⟨sst, sp, ss⟩ := sort_ends first count m3 h hf (by omega) hcs hs (by rwa [hL3])
    rw [hL3] at sp ss
    generalize sort first count m3 h hf = m4 at sst sp ss ⊢
    have hm4 : Measured m4.now.work aux.toNat lengths :=
      ⟨fun k k1 k2 => by rw [sst.same _ (by omega)]; exact hm3.limit k k1 k2,
        fun k k1 k2 => by rw [sst.same _ (by omega)]; exact hm3.shift k k1 k2⟩
    obtain ⟨⟨k, hk, fst⟩, ft⟩ := fill_ends m4 h hl hu (by omega) hs hm4 ss sp
    generalize fill m4 h = m5 at fst ft ⊢
    have st5 := (st3.trans (sst.mono fun j hj => by omega)).trans (fst.mono fun j hj => .inl hj)
    refine ⟨by rw [Mem.work_setWork, ite_eq_left rfl], fun _ => ?_, _, ?_, st5.set _ _ _ (by omega)⟩
    · have b5 : Built m5.now.work main.toNat aux.toNat p.toNat lengths :=
        ⟨ft, ⟨fun k k1 k2 => by rw [fst.same _ (by omega)]; exact hm4.limit k k1 k2,
          fun k k1 k2 => by rw [fst.same _ (by omega)]; exact hm4.shift k k1 k2⟩,
          fun s hs0 => by rw [fst.same _ (by omega)]; exact ss s hs0⟩
      exact b5.congr (slots := slots.toNat) (by omega)
        (fun j j1 j2 => by rw [Mem.work_setWork, ite_eq_right (by omega)])
        (fun j j1 j2 => by rw [Mem.work_setWork, ite_eq_right (by omega)])
    · omega

end LeanGz.Core.Codes
