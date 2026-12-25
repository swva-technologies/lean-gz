-- SPDX-License-Identifier: MIT
import LeanGz.Promises

/-!
# Codes are unambiguous

A code word is a number of some bits, highest first. Words of one length are consecutive, and
everything that starts with a shorter word lies below them (`firstWord_apart`). So no word starts
another, and reading finds the one word that the bits start with.

A complete code has a word for every sequence of bits: `exists_word` finds the shortest length at
which the bits, as a number, are below the end of that length's words.
-/

namespace LeanGz

/-! ## Bits as a number, highest first -/

/-- The first `n` of some bits as a number, the first one highest. -/
def high (bit : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n + 1 => 2 * high bit n + (bit n).toNat

theorem high_lt (bit : Nat → Bool) (n : Nat) : high bit n < 2 ^ n := by
  induction n with
  | zero => exact Nat.one_pos
  | succ n ih => have := (bit n).toNat_le; rw [high, Nat.pow_succ]; omega

theorem testBit_high (bit : Nat → Bool) (n i : Nat) :
    (high bit n).testBit i = (decide (i < n) && bit (n - 1 - i)) := by
  induction n generalizing i with
  | zero => simp [high]
  | succ n ih =>
    have := (bit n).toNat_le
    cases i with
    | zero =>
      rw [high, Nat.testBit_zero, Nat.mul_add_mod]
      simp only [Nat.zero_lt_succ, decide_true, Bool.true_and, Nat.add_sub_cancel, Nat.sub_zero]
      cases bit n <;> rfl
    | succ i =>
      rw [high, Nat.testBit_succ, show (2 * high bit n + (bit n).toNat) / 2 = high bit n by omega, ih]
      simp only [Nat.add_lt_add_iff_right, Nat.add_sub_cancel, show n - 1 - i = n - (i + 1) by omega]

/-- Fewer bits are the higher part. -/
theorem high_div (bit : Nat → Bool) {n m : Nat} (h : n ≤ m) :
    high bit m / 2 ^ (m - n) = high bit n := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_div_two_pow, testBit_high, testBit_high]
  by_cases hi : i < n
  · rw [decide_eq_true hi, decide_eq_true (by omega), show m - 1 - (i + (m - n)) = n - 1 - i by omega]
  · rw [decide_eq_false hi, decide_eq_false (by omega)]; rfl

theorem high_congr {f g : Nat → Bool} {n : Nat} (h : ∀ i, i < n → f i = g i) :
    high f n = high g n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [high, high, ih fun i hi => h i (by omega), h n (by omega)]

/-- Some bits, and zeros after them. -/
def padded (bits : Bits) (i : Nat) : Bool := bits.getD i false

theorem wordBits_length (n v : Nat) : (wordBits n v).length = n := by simp [wordBits]

/-- A word starts some bits exactly if they are long enough and make its number. -/
theorem wordBits_prefix {n v : Nat} (hv : v < 2 ^ n) (bits : Bits) :
    wordBits n v <+: bits ↔ n ≤ bits.length ∧ high (padded bits) n = v := by
  constructor
  · intro h
    have hl := h.length_le
    rw [wordBits_length] at hl
    refine ⟨hl, Nat.eq_of_testBit_eq fun i => ?_⟩
    rw [testBit_high]
    by_cases hi : i < n
    · have := h.getElem (i := n - 1 - i) (by rw [wordBits_length]; omega)
      rw [decide_eq_true hi, Bool.true_and, padded, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by omega), Option.getD_some, ← this]
      simp only [wordBits, List.getElem_map, List.getElem_range]
      rw [show n - 1 - (n - 1 - i) = i by omega]
    · rw [decide_eq_false hi, Bool.false_and]
      exact (Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hv
        (Nat.pow_le_pow_right (by decide) (by omega)))).symm
  · rintro ⟨hl, rfl⟩
    rw [List.prefix_iff_eq_take, wordBits_length]
    apply List.ext_getElem (by rw [wordBits_length, List.length_take]; omega)
    intro i h1 _
    rw [wordBits_length] at h1
    simp only [wordBits, List.getElem_map, List.getElem_range, List.getElem_take, testBit_high]
    rw [decide_eq_true (by omega), Bool.true_and, show n - 1 - (n - 1 - i) = i by omega, padded,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]

/-! ## Reading a code in which no word starts another -/

/-- No word starts another, and no two symbols have the same word. -/
def Code.Free (code : Code) : Prop :=
  ∀ e ∈ code, ∀ e' ∈ code, e.1 <+: e'.1 → e = e'

theorem Code.mem_after {bit : Bool} {code : Code} {word : Bits} {s : Nat} :
    (word, s) ∈ code.after bit ↔ (bit :: word, s) ∈ code := by
  simp only [Code.after, List.mem_filterMap]
  constructor
  · rintro ⟨⟨w, t⟩, hm, he⟩
    cases w with
    | nil => cases he
    | cons b w =>
      dsimp only at he
      split at he
      · next hb => cases he; exact hb ▸ hm
      · cases he
  · exact fun h => ⟨_, h, by simp⟩

theorem Code.Free.after {code : Code} (h : code.Free) (bit : Bool) : (code.after bit).Free := by
  rintro ⟨w, s⟩ h1 ⟨w', s'⟩ h2 hp
  have := h _ (mem_after.mp h1) _ (mem_after.mp h2) (List.cons_prefix_cons.mpr ⟨rfl, hp⟩)
  simp only [Prod.mk.injEq, List.cons.injEq, true_and] at this
  rw [this.1, this.2]

/-- Bits that start with a word read as its symbol. -/
theorem Code.read_word {code : Code} (hf : code.Free) {word : Bits} {s : Nat}
    (h : (word, s) ∈ code) (hne : word ≠ []) (rest : Bits) :
    code.read (word ++ rest) = .ok (s, rest) := by
  induction word generalizing code with
  | nil => exact absurd rfl hne
  | cons b word ih =>
    have hm := Code.mem_after.mpr h
    rw [List.cons_append, Code.read]
    dsimp only
    split
    · next w t he =>
      have h1 := List.mem_of_find?_eq_some he
      have h2 := List.find?_some he
      simp only [List.isEmpty_iff] at h2
      subst h2
      have := (hf.after b) _ h1 _ hm List.nil_prefix
      simp only [Prod.mk.injEq] at this
      rw [← this.1, this.2]; rfl
    · next he =>
      rw [ite_eq_right (by rw [List.isEmpty_iff]; exact List.ne_nil_of_mem hm)]
      refine ih (hf.after b) hm fun e => ?_
      subst e
      have := List.find?_eq_none.mp he _ hm
      exact this rfl

/-- Bits that start with no word are refused: for their end if some word starts with them, and
otherwise for what they are. -/
theorem Code.read_none {code : Code} (hne : ∀ e ∈ code, e.1 ≠ []) (bits : Bits)
    (h : ∀ e ∈ code, ¬ e.1 <+: bits) :
    ((∃ e ∈ code, bits <+: e.1) → code.read bits = .error .truncated) ∧
      ((∀ e ∈ code, ¬ bits <+: e.1) → code.read bits = .error .badSymbol) := by
  induction bits generalizing code with
  | nil =>
    constructor
    · rintro ⟨e, he, _⟩
      rw [Code.read, ite_eq_right (by rw [List.isEmpty_iff]; exact List.ne_nil_of_mem he)]
    · intro hn
      rw [Code.read, ite_eq_left]
      cases code with
      | nil => rfl
      | cons e _ => exact absurd List.nil_prefix (hn e (.head _))
  | cons b bits ih =>
    have empty : ∀ e ∈ code.after b, e.1 ≠ [] := by
      rintro ⟨w, s⟩ he rfl
      exact h _ (mem_after.mp he) (List.cons_prefix_cons.mpr ⟨rfl, List.nil_prefix⟩)
    have none : (code.after b).find? (·.1.isEmpty) = none := List.find?_eq_none.mpr
      fun e he hw => empty e he (List.isEmpty_iff.mp hw)
    have ih := ih empty (by
      rintro ⟨w, s⟩ he hp
      exact h _ (mem_after.mp he) (List.cons_prefix_cons.mpr ⟨rfl, hp⟩))
    rw [Code.read]
    simp only [none]
    constructor
    · rintro ⟨⟨w, s⟩, he, hp⟩
      cases w with
      | nil => exact absurd rfl (hne _ he)
      | cons b' w =>
        obtain ⟨rfl, hp'⟩ := List.cons_prefix_cons.mp hp
        have hm := Code.mem_after.mpr he
        rw [ite_eq_right (by rw [List.isEmpty_iff]; exact List.ne_nil_of_mem hm)]
        exact ih.1 ⟨_, hm, hp'⟩
    · intro hn
      split
      · rfl
      · exact ih.2 fun ⟨w, s⟩ he hp =>
          hn _ (mem_after.mp he) (List.cons_prefix_cons.mpr ⟨rfl, hp⟩)

/-! ## The numbers of the words -/

/-- How many symbols have a word shorter than `n` bits: where the words of `n` bits begin in the
order of all words. -/
def placeOf (lengths : List Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => placeOf lengths n + countOf lengths n

/-- How many symbols before this one have a word of the same length. -/
def rank (lengths : List Nat) (s : Nat) : Nat := (lengths.take s).count (lengths.getD s 0)

/-- A symbol's word as a number. -/
def valueOf (lengths : List Nat) (s : Nat) : Nat :=
  firstWord lengths (lengths.getD s 0) + rank lengths s

theorem wordOf_eq (lengths : List Nat) (s : Nat) :
    wordOf lengths s = wordBits (lengths.getD s 0) (valueOf lengths s) := rfl

/-- How much words shorter than `n` bits take up, in units of a word of 15. -/
def usedBelow (lengths : List Nat) (n : Nat) : Nat :=
  ((List.range n).map fun k => countOf lengths k * 2 ^ (longestWord - k)).sum

theorem usedBelow_succ (lengths : List Nat) (n : Nat) :
    usedBelow lengths (n + 1) =
      usedBelow lengths n + countOf lengths n * 2 ^ (longestWord - n) := by
  simp [usedBelow, List.range_succ]

theorem firstWord_usedBelow (lengths : List Nat) {n : Nat} (hn : n ≤ longestWord) :
    firstWord lengths n * 2 ^ (longestWord - n) = usedBelow lengths n := by
  induction n with
  | zero => rw [firstWord, Nat.zero_mul]; rfl
  | succ n ih =>
    rw [usedBelow_succ, ← ih (by omega), ← Nat.add_mul, firstWord,
      show longestWord - n = longestWord - (n + 1) + 1 by omega, Nat.pow_succ]
    generalize 2 ^ (longestWord - (n + 1)) = k
    rw [Nat.mul_comm 2, Nat.mul_assoc, Nat.mul_comm 2]

/-- What the lengths use up is the value after the last word of 15 bits. -/
theorem used_eq (lengths : List Nat) :
    used lengths = firstWord lengths longestWord + countOf lengths longestWord := by
  have h := firstWord_usedBelow lengths (Nat.le_refl longestWord)
  rw [Nat.sub_self, Nat.pow_zero, Nat.mul_one] at h
  rw [h, show used lengths = usedBelow lengths (longestWord + 1) from rfl, usedBelow_succ, Nat.sub_self,
    Nat.pow_zero, Nat.mul_one]

theorem usedBelow_mono (lengths : List Nat) {n m : Nat} (h : n ≤ m) :
    usedBelow lengths n ≤ usedBelow lengths m := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => rw [Nat.succ_eq_add_one, usedBelow_succ]; omega

/-- Unless the lengths ask for too many words, the words of `n` bits have `n` bits. -/
theorem firstWord_fits {lengths : List Nat} (h : used lengths ≤ 2 ^ longestWord) {n : Nat}
    (hn : n ≤ longestWord) : firstWord lengths n + countOf lengths n ≤ 2 ^ n := by
  have h1 := firstWord_usedBelow lengths hn
  have h2 := usedBelow_succ lengths n
  have h3 : usedBelow lengths (n + 1) ≤ used lengths := usedBelow_mono lengths (by omega)
  rw [← h1, ← Nat.add_mul] at h2
  have h4 : (firstWord lengths n + countOf lengths n) * 2 ^ (longestWord - n) ≤
      2 ^ n * 2 ^ (longestWord - n) := by
    rw [← Nat.pow_add, show n + (longestWord - n) = longestWord by omega]; omega
  exact Nat.le_of_mul_le_mul_right h4 (Nat.two_pow_pos _)

/-- Everything that starts with a word of `n` bits lies below the longer words. -/
theorem firstWord_apart (lengths : List Nat) {n m : Nat} (h : n < m) :
    (firstWord lengths n + countOf lengths n) * 2 ^ (m - n) ≤ firstWord lengths m := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases e : n = m
    · subst e; rw [firstWord, Nat.add_sub_cancel_left, Nat.pow_one, Nat.mul_comm]; exact Nat.le_refl _
    · have := ih (by omega)
      rw [firstWord, show m + 1 - n = m - n + 1 by omega, Nat.pow_succ, ← Nat.mul_assoc]
      omega

theorem placeOf_mono (lengths : List Nat) {n m : Nat} (h : n ≤ m) :
    placeOf lengths n ≤ placeOf lengths m := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => rw [Nat.succ_eq_add_one, placeOf]; omega

section
variable {lengths : List Nat} {s t : Nat}

theorem lt_of_getD (h : lengths.getD s 0 ≠ 0) : s < lengths.length := by
  refine Nat.lt_of_not_le fun hs => h ?_
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hs]; rfl

theorem take_succ_count (n : Nat) (hs : s < lengths.length) :
    (lengths.take (s + 1)).count n =
      (lengths.take s).count n + if lengths.getD s 0 = n then 1 else 0 := by
  rw [List.take_succ_eq_append_getElem hs, List.count_append, List.count_singleton,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hs, Option.getD_some]
  simp

theorem take_count_mono (n : Nat) (h : s ≤ t) :
    (lengths.take s).count n ≤ (lengths.take t).count n :=
  List.Sublist.count_le _ (List.take_sublist_take_left h)

theorem rank_lt (h : lengths.getD s 0 ≠ 0) : rank lengths s < countOf lengths (lengths.getD s 0) := by
  have := take_succ_count (lengths.getD s 0) (lt_of_getD h)
  have : (lengths.take (s + 1)).count (lengths.getD s 0) ≤ lengths.count (lengths.getD s 0) :=
    List.Sublist.count_le _ (List.take_sublist _ _)
  simp only [ite_true] at *
  rw [countOf, ite_eq_right h, rank]; omega

/-- Of two symbols with words of one length, the later one has the higher rank. -/
theorem rank_strict (h : lengths.getD s 0 ≠ 0) (e : lengths.getD s 0 = lengths.getD t 0)
    (hst : s < t) : rank lengths s < rank lengths t := by
  have h1 := take_succ_count (lengths.getD s 0) (lt_of_getD h)
  have h2 := take_count_mono (lengths := lengths) (lengths.getD s 0) (Nat.succ_le_of_lt hst)
  simp only [ite_true, Nat.succ_eq_add_one] at h1 h2
  rw [rank, rank, ← e]; omega

theorem rank_inj (h : lengths.getD s 0 ≠ 0) (e : lengths.getD s 0 = lengths.getD t 0)
    (hr : rank lengths s = rank lengths t) : s = t := by
  rcases Nat.lt_trichotomy s t with hst | hst | hst
  · have := rank_strict h e hst; omega
  · exact hst
  · have := rank_strict (e ▸ h) e.symm hst; omega

/-- Every rank below the count is some symbol's. -/
theorem exists_rank {n r : Nat} (hr : r < countOf lengths n) :
    ∃ s, lengths.getD s 0 = n ∧ rank lengths s = r := by
  have hn : n ≠ 0 := fun e => by rw [countOf, ite_eq_left e] at hr; omega
  rw [countOf, ite_eq_right hn] at hr
  have : ∀ k, k ≤ lengths.length → r < (lengths.take k).count n →
      ∃ s, lengths.getD s 0 = n ∧ rank lengths s = r := by
    intro k
    induction k with
    | zero => intro _ h; simp at h
    | succ k ih =>
      intro hk h
      by_cases h' : r < (lengths.take k).count n
      · exact ih (by omega) h'
      · rw [take_succ_count n (by omega)] at h
        split at h
        · next e => exact ⟨k, e, by rw [rank, e]; omega⟩
        · omega
  exact this lengths.length (Nat.le_refl _) (by rwa [List.take_length])

theorem getD_le (hl : ∀ n ∈ lengths, n ≤ longestWord) (s : Nat) :
    lengths.getD s 0 ≤ longestWord := by
  rw [List.getD_eq_getElem?_getD]
  cases h : lengths[s]? with
  | none => exact Nat.zero_le _
  | some n => exact hl n (List.mem_of_getElem? h)

theorem valueOf_lt (h : lengths.getD s 0 ≠ 0) :
    valueOf lengths s <
      firstWord lengths (lengths.getD s 0) + countOf lengths (lengths.getD s 0) :=
  Nat.add_lt_add_left (rank_lt h) _

theorem valueOf_fits (hl : ∀ n ∈ lengths, n ≤ longestWord) (hu : used lengths ≤ 2 ^ longestWord)
    (h : lengths.getD s 0 ≠ 0) : valueOf lengths s < 2 ^ lengths.getD s 0 :=
  Nat.lt_of_lt_of_le (valueOf_lt h) (firstWord_fits hu (getD_le hl s))

/-- Bits start with a symbol's word, if there are enough of them. -/
def StartsWord (lengths : List Nat) (bit : Nat → Bool) (s : Nat) : Prop :=
  lengths.getD s 0 ≠ 0 ∧ high bit (lengths.getD s 0) = valueOf lengths s

/-- Bits start with at most one word. -/
theorem StartsWord.unique {bit : Nat → Bool} (hs : StartsWord lengths bit s) (ht : StartsWord lengths bit t) :
    s = t := by
  have one : ∀ {s t}, StartsWord lengths bit s → StartsWord lengths bit t →
      ¬ lengths.getD s 0 < lengths.getD t 0 := fun {s t} hs ht hlt => by
    have h1 := high_div bit (Nat.le_of_lt hlt)
    have h2 := firstWord_apart lengths hlt
    have h3 := valueOf_lt hs.1
    have h4 : firstWord lengths (lengths.getD t 0) ≤ valueOf lengths t := Nat.le_add_right _ _
    rw [hs.2, ht.2] at h1
    have h5 := (Nat.le_div_iff_mul_le (Nat.two_pow_pos _)).mpr (Nat.le_trans h2 h4)
    omega
  have e : lengths.getD s 0 = lengths.getD t 0 := by
    have := one hs ht; have := one ht hs; omega
  have hv : valueOf lengths s = valueOf lengths t := by rw [← hs.2, ← ht.2, e]
  exact rank_inj hs.1 e (by rw [valueOf, valueOf, e] at hv; omega)

/-- If the bits start with no word shorter than `n` bits, they are at or above the first of that
length. -/
theorem firstWord_le_high {bit : Nat → Bool} {n : Nat}
    (h : ∀ s, StartsWord lengths bit s → n ≤ lengths.getD s 0) : firstWord lengths n ≤ high bit n := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    have ih := ih fun s hs => Nat.le_of_succ_le (h s hs)
    have : firstWord lengths n + countOf lengths n ≤ high bit n := by
      refine Nat.le_of_not_lt fun hlt => ?_
      obtain ⟨s, e, hr⟩ := exists_rank (lengths := lengths) (n := n)
        (r := high bit n - firstWord lengths n) (by omega)
      have hn : n ≠ 0 := fun e0 => by
        rw [e0, countOf, ite_eq_left rfl] at hlt; rw [e0] at ih; omega
      have := h s ⟨by rw [e]; exact hn, by rw [valueOf, e, hr]; omega⟩
      omega
    rw [firstWord, high]; omega

/-- All bits start with a word of a complete code. -/
theorem exists_word (hc : Complete lengths) (bit : Nat → Bool) : ∃ s, StartsWord lengths bit s := by
  refine Classical.byContradiction fun hn => ?_
  have h := firstWord_le_high (lengths := lengths) (bit := bit) (n := longestWord + 1)
    fun s hs => absurd ⟨s, hs⟩ hn
  have h1 : high bit (longestWord + 1) = 2 * high bit longestWord + (bit longestWord).toNat := rfl
  have h2 := high_lt bit longestWord
  have h3 := (bit longestWord).toNat_le
  have h4 : 2 * (firstWord lengths longestWord + countOf lengths longestWord) ≤ _ := h
  rw [← used_eq, show used lengths = 2 ^ longestWord from hc] at h4
  omega

/-! ## Reading a code given by its lengths -/

theorem mem_codeOf {word : Bits} :
    (word, s) ∈ codeOf lengths ↔ lengths.getD s 0 ≠ 0 ∧ word = wordOf lengths s := by
  simp only [codeOf, List.mem_map, List.mem_filter, List.mem_range, Prod.mk.injEq]
  constructor
  · rintro ⟨t, ⟨_, h⟩, rfl, rfl⟩; exact ⟨by simpa using h, rfl⟩
  · rintro ⟨h, rfl⟩; exact ⟨s, ⟨lt_of_getD h, by simpa using h⟩, rfl, rfl⟩

/-- A symbol's word starts some bits exactly if they are long enough and match it. -/
theorem wordOf_prefix (hl : ∀ n ∈ lengths, n ≤ longestWord) (hu : used lengths ≤ 2 ^ longestWord)
    (h : lengths.getD s 0 ≠ 0) (bits : Bits) :
    wordOf lengths s <+: bits ↔
      lengths.getD s 0 ≤ bits.length ∧ StartsWord lengths (padded bits) s := by
  rw [wordOf_eq, wordBits_prefix (valueOf_fits hl hu h)]
  exact ⟨fun ⟨a, b⟩ => ⟨a, h, b⟩, fun ⟨a, _, b⟩ => ⟨a, b⟩⟩

theorem codeOf_free (hl : ∀ n ∈ lengths, n ≤ longestWord) (hu : used lengths ≤ 2 ^ longestWord) :
    (codeOf lengths).Free := by
  rintro ⟨w, s⟩ ms ⟨w', t⟩ mt hp
  obtain ⟨hs, rfl⟩ := mem_codeOf.mp ms
  obtain ⟨ht, rfl⟩ := mem_codeOf.mp mt
  have h1 := ((wordOf_prefix hl hu hs _).mp hp).2
  have h2 := ((wordOf_prefix hl hu ht _).mp (List.prefix_refl _)).2
  rw [h1.unique h2]

/-- A symbol that is read is one that has a word. -/
theorem Code.read_mem {code : Code} {bits rest : Bits} (h : code.read bits = .ok (s, rest)) :
    ∃ word, (word, s) ∈ code := by
  induction bits generalizing code with
  | nil => unfold Code.read at h; split at h <;> cases h
  | cons b bits ih =>
    unfold Code.read at h
    dsimp only at h
    split at h
    · next he =>
      cases h
      exact ⟨_, Code.mem_after.mp (List.mem_of_find?_eq_some he)⟩
    · split at h
      · cases h
      · obtain ⟨word, hw⟩ := ih h
        exact ⟨_, Code.mem_after.mp hw⟩

theorem read_lt {bits rest : Bits} (h : (codeOf lengths).read bits = .ok (s, rest)) :
    s < lengths.length :=
  have ⟨_, hw⟩ := Code.read_mem h
  lt_of_getD (mem_codeOf.mp hw).1

theorem wordOf_ne_nil (h : lengths.getD s 0 ≠ 0) : wordOf lengths s ≠ [] := by
  intro e
  have := congrArg List.length e
  rw [wordOf_eq, wordBits_length] at this
  exact h this

end

/-- Each symbol's word reads back as that symbol. -/
theorem codes_keep : Codes.Promise := fun _ _ rest hl hu h =>
  Code.read_word (codeOf_free hl hu) (mem_codeOf.mpr ⟨h, rfl⟩) (wordOf_ne_nil h) rest

/-! ## What a table's entry says -/

/-- The two sets of distance codes that are let through: no word, or one of one bit. -/
theorem FewDistances.cases {lengths : List Nat} (h : FewDistances lengths) :
    (∀ s, lengths.getD s 0 = 0) ∨
      ∃ s, lengths.getD s 0 = 1 ∧ ∀ t, lengths.getD t 0 ≠ 0 → t = s := by
  by_cases h0 : ∀ s, lengths.getD s 0 = 0
  · exact .inl h0
  · obtain ⟨s, hs⟩ := Classical.not_forall.mp h0
    have one : ∀ t, lengths.getD t 0 ≠ 0 → lengths.getD t 0 = 1 ∧ lengths.count 1 = 1 := by
      intro t ht
      have hm : lengths.getD t 0 ∈ lengths := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (lt_of_getD ht), Option.getD_some]
        exact List.getElem_mem _
      exact (h _ hm).resolve_left ht
    refine .inr ⟨s, (one s hs).1, fun t ht => ?_⟩
    have r1 := rank_lt hs
    have r2 := rank_lt ht
    rw [(one s hs).1, countOf, ite_eq_right (by decide), (one s hs).2] at r1
    rw [(one t ht).1, countOf, ite_eq_right (by decide), (one s hs).2] at r2
    exact rank_inj ht (by rw [(one t ht).1, (one s hs).1]) (by omega)

set_option maxRecDepth 2000 in
/-- They can be told from the counts: at most one word, and it takes up half of everything. -/
theorem fewDistances_iff {lengths : List Nat} (hl : ∀ n ∈ lengths, n ≤ longestWord) :
    FewDistances lengths ↔
      used lengths = placeOf lengths 16 * 2 ^ 14 ∧ placeOf lengths 16 ≤ 1 := by
  have u : used lengths = usedBelow lengths 16 := rfl
  have c0 : countOf lengths 0 = 0 := rfl
  rw [u]
  simp only [usedBelow_succ, placeOf, longestWord, show usedBelow lengths 0 = 0 from rfl, c0,
    Nat.reduceSub, Nat.reducePow]
  constructor
  · intro h
    have none : ∀ n, n ≠ 1 → countOf lengths n = 0 := fun n hn => by
      rw [countOf]; split
      · rfl
      · next h0 => exact List.count_eq_zero.mpr fun hm => by have := h n hm; omega
    have one : countOf lengths 1 ≤ 1 := by
      rw [countOf, ite_eq_right (by decide)]
      by_cases hm : 1 ∈ lengths
      · have := h 1 hm; omega
      · rw [List.count_eq_zero.mpr hm]; omega
    simp only [none 2 (by decide), none 3 (by decide), none 4 (by decide), none 5 (by decide),
      none 6 (by decide), none 7 (by decide), none 8 (by decide), none 9 (by decide),
      none 10 (by decide), none 11 (by decide), none 12 (by decide), none 13 (by decide),
      none 14 (by decide), none 15 (by decide)]
    omega
  · rintro ⟨h1, h2⟩ n hm
    have others : countOf lengths 2 + countOf lengths 3 + countOf lengths 4 + countOf lengths 5 +
        countOf lengths 6 + countOf lengths 7 + countOf lengths 8 + countOf lengths 9 +
        countOf lengths 10 + countOf lengths 11 + countOf lengths 12 + countOf lengths 13 +
        countOf lengths 14 + countOf lengths 15 = 0 := by omega
    have first : countOf lengths 1 ≤ 1 := by omega
    clear h1 h2
    by_cases h0 : n = 0
    · exact .inl h0
    · have hc : 1 ≤ countOf lengths n := by
        rw [countOf, ite_eq_right h0]; exact List.count_pos_iff.mpr hm
      have hn : n ≤ 15 := hl n hm
      have : n = 1 := by
        have := (by omega : n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 ∨
          n = 10 ∨ n = 11 ∨ n = 12 ∨ n = 13 ∨ n = 14 ∨ n = 15)
        rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl <;> omega
      subst this
      refine .inr ⟨rfl, ?_⟩
      rw [countOf, ite_eq_right h0] at hc
      exact Nat.le_antisymm first hc

/-- An acceptable set of lengths asks for no more words than there are. -/
theorem used_le {lengths : List Nat} (hl : ∀ n ∈ lengths, n ≤ longestWord)
    (ok : Complete lengths ∨ FewDistances lengths) : used lengths ≤ 2 ^ longestWord := by
  rcases ok with h | h
  · exact Nat.le_of_eq h
  · have ⟨h1, h2⟩ := (fewDistances_iff hl).mp h
    have : 2 ^ longestWord = 2 * 2 ^ 14 := rfl
    omega

/-- `entry` is right for some bits, where only the symbols in `among` count: it is
`16 * symbol + length` for the one whose word they start with, or 0 if there is none. -/
def Right (lengths : List Nat) (among : Nat → Prop) (bit : Nat → Bool) (entry : Nat) : Prop :=
  (∃ s, among s ∧ StartsWord lengths bit s ∧ entry = 16 * s + lengths.getD s 0) ∨
    entry = 0 ∧ ∀ s, among s → ¬ StartsWord lengths bit s

/-- **What an entry means.** An entry that is right for the next 15 bits, with zeros after the end
of the input, says what the specification reads. -/
theorem Right.read {lengths : List Nat} {bits : Bits} {bit : Nat → Bool} {entry : Nat}
    (hl : ∀ n ∈ lengths, n ≤ longestWord) (ok : Complete lengths ∨ FewDistances lengths)
    (hb : ∀ i, i < longestWord → bit i = padded bits i)
    (h : Right lengths (fun _ => True) bit entry) :
    (codeOf lengths).read bits =
      if entry = 0 then .error .badSymbol
      else if bits.length < entry % 16 then .error .truncated
      else .ok (entry / 16, bits.drop (entry % 16)) := by
  have hu := used_le hl ok
  have same : ∀ s, StartsWord lengths bit s ↔ StartsWord lengths (padded bits) s := fun s => by
    rw [StartsWord, StartsWord, high_congr fun i hi => hb i (Nat.lt_of_lt_of_le hi (getD_le hl s))]
  have nonempty : ∀ e ∈ codeOf lengths, e.1 ≠ [] := by
    rintro ⟨w, s⟩ he; obtain ⟨hs, rfl⟩ := mem_codeOf.mp he; exact wordOf_ne_nil hs
  rcases h with ⟨s, _, hs, rfl⟩ | ⟨rfl, hn⟩
  · have hs' := (same s).mp hs
    have h15 : lengths.getD s 0 ≤ 15 := getD_le hl s
    have h0 := hs.1
    rw [ite_eq_right (by omega), show (16 * s + lengths.getD s 0) % 16 = lengths.getD s 0 by omega,
      show (16 * s + lengths.getD s 0) / 16 = s by omega]
    split
    · next hlt =>
      refine (Code.read_none nonempty bits ?_).1 ⟨_, mem_codeOf.mpr ⟨h0, rfl⟩, ?_⟩
      · rintro ⟨w, t⟩ he hp
        obtain ⟨ht, rfl⟩ := mem_codeOf.mp he
        have ⟨h1, h2⟩ := (wordOf_prefix hl hu ht bits).mp hp
        rw [h2.unique hs'] at h1; omega
      · have hp : wordOf lengths s <+: bits ++ List.replicate 15 false := by
          refine (wordOf_prefix hl hu h0 _).mpr ⟨by rw [List.length_append, List.length_replicate]; omega, h0, ?_⟩
          rw [← hs'.2]
          refine high_congr fun i _ => ?_
          simp only [padded, List.getD_eq_getElem?_getD, List.getElem?_append,
            List.getElem?_replicate]
          split
          · rfl
          · next hi => rw [List.getElem?_eq_none (Nat.le_of_not_lt hi)]; split <;> rfl
        refine List.prefix_of_prefix_length_le (List.prefix_append _ _) hp ?_
        rw [wordOf_eq, wordBits_length]; omega
    · next hge =>
      have hp := (wordOf_prefix hl hu h0 bits).mpr ⟨by omega, hs'⟩
      obtain ⟨rest, rfl⟩ := hp
      rw [Code.read_word (codeOf_free hl hu) (mem_codeOf.mpr ⟨h0, rfl⟩) (wordOf_ne_nil h0) rest]
      rw [List.drop_left' (by rw [wordOf_eq, wordBits_length])]
  · rw [ite_eq_left rfl]
    have hn : ∀ s, ¬ StartsWord lengths (padded bits) s := fun s hs => hn s trivial ((same s).mpr hs)
    refine (Code.read_none nonempty bits ?_).2 ?_
    · rintro ⟨w, t⟩ he hp
      obtain ⟨ht, rfl⟩ := mem_codeOf.mp he
      exact hn t ((wordOf_prefix hl hu ht bits).mp hp).2
    · rintro ⟨w, t⟩ he hp
      obtain ⟨ht, rfl⟩ := mem_codeOf.mp he
      rcases ok with hc | hf
      · obtain ⟨s, hs⟩ := exists_word hc (padded bits)
        exact hn s hs
      · rcases hf.cases with h0 | ⟨s, h1, h2⟩
        · exact ht (h0 t)
        · -- The only word is a single 0, and what starts it is nothing or itself.
          have e := h2 t ht
          subst e
          by_cases hb : bits = []
          · subst hb
            have r := rank_lt ht
            have f : firstWord lengths 1 = 0 := rfl
            rw [h1] at r
            have c : countOf lengths 1 ≤ 1 := by
              refine Nat.le_of_not_lt fun hc => ?_
              obtain ⟨u, u1, u2⟩ := exists_rank (r := 0) (Nat.lt_trans Nat.one_pos hc)
              obtain ⟨v, v1, v2⟩ := exists_rank hc
              rw [h2 u (by omega)] at u2
              rw [h2 v (by omega)] at v2
              omega
            refine hn t ⟨ht, ?_⟩
            rw [valueOf, h1, f]
            show 0 = _
            omega
          · have hw := List.prefix_iff_eq_take.mp hp
            have : bits.length ≠ 0 := fun e => hb (List.length_eq_zero_iff.mp e)
            rw [List.take_of_length_le (by rw [wordOf_eq, wordBits_length]; omega)] at hw
            exact hn t ((wordOf_prefix hl hu ht bits).mp (hw ▸ List.prefix_refl _)).2

end LeanGz
