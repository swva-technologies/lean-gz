-- SPDX-License-Identifier: MIT
import LeanGz

/-!
# The promises can be kept

A list of promises that contradicts itself could be proved by nobody. Here a stand-in meets
each list that is about a core. It is the specification itself with a made-up record of its
accesses, so it shows that the statements agree with one another and with the
specification, and says nothing about any core. The audit does not count it.
-/

namespace LeanGzAudit

open LeanGz

/-- The bytes that earlier calls wrote, which the stand-in keeps in word 0. -/
def already (first : Bool) (m : Memory) : Nat := if first then 0 else (m.work 0).toNat

/-- A decoder that looks up its answer in the specification. -/
def standIn (spec : Nat → List UInt8 → Result) : Decoder where
  workWords := 1
  call first input capacity limit before :=
    let r := spec capacity input
    let total := already first before + limit
    let written := min total r.bytes.size
    { answer := r.upTo total
      after :=
        { output := fun p => if p < written then r.bytes.getD p 0 else before.output p
          work := fun i => if i = 0 then UInt64.ofNat written else before.work i }
      accesses := [⟨.output, true, 0, written⟩, ⟨.work, true, 0, 8⟩]
      rounds := 0 }

section
variable {spec : Nat → List UInt8 → Result} {input : List UInt8} {capacity : Nat}

/-- What an answer that vouches for some bytes says of them. -/
theorem written_upTo {r : Result} {total w : Nat} (h : (r.upTo total).written = some w) :
    w = min total r.bytes.size := by
  unfold Result.upTo at h
  split at h
  · cases h; omega
  · split at h <;> cases h; omega

/-- `more` is answered only where bytes are missing. -/
theorem isMore_upTo {r : Result} {total : Nat} (h : (r.upTo total).isMore = true) :
    total < r.bytes.size := by
  unfold Result.upTo at h
  split at h
  · assumption
  · split at h <;> cases h

/-- The last of some calls answers as one call with the sum of their limits, and has
written what that one would have. -/
theorem goOn_last (hs : (spec capacity input).bytes.size ≤ capacity) (hc : capacity < 2 ^ 63)
    (limits : List Nat) (first : Bool) (before : Memory) (o : Outcome)
    (h : o ∈ ((standIn spec).goOn first input capacity limits before).getLast?) :
    o.answer = (spec capacity input).upTo (already first before + limits.sum) ∧
      (∀ p, p < already first before + limits.sum → p < (spec capacity input).bytes.size →
        o.after.output p = (spec capacity input).bytes.getD p 0) ∧
      ∀ p, min (already first before + limits.sum) (spec capacity input).bytes.size ≤ p →
        o.after.output p = before.output p := by
  induction limits generalizing first before with
  | nil => cases h
  | cons limit limits ih =>
    simp only [Decoder.goOn] at h
    by_cases hm : ((spec capacity input).upTo (already first before + limit)).isMore = true
    · have hlt := isMore_upTo hm
      have hw : already false ((standIn spec).call first input capacity limit before).after =
          already first before + limit := by
        simp only [already, standIn, Bool.false_eq_true, if_false, if_true]
        rw [UInt64.toNat_ofNat_of_lt' (by simp only [UInt64.size]; omega)]
        simp only [already] at hlt; omega
      cases limits with
      | nil =>
        have : ((standIn spec).call first input capacity limit before).answer.isMore = true := hm
        rw [this] at h
        simp only [Decoder.goOn, if_true, List.getLast?_singleton, Option.mem_def,
          Option.some.injEq] at h
        subst h
        refine ⟨by simp [standIn], fun p h1 h2 => ?_, fun p h1 => ?_⟩
        · exact if_pos (by simp only [List.sum_cons, List.sum_nil] at h1; omega)
        · exact if_neg (by simp only [List.sum_cons, List.sum_nil] at h1; omega)
      | cons limit' limits =>
        have : ((standIn spec).call first input capacity limit before).answer.isMore = true := hm
        rw [this, if_pos rfl] at h
        have ⟨a, b, c⟩ := ih false ((standIn spec).call first input capacity limit before).after
          (by simpa [Decoder.goOn, List.getLast?_cons_cons] using h)
        rw [hw] at a b c
        rw [List.sum_cons, ← Nat.add_assoc]
        refine ⟨a, b, fun p hp => (c p hp).trans (if_neg ?_)⟩
        simp only [List.sum_cons] at hp ⊢; omega
    · have : ((standIn spec).call first input capacity limit before).answer.isMore = false :=
        Bool.eq_false_iff.mpr hm
      rw [this] at h
      simp only [Bool.false_eq_true, if_false, List.getLast?_singleton, Option.mem_def,
        Option.some.injEq] at h
      subst h
      have hge : (spec capacity input).bytes.size ≤ already first before + limit := by
        refine Nat.le_of_not_lt fun hlt => hm ?_
        simp [Result.upTo, hlt, Answer.isMore]
      have e : ∀ t, (spec capacity input).bytes.size ≤ t →
          (spec capacity input).upTo t =
            (spec capacity input).upTo (already first before + limit) := by
        intro t ht
        simp only [Result.upTo, Nat.not_lt.mpr ht, Nat.not_lt.mpr hge, if_false]
      simp only [List.sum_cons]
      refine ⟨(e _ (by omega)).symm, fun p _ h2 => if_pos ?_, fun p h1 => if_neg ?_⟩ <;> omega

end

/-- The stand-in meets a decoder's whole list, for any specification that keeps to its
capacity and any budget. -/
theorem standIn_keeps (spec : Nat → List UInt8 → Result) (budget : Budget)
    (hs : ∀ capacity input, (spec capacity input).bytes.size ≤ capacity) :
    (standIn spec).Keeps spec budget where
  exact input capacity limit before _ := by
    refine ⟨by simp [standIn, already], fun w hw p hp => ?_⟩
    have := written_upTo hw
    exact if_pos (by omega)
  in_bounds input capacity limits before _ := by
    have stores : ∀ (limits : List Nat) first before,
        ∀ a ∈ ((standIn spec).goOn first input capacity limits before).flatMap (·.accesses),
          a.store = true ∧ (a.region = .output ∧ a.start + a.length ≤ capacity ∨
            a.region = .work ∧ a.start + a.length ≤ 8) := by
      intro limits
      induction limits with
      | nil => intro _ _ a h; cases h
      | cons limit limits ih =>
        intro first before a h
        rw [Decoder.goOn, List.flatMap_cons, List.mem_append] at h
        cases h with
        | inl h =>
          have := hs capacity input
          simp only [standIn, List.mem_cons, List.not_mem_nil, or_false] at h
          rcases h with rfl | rfl
          · refine ⟨rfl, .inl ⟨rfl, ?_⟩⟩; simp only; omega
          · exact ⟨rfl, .inr ⟨rfl, Nat.le_refl _⟩⟩
        | inr h =>
          split at h
          · exact ih _ _ a h
          · cases h
    intro earlier a later e
    have ⟨h1, h2⟩ := stores limits true before a (by
      have : a ∈ earlier ++ a :: later := by simp
      exact e ▸ this)
    rcases h2 with ⟨r, h⟩ | ⟨r, h⟩ <;> simp only [Access.Allowed, r, h1]
    · exact h
    · exact h
  changes_are_stores first input capacity limit before _ := by
    refine ⟨fun p hp => ⟨_, .head _, rfl, rfl, Nat.zero_le _, ?_⟩,
      fun i hi => ⟨_, .tail _ (.head _), rfl, rfl, 0, ⟨Nat.le_refl _, by decide⟩, ?_⟩⟩
    · refine Nat.lt_of_not_le fun h => hp (if_neg ?_)
      simp only [Nat.zero_add] at h; omega
    · exact Decidable.byContradiction fun h => hi (if_neg fun e => h e.symm)
  frame input capacity limits before hf o ho w hw p hp := by
    have ⟨a, _, c⟩ := goOn_last (hs _ _) hf.2.1 limits true before o ho
    rw [a] at hw
    exact c p (by have := written_upTo hw; omega)
  bounded input capacity limits before _ x hx := by
    have zero : ∀ (limits : List Nat) first before,
        ∀ o ∈ (standIn spec).goOn first input capacity limits before, o.rounds = 0 := by
      intro limits
      induction limits with
      | nil => intro _ _ o h; cases h
      | cons limit limits ih =>
        intro first before o h
        rw [Decoder.goOn, List.mem_cons] at h
        rcases h with rfl | h
        · rfl
        · split at h
          · exact ih _ _ o h
          · cases h
    rw [zero limits true before x.2 (List.of_mem_zip hx).2]; exact Nat.zero_le _
  bounded_together input capacity limits before _ := by
    have zero : ∀ (limits : List Nat) first before,
        (((standIn spec).goOn first input capacity limits before).map (·.rounds)).sum = 0 := by
      intro limits
      induction limits with
      | nil => intros; rfl
      | cons limit limits ih =>
        intro first before
        rw [Decoder.goOn, List.map_cons, List.sum_cons]
        split
        · rw [ih]; rfl
        · rfl
    rw [show ((standIn spec).calls input capacity limits before) = _ from rfl, Decoder.calls,
      zero]
    exact Nat.zero_le _
  resumable input capacity limits limit before before' _ hf _ he o ho := by
    have ⟨a, b, _⟩ := goOn_last (hs _ _) hf.2.1 limits true before o ho
    have hle := hs capacity input
    have ha : already true before = 0 := rfl
    rw [ha, Nat.zero_add] at a b
    have e : (spec capacity input).upTo limits.sum = (spec capacity input).upTo limit := by
      by_cases h : limits.sum = limit
      · rw [h]
      · simp only [Result.upTo]
        rw [if_neg (by omega), if_neg (by omega)]
    have one : ((standIn spec).call true input capacity limit before').answer =
        (spec capacity input).upTo limit := by simp [standIn, already]
    refine ⟨by rw [a, one, e], fun w hw p hp => ?_⟩
    rw [a] at hw
    have h1 := written_upTo hw
    rw [e] at hw
    have h2 := written_upTo hw
    rw [b p (by omega) (by omega)]
    exact (if_pos (by simp only [already, if_true]; omega)).symm

/-- The list for stored blocks can be met. -/
theorem stored_consistent : ∃ d, Stored.Promise d := ⟨_, standIn_keeps _ _ inflateStored_size⟩

/-- The list for inflate can be met. -/
theorem inflate_consistent : ∃ d, Inflate.Promise d := ⟨_, standIn_keeps _ _ inflate_size⟩

/-- The list for gzip can be met. -/
theorem gzip_consistent : ∃ d, Gzip.Promise d := ⟨_, standIn_keeps _ _ gunzip_size⟩

/-- The list for CRC-32 can be met. -/
theorem crc32_consistent : ∃ c, Crc32.Promise c := by
  refine ⟨⟨0, fun work => (work, [], 0), fun _ crc input =>
    (~~~ input.foldl crcByte (~~~ crc), [], 0)⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro work done input _
    simp only [crc32, UInt32.not_not, List.foldl_append]
  · intro _ e a l h; cases e <;> cases h
  · intro work i h; exact absurd rfl h
  · intro _ crc input _
    exact ⟨fun e a l h => by (cases e <;> cases h), fun a h => by cases h⟩
  · intro _; exact Nat.zero_le _
  · intro _ _ _ _; exact Nat.zero_le _

end LeanGzAudit
