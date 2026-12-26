-- SPDX-License-Identifier: MIT
import LeanGz.Memory.Refinement

/-!
# From one call to every sequence of calls

`Decoder.Keeps` speaks of one call and of many. Here all of it follows from what one call
does (`OneCall`), given what the work area holds between calls (`State`).
-/

namespace LeanGz

/-- What the work area and the output hold between two calls for an input: `used` bytes of the
input are used, and `written` bytes are out. -/
abbrev State := (input : List UInt8) → (capacity used written : Nat) → Memory → Prop

/-- One call does its part. Before it, `used` bytes of the input were used and `written`
were out; after it, `used'` are used. -/
structure OneCall (r : Result) (state : State) (budget : Budget) (words : Nat)
    (input : List UInt8) (capacity used written limit : Nat) (before : Memory) (o : Outcome)
    (used' : Nat) : Prop where
  /-- It goes forward, inside the input. -/
  forward : used ≤ used' ∧ used' ≤ input.length
  /-- It answers what the specification says. -/
  answer : o.answer = r.upTo (written + limit)
  /-- The bytes that it vouches for are the specification's, and it changed none after them. -/
  output : ∀ w, o.answer.written = some w → (∀ p, p < w → o.after.output p = r.bytes.getD p 0) ∧
    ∀ p, w ≤ p → o.after.output p = before.output p
  /-- If there is more, the next call can go on. -/
  goes_on : o.answer.isMore = true → state input capacity used' (written + limit) o.after
  /-- Its work is paid for by the input it used and the output it wrote. -/
  rounds : o.rounds ≤ budget.perInput * (used' - used) +
    budget.perOutput * min limit (capacity - written) + budget.fixed
  /-- It keeps to its memory. -/
  inside : ∀ a ∈ o.accesses, a.Inside input.length capacity words
  /-- What it read of the output was there before it, or it had written it itself. It wrote every
  byte that it vouches for and that was not there. -/
  backed : ∃ total, Backed written total o.accesses.reverse ∧
    ∀ w, o.answer.written = some w → total = w

/-- A budget that is no lower serves as well. -/
theorem OneCall.loosen {r : Result} {state : State} {budget budget' : Budget} {words : Nat}
    {input : List UInt8} {capacity used written limit : Nat} {before : Memory} {o : Outcome}
    {used' : Nat} (h : OneCall r state budget words input capacity used written limit before o used')
    (h1 : budget.perInput ≤ budget'.perInput) (h2 : budget.perOutput ≤ budget'.perOutput)
    (h3 : budget.fixed ≤ budget'.fixed) :
    OneCall r state budget' words input capacity used written limit before o used' :=
  { h with rounds := Nat.le_trans h.rounds (Nat.add_le_add (Nat.add_le_add
      (Nat.mul_le_mul_right _ h1) (Nat.mul_le_mul_right _ h2)) h3) }

section

variable {d : Decoder} {spec : Nat → List UInt8 → Result} {budget : Budget} {state : State}

/-- What an answer that vouches for some bytes says of them. -/
theorem Result.written_upTo {r : Result} {total w : Nat} (h : (r.upTo total).written = some w) :
    w = min total r.bytes.size := by
  unfold Result.upTo at h
  split at h
  · cases h; omega
  · split at h <;> cases h; omega

/-- `more` is answered only where bytes are missing. -/
theorem Result.isMore_upTo {r : Result} {total : Nat} (h : (r.upTo total).isMore = true) :
    total < r.bytes.size := by
  unfold Result.upTo at h
  split at h
  · assumption
  · split at h <;> cases h

/-- Where no bytes are missing, a higher limit changes nothing. -/
theorem Result.upTo_of_le {r : Result} {a b : Nat} (ha : r.bytes.size ≤ a)
    (hb : r.bytes.size ≤ b) : r.upTo a = r.upTo b := by
  simp only [Result.upTo, Nat.not_lt.mpr ha, Nat.not_lt.mpr hb, ite_false]

/-- What a call may start from: anything if it is the first, and otherwise what the last
one left. -/
def Starts (state : State) (first : Bool) (input : List UInt8) (capacity used written : Nat)
    (before : Memory) : Prop :=
  if first then used = 0 ∧ written = 0 else state input capacity used written before

/-- Every call for an input of a size that a caller can hand over does its part. -/
def EachCall (d : Decoder) (spec : Nat → List UInt8 → Result) (budget : Budget)
    (state : State) : Prop :=
  ∀ first input capacity limit used written before, Fits input capacity [limit] →
    Starts state first input capacity used written before →
    ∃ used', OneCall (spec capacity input) state budget d.workWords input capacity used written
      limit before (d.call first input capacity limit before) used'

theorem Fits.tail {input : List UInt8} {capacity limit : Nat} {limits : List Nat}
    (h : Fits input capacity (limit :: limits)) :
    Fits input capacity [limit] ∧ Fits input capacity limits :=
  ⟨⟨h.1, h.2.1, fun l hl => h.2.2 l (by cases hl with | head => exact .head _ | tail _ h => cases h)⟩,
    h.1, h.2.1, fun l hl => h.2.2 l (.tail _ hl)⟩

/-- The last of some calls answers as one call with the sum of their limits, and leaves in
the output what that one would. -/
theorem goOn_last (each : EachCall d spec budget state) {input : List UInt8} {capacity : Nat}
    (limits : List Nat) (first : Bool) (used written : Nat) (before : Memory) (o : Outcome)
    (hf : Fits input capacity limits) (hs : Starts state first input capacity used written before)
    (h : o ∈ (d.goOn first input capacity limits before).getLast?) :
    o.answer = (spec capacity input).upTo (written + limits.sum) ∧
      ∀ w, o.answer.written = some w →
        (∀ p, p < w → o.after.output p = (spec capacity input).bytes.getD p 0) ∧
        ∀ p, w ≤ p → o.after.output p = before.output p := by
  induction limits generalizing first used written before with
  | nil => cases h
  | cons limit limits ih =>
    obtain ⟨used', one⟩ := each first input capacity limit used written before hf.tail.1 hs
    simp only [Decoder.goOn] at h
    generalize ho : d.call first input capacity limit before = o1 at h one
    by_cases hm : o1.answer.isMore = true
    · have hlt := Result.isMore_upTo (one.answer ▸ hm)
      cases limits with
      | nil =>
        simp only [Decoder.goOn, ite_self, List.getLast?_singleton, Option.mem_def,
          Option.some.injEq] at h
        subst h
        exact ⟨one.answer, one.output⟩
      | cons limit' limits =>
        rw [hm, ite_eq_left rfl] at h
        have ⟨a, b⟩ := ih false used' (written + limit) o1.after hf.tail.2 (one.goes_on hm)
          (by simpa [Decoder.goOn, List.getLast?_cons_cons] using h)
        rw [List.sum_cons, ← Nat.add_assoc]
        refine ⟨a, fun w hw => ⟨(b w hw).1, fun p hp => ((b w hw).2 p hp).trans ?_⟩⟩
        have hw := Result.written_upTo (a ▸ hw)
        have h1 : o1.answer.written = some (written + limit) := by
          rw [one.answer, Result.upTo, ite_eq_left hlt]; rfl
        exact (one.output _ h1).2 p (by omega)
    · rw [ite_eq_right hm] at h
      simp only [List.getLast?_singleton, Option.mem_def, Option.some.injEq] at h
      subst h
      have hge : (spec capacity input).bytes.size ≤ written + limit := by
        refine Nat.le_of_not_lt fun hlt => hm ?_
        rw [one.answer, Result.upTo, ite_eq_left hlt]; rfl
      refine ⟨one.answer.trans (Result.upTo_of_le hge ?_), one.output⟩
      rw [List.sum_cons]; omega

/-- Every call of a sequence keeps to its memory. `before` are the accesses of the calls before them,
which stored every byte that is out. -/
theorem goOn_allowed (each : EachCall d spec budget state) {input : List UInt8} {capacity : Nat}
    (limits : List Nat) (first : Bool) (used written : Nat) (memory : Memory)
    (hf : Fits input capacity limits)
    (hs : Starts state first input capacity used written memory) (before : List Access)
    (stored : ∀ p, p < written → ∃ w ∈ before, w.region = .output ∧ w.store ∧ w.Covers p) :
    ∀ earlier a later,
      (d.goOn first input capacity limits memory).flatMap (·.accesses) = earlier ++ a :: later →
      a.Allowed input.length capacity (8 * d.workWords) (before ++ earlier) := by
  induction limits generalizing first used written memory before with
  | nil => intro earlier a later e; simp [Decoder.goOn] at e
  | cons limit limits ih =>
    obtain ⟨used', one⟩ := each first input capacity limit used written memory hf.tail.1 hs
    intro earlier a later e
    rw [Decoder.goOn, List.flatMap_cons] at e
    generalize d.call first input capacity limit memory = o at one e
    obtain ⟨total, backed, full⟩ := one.backed
    have full : o.answer.isMore = true → total = written + limit := fun hm => by
      refine full _ ?_
      rw [one.answer, Result.upTo, ite_eq_left (Result.isMore_upTo (one.answer ▸ hm))]; rfl
    have here : ∀ later', o.accesses = earlier ++ a :: later' →
        a.Allowed input.length capacity (8 * d.workWords) (before ++ earlier) := fun later' e => by
      refine (one.inside a (by simp [e])).allowed fun hr hl p hp => ?_
      rcases backed.loads later'.reverse a earlier.reverse (by simp [e]) hr hl p hp with h | h
      · exact (stored p h).imp fun _ ⟨hw, h⟩ => ⟨List.mem_append_left _ hw, h⟩
      · exact h.imp fun _ ⟨hw, h⟩ => ⟨List.mem_append_right _ (List.mem_reverse.mp hw), h⟩
    rcases List.append_eq_append_iff.mp e with ⟨l, h1, h2⟩ | ⟨l, h1, h2⟩
    · split at h2
      · next hm =>
        rw [h1, ← List.append_assoc]
        refine ih false used' _ _ hf.tail.2 (one.goes_on hm) _ (fun p hp => ?_) l a later h2
        by_cases h : p < written
        · exact (stored p h).imp fun _ ⟨hw, h⟩ => ⟨List.mem_append_left _ hw, h⟩
        · exact (backed.stores p (by omega) (by rw [full hm]; exact hp)).imp fun _ ⟨hw, h⟩ =>
            ⟨List.mem_append_right _ (List.mem_reverse.mp hw), h⟩
      · simp at h2
    · cases l with
      | nil =>
        rw [List.append_nil] at h1
        split at h2
        · next hm =>
          have := ih false used' _ _ hf.tail.2 (one.goes_on hm) (before ++ earlier) (fun p hp => ?_)
            [] a later h2.symm
          · simpa using this
          · by_cases h : p < written
            · exact (stored p h).imp fun _ ⟨hw, h⟩ => ⟨List.mem_append_left _ hw, h⟩
            · exact (backed.stores p (by omega) (by rw [full hm]; exact hp)).imp fun _ ⟨hw, h⟩ =>
                ⟨List.mem_append_right _ (h1 ▸ List.mem_reverse.mp hw), h⟩
        · simp at h2
      | cons b l =>
        simp only [List.cons_append, List.cons.injEq] at h2
        obtain ⟨rfl, _⟩ := h2
        exact here l h1

/-- The work of a sequence of calls, each on its own and together. -/
theorem goOn_rounds (each : EachCall d spec budget state) {input : List UInt8} {capacity : Nat}
    (limits : List Nat) (first : Bool) (used written : Nat) (before : Memory)
    (hf : Fits input capacity limits)
    (hs : Starts state first input capacity used written before) :
    (∀ x ∈ limits.zip (d.goOn first input capacity limits before),
      x.2.rounds ≤ budget.perInput * input.length + budget.perOutput * min x.1 capacity +
        budget.fixed) ∧
    ((d.goOn first input capacity limits before).map (·.rounds)).sum ≤
      budget.perInput * (input.length - used) +
        budget.perOutput * min limits.sum (capacity - written) + budget.fixed * limits.length := by
  induction limits generalizing first used written before with
  | nil => exact ⟨fun x h => (by cases h), Nat.zero_le _⟩
  | cons limit limits ih =>
    obtain ⟨used', one⟩ := each first input capacity limit used written before hf.tail.1 hs
    have h1 := one.rounds
    have ⟨f1, f2⟩ := one.forward
    rw [Decoder.goOn]
    generalize ho : d.call first input capacity limit before = o1 at one h1
    constructor
    · intro x hx
      rw [List.zip_cons_cons, List.mem_cons] at hx
      rcases hx with rfl | hx
      · refine Nat.le_trans h1 (Nat.add_le_add_right (Nat.add_le_add ?_ ?_) _)
        · exact Nat.mul_le_mul_left _ (by omega)
        · exact Nat.mul_le_mul_left _ (by simp only; omega)
      · split at hx
        · next hm => exact (ih false used' _ _ hf.tail.2 (one.goes_on hm)).1 x hx
        · simp at hx
    · rw [List.map_cons, List.sum_cons, List.sum_cons, List.length_cons, Nat.mul_succ]
      have i1 : budget.perInput * (used' - used) + budget.perInput * (input.length - used') =
          budget.perInput * (input.length - used) := by
        rw [← Nat.mul_add]; congr 1; omega
      have i2 : budget.perOutput * min limit (capacity - written) +
          budget.perOutput * min limits.sum (capacity - (written + limit)) =
          budget.perOutput * min (limit + limits.sum) (capacity - written) := by
        rw [← Nat.mul_add]; congr 1; omega
      split
      · next hm =>
        have := (ih false used' _ _ hf.tail.2 (one.goes_on hm)).2
        omega
      · simp only [List.map_nil, List.sum_nil]; omega

/-- **All that a decoder promises, from what one call does.** -/
theorem keeps_of_eachCall
    (size : ∀ capacity input, (spec capacity input).bytes.size ≤ capacity) (each : EachCall d spec budget state)
    (honest : ∀ first input capacity limit before, Fits input capacity [limit] →
      let o := d.call first input capacity limit before
      Honest before o.after o.accesses) :
    d.Keeps spec budget where
  exact input capacity limit before hf := by
    obtain ⟨_, one⟩ := each true input capacity limit 0 0 before hf ⟨rfl, rfl⟩
    exact ⟨by simpa using one.answer, fun w hw => (one.output w hw).1⟩
  in_bounds input capacity limits before hf :=
    goOn_allowed each limits true 0 0 before hf ⟨rfl, rfl⟩ [] fun p h => absurd h (Nat.not_lt_zero p)
  changes_are_stores := honest
  frame input capacity limits before hf o ho w hw :=
    ((goOn_last each limits true 0 0 before o hf ⟨rfl, rfl⟩ ho).2 w hw).2
  bounded input capacity limits before hf :=
    (goOn_rounds each limits true 0 0 before hf ⟨rfl, rfl⟩).1
  bounded_together input capacity limits before hf := by
    simpa [Decoder.calls] using (goOn_rounds each limits true 0 0 before hf ⟨rfl, rfl⟩).2
  resumable input capacity limits limit before before' _ hf hl he o ho := by
    have ⟨a, b⟩ := goOn_last each limits true 0 0 before o hf ⟨rfl, rfl⟩ ho
    obtain ⟨_, one⟩ := each true input capacity limit 0 0 before'
      ⟨hf.1, hf.2.1, by simpa using hl⟩ ⟨rfl, rfl⟩
    have hsize := size capacity input
    have e : (spec capacity input).upTo (0 + limits.sum) =
        (spec capacity input).upTo (0 + limit) := by
      by_cases h : 0 + limits.sum < (spec capacity input).bytes.size
      · rw [show limits.sum = limit by omega]
      · exact Result.upTo_of_le (by omega) (by omega)
    have same := a.trans (e.trans one.answer.symm)
    refine ⟨same, fun w hw p hp => ?_⟩
    rw [(b w hw).1 p hp, (one.output w (same ▸ hw)).1 p hp]

end

/-! ## The specification -/

/-- What an answer says of the result that it was given for. -/
def Result.Says (r : Result) (limit : Nat) : Answer → Prop
  | .done consumed written => r.bytes.size ≤ limit ∧ written = r.bytes.size ∧ r.ending = .ok consumed
  | .more written => written = limit ∧ limit < r.bytes.size
  | .refused why => r.bytes.size ≤ limit ∧ r.ending = .error why

theorem Result.says {r : Result} {limit : Nat} {answer : Answer} (h : answer = r.upTo limit) :
    r.Says limit answer := by
  unfold Result.upTo at h
  split at h
  · subst h; exact ⟨rfl, by assumption⟩
  · split at h <;> subst h
    · exact ⟨by omega, rfl, by assumption⟩
    · exact ⟨by omega, by assumption⟩

end LeanGz
