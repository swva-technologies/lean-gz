-- SPDX-License-Identifier: MIT
import Translated

/-!
# The Rust copy is right

About `rust_copy.copy`, the translation of `trial/rust-copy/src/lib.rs`. For every input it
ends, without a panic, and does exactly what it should.
-/

open Aeneas.Std Aeneas.Std.Result

/-! ## Loops -/

/-- The loop with this body stops with `b` after going round again `n` times. -/
inductive Runs {α β : Type} (body : α → Result (ControlFlow α β)) : α → Nat → β → Prop where
  /-- It stops at once. -/
  | stop {a : α} {b : β} (h : body a = ok (.done b)) : Runs body a 0 b
  /-- It goes round again. -/
  | again {a a' : α} {b : β} {n : Nat} (h : body a = ok (.cont a')) (rest : Runs body a' n b) :
    Runs body a (n + 1) b

@[simp] theorem bind_ok {α β : Type} (a : α) (f : α → Result β) : (ok a >>= f) = f a := rfl

theorem Runs.loop {α β : Type} {body : α → Result (ControlFlow α β)} {a : α} {n : Nat} {b : β}
    (h : Runs body a n b) : loop body a = ok b := by
  induction h with
  | stop h => rw [Aeneas.Std.loop, h]; rfl
  | again h _ ih => rw [Aeneas.Std.loop, h]; exact ih

/-! ## What single operations do -/

theorem add_ok {a b : Usize} (h : a.val + b.val < 2 ^ 64) :
    (a + b : Result Usize) = ok ⟨a.val + b.val, h⟩ := dif_pos h

theorem sub_ok {a b : Usize} (h : b.val ≤ a.val) :
    (a - b : Result Usize) = ok ⟨a.val - b.val, Nat.lt_of_le_of_lt (Nat.sub_le _ _) a.small⟩ :=
  (if_pos h).trans (dif_pos _)

open core.slice.index in
theorem part_at {α : Type} (s : Slice α) (a b p : Nat) :
    (part s a b).val[p]? = if a + p < b then s.val[a + p]? else none := by
  simp only [part, List.getElem?_drop, List.getElem?_take]

open core.slice.index in
theorem part_length {α : Type} (s : Slice α) {a b : Nat} (hb : b ≤ s.val.length) :
    (part s a b).val.length = b - a := by
  simp only [part, List.length_drop, List.length_take]; omega

open core.slice.index in
theorem putBack_length {α : Type} (s new : Slice α) (a : Nat) :
    (putBack s a new).val.length = s.val.length := by
  unfold putBack; split
  · simp only [List.length_append, List.length_take, List.length_drop]; omega
  · rfl

open core.slice.index in
theorem putBack_at {α : Type} (s new : Slice α) {a : Nat}
    (h : a + new.val.length ≤ s.val.length) (p : Nat) :
    (putBack s a new).val[p]? =
      if a ≤ p ∧ p < a + new.val.length then new.val[p - a]? else s.val[p]? := by
  have ha : (s.val.take a).length = a := by rw [List.length_take]; omega
  simp only [putBack, dif_pos h, List.getElem?_append, ha, List.getElem?_take, List.getElem?_drop]
  repeat' split
  all_goals first | rfl | omega | (congr 1; omega)

/-- `after` is `before` with what `source` holds at positions `a` up to `b`. -/
def Filled (source before after : List U8) (a b : Nat) : Prop :=
  after.length = before.length ∧
    ∀ p, after[p]? = if a ≤ p ∧ p < b then source[p]? else before[p]?

theorem Filled.none (source before : List U8) (a : Nat) : Filled source before before a a :=
  ⟨rfl, fun p => by rw [if_neg (by omega)]⟩

theorem Filled.trans {source x y z : List U8} {a b c : Nat} (hab : a ≤ b) (hbc : b ≤ c)
    (h : Filled source x y a b) (h' : Filled source y z b c) : Filled source x z a c := by
  refine ⟨h'.1.trans h.1, fun p => ?_⟩
  rw [h'.2, h.2]
  repeat' split
  all_goals first | rfl | omega

/-! ## The two loops -/

variable {count : Usize} {source : Slice U8}

theorem words_round {target : Slice U8} {i : Usize} (hs : source.val.length = count.val)
    (ht : target.val.length = count.val) (h : i.val + 8 ≤ count.val) :
    ∃ (target' : Slice U8) (i' : Usize), i'.val = i.val + 8 ∧
      Filled source.val target.val target'.val i.val (i.val + 8) ∧
      rust_copy.copy_loop0.body count source target i = ok (.cont (target', i')) := by
  have small := count.small
  have hi : i.val + (8#usize).val < 2 ^ 64 := by show i.val + 8 < _; omega
  have in_s : i.val ≤ i.val + 8 ∧ i.val + 8 ≤ source.val.length := by omega
  have in_t : i.val ≤ i.val + 8 ∧ i.val + 8 ≤ target.val.length := by omega
  have ls := part_length source (a := i.val) in_s.2
  have lt := part_length target (a := i.val) in_t.2
  refine ⟨core.slice.index.putBack target i.val (core.slice.index.part source i.val (i.val + 8)),
    ⟨i.val + 8, hi⟩, rfl, ⟨putBack_length .., fun p => ?_⟩, ?_⟩
  · rw [putBack_at _ _ (by omega), part_at, ls]
    repeat' split
    all_goals first | rfl | omega | (congr 1; omega)
  · have ge : (⟨count.val - i.val, by omega⟩ : Usize) ≥ 8#usize := by
      show 8 ≤ count.val - i.val; omega
    simp only [rust_copy.copy_loop0.body, sub_ok (show i.val ≤ count.val by omega), bind_ok,
      if_pos ge, add_ok hi, core.slice.index.Slice.index_mut, core.slice.index.Slice.index,
      core.slice.index.SliceIndexRangeUsizeSlice, if_pos in_t, if_pos in_s,
      core.slice.Slice.copy_from_slice, ls, lt, if_true]

theorem words_stop {target : Slice U8} {i : Usize} (hi : i.val ≤ count.val)
    (h : count.val < i.val + 8) :
    rust_copy.copy_loop0.body count source target i = ok (.done (target, i)) := by
  have lt : ¬ (⟨count.val - i.val, by have := count.small; omega⟩ : Usize) ≥ 8#usize := by
    show ¬ 8 ≤ count.val - i.val; omega
  simp only [rust_copy.copy_loop0.body, sub_ok hi, bind_ok, if_neg lt]

theorem words_run (n : Nat) {target : Slice U8} {i : Usize}
    (hs : source.val.length = count.val) (ht : target.val.length = count.val)
    (hi : i.val + 8 * n ≤ count.val) (hn : count.val < i.val + 8 * n + 8) :
    ∃ (target' : Slice U8) (i' : Usize), i'.val = i.val + 8 * n ∧
      Filled source.val target.val target'.val i.val (i.val + 8 * n) ∧
      Runs (fun x => rust_copy.copy_loop0.body count source x.1 x.2) (target, i) n
        (target', i') := by
  induction n generalizing target i with
  | zero => exact ⟨target, i, rfl, .none .., .stop (words_stop hi hn)⟩
  | succ n ih =>
    obtain ⟨t1, i1, e1, f1, r1⟩ := words_round hs ht (i := i) (by omega)
    obtain ⟨t2, i2, e2, f2, r2⟩ := ih (target := t1) (i := i1) (f1.1.trans ht) (by omega) (by omega)
    rw [e1] at e2 f2
    rw [show i.val + 8 * (n + 1) = i.val + 8 + 8 * n by omega]
    exact ⟨t2, i2, e2, f1.trans (by omega) (by omega) f2, .again r1 r2⟩

theorem bytes_round {target : Slice U8} {i : Usize} (hs : source.val.length = count.val)
    (ht : target.val.length = count.val) (h : i.val < count.val) :
    ∃ (target' : Slice U8) (i' : Usize), i'.val = i.val + 1 ∧
      Filled source.val target.val target'.val i.val (i.val + 1) ∧
      rust_copy.copy_loop1.body count source target i = ok (.cont (target', i')) := by
  have hi : i.val + (1#usize).val < 2 ^ 64 := by
    have := count.small; show i.val + 1 < _; omega
  have in_s : i.val < source.val.length := by omega
  have in_t : i.val < target.val.length := by omega
  refine ⟨⟨target.val.set i.val source.val[i.val], by simpa using target.small⟩,
    ⟨i.val + 1, hi⟩, rfl, ⟨List.length_set, fun p => ?_⟩, ?_⟩
  · simp only [List.getElem?_set]
    repeat' split
    all_goals first | omega | rfl | skip
    subst_vars; simp [in_s]
  · simp only [rust_copy.copy_loop1.body, if_pos (show i < count from h), Slice.index_usize,
      List.getElem?_eq_getElem in_s, bind_ok, Slice.update, if_pos in_t, add_ok hi]

theorem bytes_run (n : Nat) {target : Slice U8} {i : Usize}
    (hs : source.val.length = count.val) (ht : target.val.length = count.val)
    (hn : i.val + n = count.val) :
    ∃ target' : Slice U8, Filled source.val target.val target'.val i.val count.val ∧
      Runs (fun x => rust_copy.copy_loop1.body count source x.1 x.2) (target, i) n target' := by
  induction n generalizing target i with
  | zero =>
    refine ⟨target, (show i.val = count.val from hn) ▸ .none .., .stop ?_⟩
    simp only [rust_copy.copy_loop1.body,
      if_neg (show ¬ i < count from fun h => by have : i.val < count.val := h; omega)]
  | succ n ih =>
    obtain ⟨t1, i1, e1, f1, r1⟩ := bytes_round hs ht (i := i) (by omega)
    obtain ⟨t2, f2, r2⟩ := ih (target := t1) (i := i1) (f1.1.trans ht) (by omega)
    rw [e1] at f2
    exact ⟨t2, f1.trans (by omega) (by omega) f2, .again r1 r2⟩

/-- Both loops together: they fill the target, in `count / 8` rounds and then `count % 8`. -/
theorem loops_run (target : Slice U8) (hs : source.val.length = count.val)
    (ht : target.val.length = count.val) :
    ∃ (t1 t2 : Slice U8) (i : Usize), t2.val = source.val ∧
      Runs (fun x => rust_copy.copy_loop0.body count source x.1 x.2) (target, 0#usize)
        (count.val / 8) (t1, i) ∧
      Runs (fun x => rust_copy.copy_loop1.body count source x.1 x.2) (t1, i)
        (count.val % 8) t2 := by
  have e0 : (0#usize).val = 0 := rfl
  obtain ⟨t1, i, e1, f1, r1⟩ :=
    words_run (count.val / 8) (i := 0#usize) hs ht (by omega) (by omega)
  obtain ⟨t2, f2, r2⟩ := bytes_run (count.val % 8) (target := t1) (i := i) hs (f1.1.trans ht)
    (by omega)
  rw [e1] at f2
  have f := f1.trans (by omega) (by omega) f2
  refine ⟨t1, t2, i, List.ext_getElem? fun p => ?_, r1, r2⟩
  rw [f.2]
  split
  · rfl
  · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]

/-! ## The whole copy -/

/-- What the caller asked for is inside both slices. -/
def Fits (input output : Slice U8) (i o count : Usize) : Prop :=
  i.val + count.val ≤ input.val.length ∧ o.val + count.val ≤ output.val.length

/-- **Exact, in bounds and framed.** If the bytes are there and fit, the copy ends and does not
panic. Each byte of the output is then the one that belongs there, or what it was. Since an
access outside a slice panics, every access was inside. -/
theorem copy_fits (input output : Slice U8) (i o count : Usize) (h : Fits input output i o count) :
    ∃ after : Slice U8, rust_copy.copy input output i o count = ok (true, after) ∧
      after.val.length = output.val.length ∧
      ∀ p, after.val[p]? = if o.val ≤ p ∧ p < o.val + count.val then
        input.val[i.val + (p - o.val)]? else output.val[p]? := by
  obtain ⟨hi, ho⟩ := h
  have hi' : i.val ≤ input.val.length := by omega
  have ho' : o.val ≤ output.val.length := by omega
  have li := part_length input (a := i.val) (Nat.le_refl _)
  have lo := part_length output (a := o.val) (Nat.le_refl _)
  have hc : count.val ≤ (core.slice.index.part input i.val input.val.length).val.length := by omega
  have hc' : count.val ≤ (core.slice.index.part output o.val output.val.length).val.length := by
    omega
  have ls := part_length _ (a := 0) hc
  have lt := part_length _ (a := 0) hc'
  obtain ⟨t1, t2, k, e, r1, r2⟩ := loops_run (count := count) (source := core.slice.index.part
    (core.slice.index.part input i.val input.val.length) 0 count.val) (core.slice.index.part
    (core.slice.index.part output o.val output.val.length) 0 count.val) (by omega) (by omega)
  have len : t2.val.length = count.val := by rw [e]; omega
  refine ⟨core.slice.index.putBack output o.val (core.slice.index.putBack
    (core.slice.index.part output o.val output.val.length) 0 t2), ?_, putBack_length .., fun p => ?_⟩
  · have c1 : ¬ i > input.len := fun h => by have : input.val.length < i.val := h; omega
    have c2 : ¬ count > ⟨input.len.val - i.val, Nat.lt_of_le_of_lt (Nat.sub_le _ _) input.small⟩ :=
      fun h => by have : input.val.length - i.val < count.val := h; omega
    have c3 : ¬ o > output.len := fun h => by have : output.val.length < o.val := h; omega
    have c4 : ¬ count > ⟨output.len.val - o.val, Nat.lt_of_le_of_lt (Nat.sub_le _ _) output.small⟩ :=
      fun h => by have : output.val.length - o.val < count.val := h; omega
    simp only [rust_copy.copy, if_neg c1, if_neg c2, if_neg c3, if_neg c4, bind_ok,
      sub_ok (show i.val ≤ input.len.val from hi'), sub_ok (show o.val ≤ output.len.val from ho'),
      core.slice.index.Slice.index_mut, core.slice.index.Slice.index,
      core.slice.index.SliceIndexRangeFromUsizeSlice,
      core.slice.index.SliceIndexRangeToUsizeSlice, if_pos hi', if_pos ho', if_pos hc, if_pos hc',
      rust_copy.copy_loop0, rust_copy.copy_loop1, r1.loop, r2.loop]
  · rw [putBack_at _ _ (by rw [putBack_length]; omega), putBack_length, putBack_at _ _ (by omega),
      len, e, part_at, part_at, part_at]
    repeat' split
    all_goals first | rfl | omega | (congr 1; omega)

/-- **Refusal.** Otherwise it says so and changes nothing. It does not panic either. -/
theorem copy_refuses (input output : Slice U8) (i o count : Usize)
    (h : ¬ Fits input output i o count) :
    rust_copy.copy input output i o count = ok (false, output) := by
  unfold rust_copy.copy
  simp only []
  split
  · rfl
  · next c1 =>
    have c1 : i.val ≤ input.len.val := Nat.le_of_not_lt c1
    rw [sub_ok c1, bind_ok]
    split
    · rfl
    · next c2 =>
      have c2 : count.val ≤ input.len.val - i.val := Nat.le_of_not_lt c2
      split
      · rfl
      · next c3 =>
        have c3 : o.val ≤ output.len.val := Nat.le_of_not_lt c3
        rw [sub_ok c3, bind_ok]
        split
        · rfl
        · next c4 =>
          have c4 : count.val ≤ output.len.val - o.val := Nat.le_of_not_lt c4
          refine absurd ⟨?_, ?_⟩ h
          · show i.val + count.val ≤ input.len.val; omega
          · show o.val + count.val ≤ output.len.val; omega

/-! ## What the proofs rest on -/

/-- info: 'copy_fits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms copy_fits
/-- info: 'copy_refuses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms copy_refuses
/-- info: 'loops_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms loops_run
