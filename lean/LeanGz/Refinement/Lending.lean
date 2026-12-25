-- SPDX-License-Identifier: MIT
import LeanGz.Refinement.CodesBuild

/-!
# What lending memory to another core does

The other core runs on memory like that of a call of its own (`given`). These theorems carry what is
known of it over to the memory that it was lent from.
-/

namespace LeanGz

namespace Backed

variable {first o o' : Nat} {log log' : List Access}

/-- One list after another. -/
theorem append (h : Backed first o log) (h' : Backed o o' log') :
    Backed first o' (log' ++ log) where
  loads later a earlier e hr hs p hp := by
    rcases List.append_eq_append_iff.mp e with ⟨l, rfl, h2⟩ | ⟨l, h1, h2⟩
    · exact h.loads l a earlier h2 hr hs p hp
    · cases l with
      | nil => exact h.loads [] a earlier (by simpa using h2.symm) hr hs p hp
      | cons b l =>
        simp only [List.cons_append, List.cons.injEq] at h2
        obtain ⟨rfl, rfl⟩ := h2
        rcases h'.loads later a l h1 hr hs p hp with h3 | h3
        · by_cases h4 : p < first
          · exact .inl h4
          · exact .inr ((h.stores p (by omega) h3).imp fun _ ⟨hw, h⟩ =>
              ⟨List.mem_append_right _ hw, h⟩)
        · exact .inr (h3.imp fun _ ⟨hw, h⟩ => ⟨List.mem_append_left _ hw, h⟩)
  stores p h1 h2 := by
    by_cases h3 : p < o
    · exact (h.stores p h1 h3).imp fun _ ⟨hw, h⟩ => ⟨List.mem_append_right _ hw, h⟩
    · exact (h'.stores p (by omega) h2).imp fun _ ⟨hw, h⟩ => ⟨List.mem_append_left _ hw, h⟩

/-- Accesses that fall elsewhere in the input and the work area. -/
theorem placed (h : Backed first o log) (start base : Nat) :
    Backed first o (log.map (·.placed .input start base)) := by
  have out : ∀ a : Access, (a.placed .input start base).region = .output →
      a.region = .output ∧ a.placed .input start base = a := fun a h => by
    obtain ⟨region, store, first, length⟩ := a
    cases region
    · cases h
    · exact ⟨rfl, rfl⟩
    · cases h
  have back : ∀ a : Access, a.region = .output → a.placed .input start base = a := fun a h => by
    obtain ⟨region, store, first, length⟩ := a
    cases h; rfl
  constructor
  · intro later a earlier e hr hs p hp
    obtain ⟨l1, l2, rfl, rfl, h2⟩ := List.map_eq_append_iff.mp e
    obtain ⟨b, l3, rfl, rfl, rfl⟩ := List.map_eq_cons_iff.mp h2
    obtain ⟨hb, eb⟩ := out b hr
    rw [eb] at hs hp
    exact (h.loads l1 b l3 rfl hb hs p hp).imp id fun ⟨w, hw, h1, h2⟩ =>
      ⟨w, List.mem_map.mpr ⟨w, hw, back w h1⟩, h1, h2⟩
  · intro p h1 h2
    obtain ⟨w, hw, h3, h4⟩ := h.stores p h1 h2
    exact ⟨w, List.mem_map.mpr ⟨w, hw, back w h3⟩, h3, h4⟩

/-- Accesses of a core that got no output. Its input was input, or bytes of the output that are
there. -/
theorem read (h : Backed first o log) {n w start base : Nat} {source : Region}
    (hs : source = .input ∨ source = .output ∧ start + n ≤ o) {log' : List Access}
    (inside : ∀ a ∈ log', a.Inside n 0 w) :
    Backed first o (log'.map (·.placed source start base) ++ log) := by
  induction log' with
  | nil => exact h
  | cons a l ih =>
    have ih := ih fun b hb => inside b (.tail _ hb)
    have ha := inside a (.head _)
    obtain ⟨region, store, first, length⟩ := a
    cases region <;> cases store <;> simp only [Access.Inside] at ha
    · rcases hs with rfl | ⟨rfl, hs⟩
      · exact ih.other _ (by simp [Access.placed])
      · exact ih.load (start + first) length (by omega)
    · exact ih.load first length (by omega)
    · exact ih.store first length (by omega) (by omega)
    · exact ih.other _ (by simp [Access.placed])
    · exact ih.other _ (by simp [Access.placed])

end Backed

namespace Core.Mem

variable {n c w n' c' w' : UInt64}

/-- The part of the input that another core gets. -/
def inputFrom (t : Input n) (start size : UInt64) (h : start.toNat + size.toNat ≤ n.toNat) :
    Input size :=
  ⟨(t.bytes.drop start.toNat).take size.toNat, by
    rw [List.length_take, List.length_drop, t.sized]; omega⟩

/-- The same from the output region. -/
def outputFrom (m : Mem n c w) (start size : UInt64) : Input size :=
  ⟨(List.range size.toNat).map fun k => m.now.output (start.toNat + k), by simp⟩

/-- What another core finds in its memory. -/
def seen (m : Mem n c w) (base : UInt64) : Memory :=
  ⟨m.now.output, fun j => m.now.work (base.toNat + j)⟩

theorem lendInput_eq (m : Mem n c w) (t : Input n) (start size c' base w' : UInt64) (hn hc hw)
    (run : Input size → Mem size c' w' → Mem size c' w') :
    m.lendInput t start size c' base w' hn hc hw run =
      m.returned .input start.toNat base.toNat
        (run (inputFrom t start size hn) (given size c' w' (m.seen base))) (.inl ⟨rfl, hn⟩) hc hw := rfl

theorem askInput_eq {α : Type} (m : Mem n c w) (t : Input n) (start size base w' : UInt64) (hn hw)
    (run : Input size → Mem size 0 w' → Reply size 0 w') (next : UInt64 → Mem n c w → α) :
    m.askInput t start size base w' hn hw run next =
      let r := run (inputFrom t start size hn) (given size 0 w' (m.seen base))
      next r.value (m.returned .input start.toNat base.toNat r.mem (.inl ⟨rfl, hn⟩)
        (Nat.zero_le _) hw) := rfl

theorem askOutput_eq {α : Type} (m : Mem n c w) (o : Output c) (start size base w' : UInt64) (hn hw)
    (run : Input size → Mem size 0 w' → Reply size 0 w') (next : UInt64 → Mem n c w → α) :
    m.askOutput o start size base w' hn hw run next =
      let r := run (m.outputFrom start size) (given size 0 w' (m.seen base))
      next r.value (m.returned .output start.toNat base.toNat r.mem (.inr ⟨rfl, hn⟩)
        (Nat.zero_le _) hw) := rfl

section
variable (m : Mem n c w) (source : Region) (start : Nat) {base : Nat} (r : Mem n' c' w') (hs hc hw)

theorem rounds_returned :
    (m.returned source start base r hs hc hw).rounds = m.rounds + r.rounds := rfl

theorem before_returned : (m.returned source start base r hs hc hw).before = m.before := rfl

theorem log_returned : (m.returned source start base r hs hc hw).log =
    r.log.map (·.placed source start base) ++ m.log := rfl

/-- The words that were not lent. -/
theorem work_returned_other {j : Nat} (hj : j < base ∨ base + w'.toNat ≤ j) :
    (m.returned source start base r hs hc hw).now.work j = m.now.work j := by
  refine ite_eq_right ?_
  rintro ⟨h1, ⟨region, store, first, length⟩, ha, rfl, _, p, ⟨h2, h3⟩, h4⟩
  have := r.inside _ ha
  simp only [Access.Inside] at this h2 h3
  omega

/-- The words that were. -/
theorem work_returned {b : UInt64} (hb : r.before = m.seen b) (e : b.toNat = base) (j : Nat) :
    (m.returned source start base r hs hc hw).now.work (base + j) = r.now.work j := by
  subst e
  simp only [returned]
  split
  · rw [show b.toNat + j - b.toNat = j by omega]
  · next h =>
    refine Classical.byContradiction fun hne => h ⟨Nat.le_add_right _ _, ?_⟩
    rw [show b.toNat + j - b.toNat = j by omega]
    refine r.honest.2 j fun h => hne ?_
    rw [h, hb]; rfl

/-- All of them, if the core changed nothing. -/
theorem work_returned_same {b : UInt64} {hw : b.toNat + w'.toNat ≤ w.toNat} (same : r.now = m.seen b)
    (j : Nat) : (m.returned source start b.toNat r hs hc hw).now.work j = m.now.work j := by
  simp only [returned]
  split
  · next h => rw [same]; show m.now.work (b.toNat + (j - b.toNat)) = _; rw [Nat.add_sub_cancel' h.1]
  · rfl

/-- The output. -/
theorem output_returned {b : UInt64} (hb : r.before = m.seen b) :
    (m.returned source start base r hs hc hw).now.output = r.now.output := by
  funext p
  simp only [returned]
  split
  · rfl
  · next h =>
    refine Classical.byContradiction fun hne => h (r.honest.1 p fun h => hne ?_)
    rw [h, hb]; rfl

/-- The output, if it was not lent. -/
theorem output_returned_none (h0 : c'.toNat = 0) :
    (m.returned source start base r hs hc hw).now.output = m.now.output := by
  funext p
  refine ite_eq_right ?_
  rintro ⟨⟨region, store, first, length⟩, ha, rfl, _, h2, h3⟩
  have := r.inside _ ha
  simp only [Access.Inside] at this h2 h3
  omega

end

/-- **Another core on part of the input,** without any output. -/
theorem returned_step (m : Mem n c w) (start : Nat) {base : Nat} (r : Mem n' 0 w') (hs hc hw) :
    Codes.Step m (m.returned .input start base r hs hc hw) r.rounds
      (fun j => base ≤ j ∧ j < base + w'.toNat) where
  rounds := rfl
  before := rfl
  output := output_returned_none _ _ _ _ _ _ _ rfl
  same j hj := work_returned_other _ _ _ _ _ _ _ (by omega)
  backed _ _ h := h.read (.inl rfl) r.inside

/-- The same if it changed nothing. -/
theorem returned_asked (m : Mem n c w) (start : Nat) {base : UInt64} (r : Mem n' 0 w') (hs hc hw)
    (same : r.now = m.seen base) (s : Nat → Prop) :
    Codes.Step m (m.returned .input start base.toNat r hs hc hw) r.rounds s :=
  { returned_step m start r hs hc hw with same := fun j _ => work_returned_same m _ _ r hs hc same j }

end Core.Mem

end LeanGz
