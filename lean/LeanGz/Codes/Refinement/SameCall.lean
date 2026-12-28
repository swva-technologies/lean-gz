-- SPDX-License-Identifier: MIT
import LeanGz.Codes.Impl
import LeanGz.Memory.Refinement

/-!
# Building and reading the tables keeps what a call began with
-/

namespace LeanGz.Core

variable {n c w : UInt64} {α : Type} {b : Memory} {Q : α → Prop} {m : Mem n c w}

namespace Codes

variable {main aux p slots : UInt64}

theorem clear_from (hm : m.before = b) (h : Room w main aux p slots) : (clear m h).before = b := by
  refine loop_from (Q := Began b) hm _ ?_ ?_ <;> unchanged

theorem tally_from (hm : m.before = b) (first count : UInt64) (h : Room w main aux p slots) (hf) :
    (tally first count m h hf).before = b := by
  refine loop_from (Q := Began b) hm _ ?_ ?_ <;> unchanged

theorem measure_from (hm : m.before = b) (h : Room w main aux p slots)
    {next : UInt64 → UInt64 → Mem n c w → α} (hq : ∀ x y m, m.before = b → Q (next x y m)) :
    Q (measure m h next) :=
  loop_from hm _ (by unchanged) fun _ x y _ m _ hm => hq x y m hm

theorem sort_from (hm : m.before = b) (first count : UInt64) (h : Room w main aux p slots) (hf) :
    (sort first count m h hf).before = b := by
  refine loop_from (Q := Began b) hm _ ?_ (by unchanged)
  intros; follow

theorem place_from (hm : m.before = b) (n' k stop : UInt64) (h : Room w main aux p slots) (hn) :
    (place n' k stop m h hn).before = b := by
  unfold place
  rw [Mem.withWork_eq]
  generalize hg : m.noteWork (aux + (16 + n')) _ = m'
  have hm' : m'.before = b := by rw [← hg]; unchanged
  refine loop_from (Q := Began b) hm' _ ?_ (by unchanged)
  intros; follow

theorem double_from (hm : m.before = b) (pairs : UInt64) (h : Room w main aux p slots) (hs) :
    (double pairs m h hs).before = b := by
  refine loop_from (Q := Began b) hm _ ?_ ?_ <;> unchanged

theorem fill_from (hm : m.before = b) (h : Room w main aux p slots) : (fill m h).before = b := by
  unfold fill
  dsimp only
  rw [Mem.withWork_eq]
  generalize hg : place 1 0 _ _ h _ = m'
  have hm' : m'.before = b := by
    rw [← hg]; exact place_from (m := ((m.setWork _ _ _).setWork _ _ _).noteWork _ _) (by unchanged) ..
  refine loop_from (Q := Began b) hm' _ ?_ (by unchanged)
  intro left i pairs k _ m h0 hi hm
  exact place_from (m := (double pairs m h _).noteWork _ _) (by back; exact double_from hm pairs h _) ..

theorem build_from (hm : m.before = b) (first count : UInt64) (h : Room w main aux p slots) (hf) :
    (build first count m h hf).before = b := by
  unfold build
  refine measure_from (Q := Began b) (tally_from (clear_from hm _) ..) h ?_
  intro value total m hm
  dsimp only
  split
  · unchanged
  · back; exact fill_from (sort_from hm ..) h

theorem readLong_from (hm : m.before = b) (bits : UInt64) (h : Room w main aux p slots) :
    (readLong bits m h).before = b := by
  refine loop_from (Q := Began b) hm _ ?_ (by unchanged)
  intros; follow

theorem read_from (hm : m.before = b) (mask bits : UInt64) (h : Room w main aux p slots) (hk)
    {next : UInt64 → Mem n c w → α} (hq : ∀ x m, m.before = b → Q (next x m)) :
    Q (read mask bits m h hk next) := by
  unfold read
  rw [Mem.withWork_eq]
  split
  · exact hq _ _ (by unchanged)
  · exact hq _ _ (by back; exact readLong_from (m := m.noteWork _ _) (by unchanged) bits h)

theorem buildBlock_from {m : Mem n c size} (hm : m.before = b) (count count' : UInt64)
    {next : UInt64 → Mem n c size → α} (hq : ∀ x m, m.before = b → Q (next x m)) :
    Q (buildBlock count count' m next) := by
  unfold buildBlock
  simp only [Mem.withWork_eq]
  repeat' split
  all_goals refine hq _ _ ?_
  all_goals first
    | unchanged
    | (back; exact build_from (m := m.noteWork _ _) (by unchanged) ..)
    | (back; exact build_from (m := (build _ _ (m.noteWork _ _) _ _).noteWork _ _)
        (by back; exact build_from (m := m.noteWork _ _) (by unchanged) ..) ..)

theorem buildLengths_from {m : Mem n c size} (hm : m.before = b)
    {next : UInt64 → Mem n c size → α} (hq : ∀ x m, m.before = b → Q (next x m)) :
    Q (buildLengths m next) := by
  unfold buildLengths
  rw [Mem.withWork_eq]
  split <;> exact hq _ _ (by back; exact build_from hm ..)

end Codes

end LeanGz.Core
