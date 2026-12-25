-- SPDX-License-Identifier: MIT
import LeanGz.Core.Inflate
import LeanGz.Refinement.Memory

/-!
# A call keeps what it knows of the memory before it

A `Mem` records what memory held when the call began. No function changes that record, whatever the
work area holds. `call_before` says so of a call. It is what makes the promise that every change was
stored to speak of the call as a whole, and it holds even where a caller hands over a work area that no
call left.
-/

namespace LeanGz.Core

variable {n c w : UInt64} {α : Type} {b : Memory} {Q : α → Prop} {m : Mem n c w}

/-- The call that left this memory began with `b`. -/
abbrev Began (b : Memory) (m : Mem n c w) : Prop := m.before = b

/-- What a round leaves began as `b`, or its result is good. -/
def Round.From {known : Known} {left : UInt64} (b : Memory) (Q : α → Prop) :
    Round n c w known α left → Prop
  | .again _ _ _ _ m _ => m.before = b
  | .stop result => Q result

theorem loop_from {known : Known}
    {round : (left a b d e : UInt64) → Mem n c w → left ≠ 0 → known left a b d e →
      Round n c w known α (left - 1)}
    {done : (a b d e : UInt64) → Mem n c w → known 0 a b d e → α} {left x y d e : UInt64}
    (hm : m.before = b) (h : known left x y d e)
    (step : ∀ left x y d e m h0 h, m.before = b → (round left x y d e m h0 h).From b Q)
    (out : ∀ x y d e m h, m.before = b → Q (done x y d e m h)) :
    Q (loop known left x y d e m h round done) := by
  refine loop_rule (fun _ _ _ _ _ m => m.before = b) Q ?_ out h hm
  intro left x y d e m h0 h hm
  have := step left x y d e m.tick h0 h hm
  revert this
  generalize round left x y d e m.tick h0 h = r
  cases r <;> exact id

theorem before_noteOutput (m : Mem n c w) (i k : UInt64) (h) : (m.noteOutput i k h).before = m.before :=
  rfl

/-- Follows a function to its ends. -/
macro "follow" : tactic => `(tactic| (
  try simp only [Mem.withWork_eq, Mem.withByte, Mem.withWord, Mem.withOutputByte, Mem.withOutputWord]
  repeat' first
    | assumption
    | split
    | (intros; assumption)))

theorem copyWords_from (hm : m.before = b) (t : Input n) (out : Output c) (count i o : UInt64) (h) :
    (copyWords t out count i o m h).before = b := by
  refine loop_from (Q := Began b) hm h ?_ ?_ <;> intros <;> assumption

theorem copyBytes_from (hm : m.before = b) (t : Input n) (out : Output c) (count i o : UInt64) (h) :
    (copyBytes t out count i o m h).before = b := by
  refine loop_from (Q := Began b) hm h ?_ ?_ <;> intros <;> assumption

theorem copyInput_from (hm : m.before = b) (t : Input n) (out : Output c) (count i o : UInt64) (h) :
    (copyInput t out count i o m h).before = b :=
  copyBytes_from (copyWords_from hm ..) ..

theorem copyFew_from (hm : m.before = b) (out : Output c) (o distance count : UInt64) (hd h0 hc) :
    (copyFew out o distance count m hd h0 hc).before = b := by
  unfold copyFew; follow

theorem copyFar_from (hm : m.before = b) (out : Output c) (o distance count : UInt64) (hd hc) :
    (copyFar out o distance count m hd hc).before = b := by
  unfold copyFar
  split
  · dsimp only
    split
    · refine loop_from (Q := Began b) hm _ ?_ ?_ <;> intros <;> assumption
    · simp only [Mem.withOutputWord, Mem.before_putWord, before_noteOutput]
      refine loop_from (Q := Began b) hm _ ?_ ?_ <;> intros <;> assumption
  · split
    · exact hm
    · exact copyFew_from hm ..

theorem copyNear_from (hm : m.before = b) (out : Output c) (o distance count : UInt64) (hd hc) :
    (copyNear out o distance count m hd hc).before = b := by
  refine loop_from (Q := Began b) hm _ ?_ ?_ <;> intros <;> assumption

theorem copyBack_from (hm : m.before = b) (out : Output c) (o distance count : UInt64) (hd hc) :
    (copyBack out o distance count m hd hc).before = b := by
  unfold copyBack
  split
  · exact copyFar_from hm ..
  · dsimp only
    split
    · exact copyNear_from hm ..
    · exact copyFar_from (copyNear_from hm ..) ..

namespace Codes

variable {main aux p slots : UInt64}

theorem clear_from (hm : m.before = b) (h : Room w main aux p slots) : (clear m h).before = b := by
  refine loop_from (Q := Began b) hm _ ?_ ?_ <;> intros <;> assumption

theorem tally_from (hm : m.before = b) (first count : UInt64) (h : Room w main aux p slots) (hf) :
    (tally first count m h hf).before = b := by
  refine loop_from (Q := Began b) hm _ ?_ ?_ <;> intros <;> assumption

theorem measure_from (hm : m.before = b) (h : Room w main aux p slots)
    {next : UInt64 → UInt64 → Mem n c w → α} (hq : ∀ x y m, m.before = b → Q (next x y m)) :
    Q (measure m h next) :=
  loop_from hm _ (by intros; assumption) fun _ x y _ m _ hm => hq x y m hm

theorem sort_from (hm : m.before = b) (first count : UInt64) (h : Room w main aux p slots) (hf) :
    (sort first count m h hf).before = b := by
  refine loop_from (Q := Began b) hm _ ?_ (by intros; assumption)
  intros; follow

theorem place_from (hm : m.before = b) (n' k stop : UInt64) (h : Room w main aux p slots) (hn) :
    (place n' k stop m h hn).before = b := by
  unfold place
  rw [Mem.withWork_eq]
  generalize hg : m.noteWork (aux + (16 + n')) _ = m'
  have hm' : m'.before = b := by rw [← hg]; exact hm
  refine loop_from (Q := Began b) hm' _ ?_ (by intros; assumption)
  intros; follow

theorem double_from (hm : m.before = b) (pairs : UInt64) (h : Room w main aux p slots) (hs) :
    (double pairs m h hs).before = b := by
  refine loop_from (Q := Began b) hm _ ?_ ?_ <;> intros <;> assumption

theorem fill_from (hm : m.before = b) (h : Room w main aux p slots) : (fill m h).before = b := by
  unfold fill
  dsimp only
  rw [Mem.withWork_eq]
  generalize hg : place 1 0 _ _ h _ = m'
  have hm' : m'.before = b := by
    rw [← hg]; exact place_from (m := ((m.setWork _ _ _).setWork _ _ _).noteWork _ _) hm ..
  refine loop_from (Q := Began b) hm' _ ?_ (by intros; assumption)
  intro left i pairs k _ m h0 hi hm
  exact place_from (m := (double pairs m h _).noteWork _ _) (double_from hm pairs h _) ..

theorem build_from (hm : m.before = b) (first count : UInt64) (h : Room w main aux p slots) (hf) :
    (build first count m h hf).before = b := by
  unfold build
  refine measure_from (Q := Began b) (tally_from (clear_from hm _) ..) h ?_
  intro value total m hm
  dsimp only
  split
  · exact hm
  · exact fill_from (sort_from hm ..) h

theorem readLong_from (hm : m.before = b) (bits : UInt64) (h : Room w main aux p slots) :
    (readLong bits m h).before = b := by
  refine loop_from (Q := Began b) hm _ ?_ (by intros; assumption)
  intros; follow

theorem read_from (hm : m.before = b) (mask bits : UInt64) (h : Room w main aux p slots) (hk)
    {next : UInt64 → Mem n c w → α} (hq : ∀ x m, m.before = b → Q (next x m)) :
    Q (read mask bits m h hk next) := by
  unfold read
  rw [Mem.withWork_eq]
  split
  · exact hq _ _ hm
  · exact hq _ _ (readLong_from (m := m.noteWork _ _) hm bits h)

theorem buildBlock_from {m : Mem n c size} (hm : m.before = b) (count count' : UInt64)
    {next : UInt64 → Mem n c size → α} (hq : ∀ x m, m.before = b → Q (next x m)) :
    Q (buildBlock count count' m next) := by
  unfold buildBlock
  simp only [Mem.withWork_eq]
  repeat' split
  all_goals refine hq _ _ ?_
  all_goals first
    | exact hm
    | exact build_from (m := m.noteWork _ _) hm ..
    | exact build_from (m := (build _ _ (m.noteWork _ _) _ _).noteWork _ _)
        (build_from (m := m.noteWork _ _) hm ..) ..

theorem buildLengths_from {m : Mem n c size} (hm : m.before = b)
    {next : UInt64 → Mem n c size → α} (hq : ∀ x m, m.before = b → Q (next x m)) :
    Q (buildLengths m next) := by
  unfold buildLengths
  rw [Mem.withWork_eq]
  split <;> exact hq _ _ (build_from hm ..)

end Codes

namespace Inflate

open LeanGz.Core.Codes (size)

variable {m : Mem n c size}

theorem before_answer (m : Mem n c size) (status : UInt64) : (answer m status).before = m.before := rfl

theorem before_keep (m : Mem n c size) (i buf count o mode left distance : UInt64) :
    (keep m i buf count o mode left distance).before = m.before := rfl

theorem from_stop {known : Known} {left : UInt64} (m : Mem n c size) :
    (Round.stop m : Round n c size known (Mem n c size) left).From b (Began b) = (m.before = b) := rfl

theorem from_again {known : Known} {left x y d e : UInt64} (m : Mem n c size) (h : known left x y d e) :
    (Round.again x y d e m h : Round n c size known (Mem n c size) left).From b (Began b) =
      (m.before = b) := rfl

/-- Ends each branch of a function. -/
macro "ends" : tactic => `(tactic| (
  repeat' split
  all_goals try simp only [from_stop, from_again, before_answer, before_keep, Mem.before_putByte]))

theorem refillWord_from (hm : m.before = b) (t : Input n) (i buf count : UInt64) (h)
    {next : (i buf count : UInt64) → Mem n c size → α}
    (hq : ∀ i buf count m, m.before = b → Q (next i buf count m)) :
    Q (refillWord t i buf count m h next) := hq _ _ _ _ hm

theorem refillEnd_from (hm : m.before = b) (i buf count : UInt64)
    {next : (i buf count : UInt64) → Mem n c size → α}
    (hq : ∀ i buf count m, m.before = b → Q (next i buf count m)) :
    Q (refillEnd i buf count m next) := hq _ _ _ _ hm

theorem refill_from (hm : m.before = b) (t : Input n) (i buf count : UInt64)
    {next : (i buf count : UInt64) → Mem n c size → α}
    (hq : ∀ i buf count m, m.before = b → Q (next i buf count m)) :
    Q (refill t i buf count m next) := by
  unfold refill
  split
  · exact refillWord_from hm _ _ _ _ _ hq
  · exact refillEnd_from hm _ _ _ hq

theorem store_from (hm : m.before = b) (first count : UInt64) (value : UInt64 → UInt64) (h) :
    (store first count value m h).before = b := by
  refine loop_from (Q := Began b) hm _ ?_ ?_ <;> intros <;> assumption

theorem readMatch_from (hm : m.before = b) (enough : Bool) (symbol buf count : UInt64)
    {fail : UInt64 → Mem n c size → α} {next : (length distance buf count : UInt64) → Mem n c size → α}
    (hf : ∀ x m, m.before = b → Q (fail x m))
    (hq : ∀ x y z u m, m.before = b → Q (next x y z u m)) :
    Q (readMatch enough symbol buf count m fail next) := by
  unfold readMatch
  split
  · rw [Mem.withWork_eq]
    dsimp only
    split
    · exact hf _ _ hm
    · refine Codes.read_from (m := m.noteWork _ _) hm _ _ _ _ fun entry m hm => ?_
      split
      · exact hf _ _ hm
      · split
        · exact hf _ _ hm
        · split
          · rw [Mem.withWork_eq]
            split
            · exact hf _ _ hm
            · exact hq _ _ _ _ _ hm
          · exact hf _ _ hm
  · exact hf _ _ hm

theorem item_from (hm : m.before = b) {left stop : UInt64} (enough : Bool) (out : Output c)
    (i buf count o : UInt64) (hc : stop.toNat ≤ c.toNat) (h : o.toNat ≤ stop.toNat) :
    (item (left := left) enough out i buf count o m hc h).From b (Began b) := by
  unfold item
  refine Codes.read_from (Q := Round.From b (Began b)) hm _ _ _ _ fun entry m hm => ?_
  dsimp only
  ends
  all_goals try exact hm
  refine readMatch_from (Q := Round.From b (Began b)) hm _ _ _ _ (fun _ _ hm => by
    rw [from_stop, before_answer]; exact hm) ?_
  intro length distance buf count m hm
  ends
  all_goals first
    | exact copyBack_from hm ..
    | exact hm

theorem symbols_from (hm : m.before = b) (t : Input n) (out : Output c) (stop i buf count o : UInt64)
    (hc h) : (symbols t out stop i buf count o m hc h).before = b := by
  unfold symbols
  refine loop_from (Q := Began b) hm _ ?_ (by intros; assumption)
  intro left i buf count o m _ h hm
  split
  · exact refillWord_from (Q := Round.From b (Began b)) hm _ _ _ _ _ fun _ _ _ _ hm =>
      item_from hm _ _ _ _ _ _ hc h
  · exact refillEnd_from (Q := Round.From b (Began b)) hm _ _ _ fun _ _ _ _ hm =>
      item_from hm _ _ _ _ _ _ hc h

attribute [local irreducible] symbols copyBack copyInput

theorem goOnCompressed_from (hm : m.before = b) (t : Input n) (out : Output c) (stop : UInt64) (hc) :
    (goOnCompressed t out stop m hc).before = b := by
  unfold goOnCompressed withBits
  simp only [Mem.withWork_eq]
  generalize hg : ((((((m.noteWork inputAt _).noteWork bufferAt _).noteWork countAt _).noteWork writtenAt _).noteWork
    leftAt _).noteWork distanceAt _) = m'
  have hm' : m'.before = b := by rw [← hg]; exact hm
  ends
  all_goals first
    | exact symbols_from hm' ..
    | exact symbols_from (copyBack_from hm' ..) ..
    | exact copyBack_from hm' ..
    | exact hm'

theorem goOnStored_from (hm : m.before = b) (t : Input n) (out : Output c) (stop : UInt64) (hc) :
    (goOnStored t out stop m hc).before = b := by
  unfold goOnStored
  simp only [Mem.withWork_eq]
  generalize hg : ((m.noteWork inputAt _).noteWork writtenAt _).noteWork leftAt _ = m'
  have hm' : m'.before = b := by rw [← hg]; exact hm
  ends
  all_goals first
    | exact copyInput_from hm' ..
    | exact hm'

theorem headerStored_from (hm : m.before = b) (i buf count o : UInt64) :
    (headerStored i buf count o m).before = b := by
  unfold headerStored
  dsimp only
  ends
  all_goals exact hm

theorem started_from (hm : m.before = b) (good fixed : UInt64) : (started good fixed m).before = b := by
  unfold started
  split <;> exact hm

theorem headerFixed_from (hm : m.before = b) : (headerFixed m).before = b := by
  unfold headerFixed
  rw [Mem.withWork_eq]
  split
  · exact started_from (m := m.noteWork _ _) hm ..
  · exact Codes.buildBlock_from (Q := Began b) (store_from (m := m.noteWork _ _) hm ..) _ _
      fun _ _ hm => started_from hm ..

theorem readThrees_from (hm : m.before = b) (t : Input n) (wanted i buf count : UInt64) :
    (readThrees t wanted i buf count m).before = b := by
  refine loop_from (Q := Began b) hm _ ?_ (by intros; assumption)
  intro left i buf count k m _ _ hm
  refine refill_from (Q := Round.From b (Began b)) hm _ _ _ _ fun i buf count m hm => ?_
  split <;> exact hm

theorem lengthsItem_from (hm : m.before = b) {left total : UInt64} (i buf count k : UInt64) (ht) :
    (lengthsItem (left := left) (total := total) i buf count k m ht).From b (Began b) := by
  unfold lengthsItem
  split
  · exact hm
  · refine Codes.read_from (Q := Round.From b (Began b)) hm _ _ _ _ fun entry m hm => ?_
    unfold putLength
    dsimp only
    repeat' split
    all_goals first
      | exact hm
      | skip
    unfold putRepeat
    split
    · exact hm
    · dsimp only
      split
      · exact store_from (m := m.noteWork _ _) hm ..
      · exact store_from hm ..

theorem readLengths_from (hm : m.before = b) (t : Input n) (total : UInt64) (ht) :
    (readLengths t total m ht).before = b := by
  unfold readLengths withBits
  simp only [Mem.withWork_eq]
  generalize hg : ((m.noteWork inputAt _).noteWork bufferAt _).noteWork countAt _ = m'
  have hm' : m'.before = b := by rw [← hg]; exact hm
  refine loop_from (Q := Began b) hm' _ ?_ (by intros; assumption)
  intro left i buf count k m _ _ hm
  exact refill_from (Q := Round.From b (Began b)) hm _ _ _ _ fun i buf count m hm =>
    lengthsItem_from hm ..

theorem unlessAnswered_from (hm : m.before = b) {next : Mem n c size → Mem n c size}
    (hq : ∀ m : Mem n c size, m.before = b → (next m).before = b) :
    (unlessAnswered m next).before = b := by
  unfold unlessAnswered
  rw [Mem.withWork_eq]
  split
  · exact hq _ hm
  · exact hm

theorem headerDynamic_from (hm : m.before = b) (t : Input n) (i buf count : UInt64) :
    (headerDynamic t i buf count m).before = b := by
  unfold headerDynamic
  split
  · exact hm
  · dsimp only
    split
    · exact hm
    · refine unlessAnswered_from (readThrees_from (store_from hm ..) ..) fun m hm => ?_
      refine Codes.buildLengths_from (Q := Began b) hm fun good m hm => ?_
      split
      · exact hm
      · refine unlessAnswered_from (readLengths_from hm ..) fun m hm => ?_
        exact Codes.buildBlock_from (Q := Began b) hm _ _ fun _ _ hm => started_from hm ..

theorem header_from (hm : m.before = b) (t : Input n) : (header t m).before = b := by
  unfold header withBits
  simp only [Mem.withWork_eq]
  refine refill_from (Q := Began b)
    (m := (((m.noteWork _ _).noteWork _ _).noteWork _ _).noteWork _ _) hm _ _ _ _
    fun i buf count m hm => ?_
  split
  · exact hm
  · split
    · exact headerStored_from (m := m.setWork _ _ _) hm ..
    · split
      · exact headerFixed_from (m := keepBits (m.setWork _ _ _) _ _ _) hm
      · split
        · exact refill_from (Q := Began b) (m := m.setWork _ _ _) hm _ _ _ _ fun i buf count m hm =>
            headerDynamic_from hm ..
        · exact hm

theorem round_from (hm : m.before = b) {left stop : UInt64} (t : Input n) (out : Output c) (hc) :
    (round (rounds := left) (stop := stop) t out m hc).From b (Began b) := by
  unfold round nextBlock
  simp only [Mem.withWork_eq]
  generalize hg : (if m.now.work (modeAt : UInt64).toNat = 0 then m.noteWork modeAt _
    else if m.now.work (modeAt : UInt64).toNat = 1 then goOnCompressed t out stop (m.noteWork modeAt _) hc
    else goOnStored t out stop (m.noteWork modeAt _) hc) = m'
  have hm' : m'.before = b := by
    rw [← hg]
    split
    · exact hm
    · split
      · exact goOnCompressed_from (m := m.noteWork _ _) hm ..
      · exact goOnStored_from (m := m.noteWork _ _) hm ..
  split
  · exact hm'
  · split
    · exact hm'
    · have := header_from (m := (m'.noteWork statusAt (by decide)).noteWork lastAt (by decide)) hm' t
      split <;> exact this

theorem run_from (hm : m.before = b) (t : Input n) (out : Output c) (stop : UInt64) (hc) :
    (run t out stop m hc).before = b := by
  unfold run
  generalize hg : answer m going = m'
  have hm' : m'.before = b := by rw [← hg]; exact hm
  refine loop_from (Q := Began b) hm' _ ?_ (by intros; assumption)
  intro left _ _ _ _ m _ _ hm
  exact round_from hm ..

theorem keepTail_from (hm : m.before = b) (t : Input n) (last : UInt64) (hl) :
    (keepTail t last m hl).before = b := by
  refine loop_from (Q := Began b) hm _ ?_ ?_ <;> intros <;> assumption

attribute [local irreducible] store keepTail

theorem prepare_from (hm : m.before = b) (t : Input n) : (prepare t m).before = b := by
  unfold prepare
  dsimp only
  simp only [Mem.before_setWork, before_keep]
  exact store_from (store_from (keepTail_from hm ..) ..) ..

theorem decode_before (first limit : UInt64) (t : Input n) (out : Output c) (m : Mem n c size) :
    (decode first limit t out m).before = m.before := by
  unfold decode
  dsimp only
  rw [Mem.withWork_eq]
  generalize hg : (if first ≠ 0 then prepare t m else m) = m'
  have hm' : m'.before = m.before := by
    rw [← hg]
    split
    · exact prepare_from rfl t
    · rfl
  split
  · exact run_from (m := m'.noteWork _ _) hm' ..
  · exact hm'

theorem call_before (n c first limit : UInt64) (t : Input n) (out : Output c) (m : Mem n c size) :
    (call n c first limit t out m).before = m.before := decode_before ..

end LeanGz.Core.Inflate
