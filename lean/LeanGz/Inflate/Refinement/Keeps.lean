-- SPDX-License-Identifier: MIT
import LeanGz.Decoder.Refinement
import LeanGz.Inflate.Refinement.Rounds
import LeanGz.Inflate.Refinement.SameCall

/-!
# The DEFLATE decoder does what its specification says

`inflate_keeps` at the end: the core that runs keeps every promise of `Inflate.Promise`.
-/

namespace LeanGz.Core.Inflate

open LeanGz.Core.Codes (size Step)

variable {n c : UInt64}

/-- What the specification makes of an input. -/
noncomputable abbrev wholeOf (capacity : Nat) (input : List UInt8) : Decoded := readBlocks capacity (bitsOf input) #[]

/-- What memory holds between two calls. -/
def state : State := fun input capacity used written memory =>
  ∃ out rest, out.size = written ∧ written ≤ capacity ∧
    (∀ p, p < out.size → memory.output p = out.getD p 0) ∧
    Between input capacity (wholeOf capacity input) memory.work out rest ∧
    used = (8 * input.length - rest.length) / 8

/-- It is only about the output so far, and about the words that are the decoder's. -/
theorem state_congr {input : List UInt8} {capacity used written : Nat} {memory memory' : Memory}
    (h : state input capacity used written memory)
    (output : ∀ p, p < written → memory'.output p = memory.output p)
    (work : ∀ j, j < 3120 → memory'.work j = memory.work j) :
    state input capacity used written memory' := by
  obtain ⟨out, rest, rfl, room, bytes, ⟨lasting, d, hat, whole⟩, hused⟩ := h
  refine ⟨out, rest, rfl, room, fun p hp => (output p hp).trans (bytes p hp),
    ⟨lasting.congr_below fun j hj _ => work j hj, d, ?_, by rw [work _ (by omega)]; exact whole⟩, hused⟩
  obtain ⟨i, buf, count, o, mode, left, distance, hk, ho, hb, hpart⟩ := hat
  refine ⟨i, buf, count, o, mode, left, distance, hk.congr fun j _ _ => work j (by omega), ho, hb, ?_⟩
  rcases hpart with h | ⟨h1, h2, h3, codes, h4, h5⟩ | h
  · exact .inl h
  · exact .inr (.inl ⟨h1, h2, h3, codes, h4.congr fun j _ _ _ => work j (by omega), h5⟩)
  · exact .inr (.inr h)

theorem Between.length {input : List UInt8} {capacity : Nat} {whole : Decoded} {work : Nat → UInt64}
    {out : Array UInt8} {rest : Bits} (h : Between input capacity whole work out rest) :
    rest.length ≤ 8 * input.length ∧ (work 3106).toNat = out.size := by
  obtain ⟨_, d, ⟨i, buf, count, o, mode, left, distance, hk, ho, hb, _⟩, _⟩ := h
  have := hb.length
  have := hb.within
  exact ⟨by omega, by rw [hk.o]; exact ho⟩

theorem Between.extends_ {input : List UInt8} {capacity : Nat} {whole : Decoded}
    {work : Nat → UInt64} {out : Array UInt8} {rest : Bits}
    (h : Between input capacity whole work out rest) : Extends out whole.1 := by
  obtain ⟨_, d, ⟨i, buf, count, o, mode, left, distance, _, _, _, hpart⟩, hwhole⟩ := h
  rw [hwhole]
  refine Extends.trans ?_ (afterBlock_extends _ _ _)
  rcases hpart with ⟨_, _, _, rfl⟩ | ⟨_, _, _, codes, _, rfl⟩ | ⟨_, _, _, _, rfl⟩
  · exact .refl _
  · exact (Extends.copyMatch _ _ _).trans (readItems_extends _ _ _ _)
  · exact .append _ _

/-- What is out between two calls is never more than what comes out in all. -/
theorem state_written {input : List UInt8} {capacity used written : Nat} {memory : Memory}
    (h : state input capacity used written memory) :
    written ≤ (inflate capacity input).bytes.size := by
  obtain ⟨out, rest, rfl, _, _, between, _⟩ := h
  exact between.extends_.1

/-- The part of a call that is the same for the first one and the others. -/
theorem goes_on (t : Input n) (hs : n.toNat < 2 ^ 63) (hs' : c.toNat < 2 ^ 63) (output : Output c)
    (limit : UInt64) {old : Nat → UInt8} {m : Mem n c size} {out : Array UInt8} {rest : Bits}
    (hold : Holds old out.size m out) (room : out.size ≤ c.toNat)
    (between : Between t.bytes c.toNat (wholeOf c.toNat t.bytes) m.now.work out rest)
    (paid : m.rounds + owed m.now.work ≤ 2592) :
    Ended t.bytes old out.size (wholeOf c.toNat t.bytes) (out.size + min limit.toNat (c.toNat - out.size))
      (2 * out.size) (128 * rest.length + 2592) rest.length
      (m.withWork writtenAt (by decide) fun o m =>
        if h : o ≤ c then
          run t output (o + if limit < c - o then limit else c - o) m (stop_le h)
        else answer m 2) := by
  have ho := between.length.2
  rw [Mem.withWork_eq]
  generalize hw : m.now.work (writtenAt : UInt64).toNat = o
  replace hw : m.now.work 3106 = o := hw
  rw [hw] at ho
  have s1 : Step m (m.noteWork writtenAt (by decide)) 0 (fun _ => False) := Step.refl.note _ _
  have n1 : (m.noteWork writtenAt (by decide)).now = m.now := by plain
  generalize m.noteWork writtenAt _ = m1 at s1 n1 ⊢
  have r1 := s1.rounds
  have hold := hold.step s1
  rw [← n1] at between paid
  have hle : o ≤ c := UInt64.le_iff_toNat_le.mpr (by omega)
  rw [dite_eq_left hle]
  have ec := sub_toNat (x := c) (y := o) (by omega)
  have e : (o + if limit < c - o then limit else c - o).toNat =
      out.size + min limit.toNat (c.toNat - out.size) := by
    by_cases h : limit < c - o
    · have h' : limit.toNat < (c - o).toNat := h
      rw [ite_eq_left h, toNat_add_of_le (z := c) (by omega)]; omega
    · have h' : ¬ limit.toNat < (c - o).toNat := h
      rw [ite_eq_right h, toNat_add_of_le (z := c) (by omega)]; omega
  rw [← e]
  exact run_ends t hs hs' output _ hold (by omega) between (by omega)

theorem decode_ends (t : Input n) (hs : n.toNat < 2 ^ 63) (hs' : c.toNat < 2 ^ 63) (output : Output c)
    (first : Bool) (limit : UInt64) {used written : Nat} {before : Memory}
    (h : Starts state first t.bytes c.toNat used written before) :
    written ≤ c.toNat ∧ ∃ rest : Bits, used = (8 * t.bytes.length - rest.length) / 8 ∧
      rest.length ≤ 8 * t.bytes.length ∧
      Ended t.bytes before.output written (wholeOf c.toNat t.bytes)
        (written + min limit.toNat (c.toNat - written)) (2 * written) (128 * rest.length + 2592)
        rest.length (decode (if first then 1 else 0) limit t output (given n c size before)) := by
  cases first with
  | true =>
    obtain ⟨rfl, rfl⟩ := h
    have hl : (bitsOf t.bytes).length = 8 * t.bytes.length := length_bitsOf _
    refine ⟨Nat.zero_le _, bitsOf t.bytes, by rw [hl]; simp, Nat.le_of_eq hl, ?_⟩
    obtain ⟨k, hk, s, between, howed⟩ := prepare_ends t (given n c size before)
    unfold decode
    rw [ite_eq_left rfl, ite_eq_left (by decide)]
    generalize prepare t (given n c size before) = m at s between howed ⊢
    have r := s.rounds
    have start : Holds before.output 0 (given n c size before) #[] :=
      ⟨fun p hp => absurd hp (Nat.not_lt_zero p), fun _ _ => by rw [now_given], by
        rw [log_given]; exact .nil 0⟩
    exact goes_on t hs hs' output limit (out := #[]) (start.step s) (Nat.zero_le _) between (by
      rw [howed, r, rounds_given]; omega)
  | false =>
    obtain ⟨out, rest, rfl, room, bytes, between, hused⟩ := h
    refine ⟨room, rest, hused, between.length.1, ?_⟩
    unfold decode
    rw [ite_eq_right (by decide)]
    exact goes_on t hs hs' output limit (m := given n c size before)
      ⟨by rw [now_given]; exact bytes, fun _ _ => by rw [now_given], by rw [log_given]; exact .nil _⟩ room
      (by rw [now_given]; exact between) (by
        rw [rounds_given]; unfold owed; split <;> omega)

/-- What the caller reads in the work area after a call. -/
noncomputable def answerOf (work : Nat → UInt64) : Answer :=
  if work 3104 = 0 then .done (work 3105).toNat (work 3106).toNat
  else if work 3104 = 1 then .more (work 3106).toNat
  else .refused ((refusalOf (work 3104)).getD .truncated)

end LeanGz.Core.Inflate

namespace LeanGz

open Core Core.Inflate

/-- The core that runs, as its caller sees it. The sizes that no caller can hand over are the
only thing it does not pass on. -/
noncomputable def inflateDecoder : Decoder where
  workWords := 3120
  call first input capacity limit before :=
    if h : input.length < 2 ^ 63 ∧ capacity < 2 ^ 63 then
      let m := Core.Inflate.call (.ofNat input.length) (.ofNat capacity) (if first then 1 else 0)
        (.ofNat limit) ⟨input, (UInt64.toNat_ofNat_of_lt' (Nat.lt_trans h.1 (by decide))).symm⟩ ⟨#[]⟩
        (given _ _ _ before)
      ⟨answerOf m.now.work, m.now, m.log.reverse, m.rounds⟩
    else ⟨.refused .truncated, before, [], 0⟩

/-- What the proof gives: less than the promise asks. The gzip decoder spends the rest. -/
noncomputable def Core.Inflate.spent : Budget := ⟨1024, 2, 6100⟩

/-- What `Ended` says, in the words of `OneCall`. -/
theorem oneCall_of_ended {n c : UInt64} {input : List UInt8} {used written limit : Nat}
    {before : Memory} {m : Mem n c Codes.size} {rest0 : Bits} (hn : input.length = n.toNat)
    (hw : written ≤ c.toNat) (hused : used = (8 * input.length - rest0.length) / 8)
    (hrest : rest0.length ≤ 8 * input.length)
    (h : Ended input before.output written (wholeOf c.toNat input)
      (written + min limit (c.toNat - written)) (2 * written) (128 * rest0.length + 2592)
      rest0.length m) :
    (∃ used', OneCall (inflate c.toNat input) state spent 3120 input c.toNat used
      written limit before ⟨answerOf m.now.work, m.now, m.log.reverse, m.rounds⟩ used') ∧
      (m.now.work 3104 = 0 ∨ m.now.work 3104 = 1 ∨ ∃ why, refusalOf (m.now.work 3104) = some why) := by
  obtain ⟨out, rest, hold, room, fewer, paid, h⟩ := h
  refine ⟨?_, h.imp (·.1) (.imp (·.1) fun ⟨why, h, _⟩ => ⟨why, h⟩)⟩
  have inside : ∀ a ∈ m.log.reverse, a.Inside input.length c.toNat 3120 := fun a ha =>
    hn ▸ m.inside a (List.mem_reverse.mp ha)
  have hr : m.rounds ≤ spent.perInput * ((8 * input.length - rest.length) / 8 - used) +
      spent.perOutput * min limit (c.toNat - written) + spent.fixed := by
    simp only [spent]; omega
  have forward : used ≤ (8 * input.length - rest.length) / 8 ∧
      (8 * input.length - rest.length) / 8 ≤ input.length := by omega
  have backed := hold.backed
  rw [← List.reverse_reverse m.log] at backed
  rcases h with ⟨status, hd, a1, a2⟩ | ⟨status, full, more, between⟩ | ⟨why, status, hd⟩
  · have hb : inflate c.toNat input = ⟨out, .ok (input.length - rest.length / 8)⟩ := by
      simp only [inflate, hd]; rfl
    have ha : answerOf m.now.work = .done (input.length - rest.length / 8) out.size := by
      rw [answerOf, ite_eq_left status, a1, a2]
    refine ⟨_, forward, ?_, ?_, ?_, hr, inside, _, backed, ?_⟩
    · rw [hb, ha, Result.upTo, ite_eq_right (by simp only; omega)]
    · intro w hw
      simp only [ha, Answer.written, Option.some.injEq] at hw
      subst hw
      exact ⟨fun p hp => by rw [hb]; exact hold.bytes p hp, hold.beyond⟩
    · intro hm; simp only [ha, Answer.isMore] at hm; cases hm
    · intro w hw; simp only [ha, Answer.written, Option.some.injEq] at hw; exact hw
  · have hl := between.length
    have ha : answerOf m.now.work = .more out.size := by
      rw [answerOf, ite_eq_right (by rw [status]; decide), ite_eq_left status, hl.2]
    have hbytes : (inflate c.toNat input).bytes = (wholeOf c.toNat input).1 := rfl
    have hsize := inflate_size c.toNat input
    have more' : out.size < (inflate c.toNat input).bytes.size := by rw [hbytes, full]; exact more
    have hlimit : out.size = written + limit := by omega
    have extends_ := between.extends_
    refine ⟨_, forward, ?_, ?_, ?_, hr, inside, _, backed, fun w hw => ?_⟩
    · rw [ha, Result.upTo, ite_eq_left (by omega), hlimit]
    · intro w hw
      simp only [ha, Answer.written, Option.some.injEq] at hw
      subst hw
      exact ⟨fun p hp => (hold.bytes p hp).trans (extends_.2 p hp).symm, hold.beyond⟩
    · intro _
      exact ⟨out, rest, hlimit, by omega, hold.bytes, between, rfl⟩
    · simp only [ha, Answer.written, Option.some.injEq] at hw; exact hw
  · have ha : answerOf m.now.work = .refused why := by
      rw [answerOf, ite_eq_right (fun h => by rw [h] at status; cases status),
        ite_eq_right (fun h => by rw [h] at status; cases status), status]; rfl
    have hb : inflate c.toNat input = ⟨out, .error why⟩ := by simp only [inflate, hd]; rfl
    refine ⟨_, forward, ?_, ?_, ?_, hr, inside, _, backed, ?_⟩
    · rw [hb, ha, Result.upTo, ite_eq_right (by simp only; omega)]
    · intro w hw; simp only [ha, Answer.written] at hw; cases hw
    · intro hm; simp only [ha, Answer.isMore] at hm; cases hm
    · intro w hw; simp only [ha, Answer.written] at hw; cases hw

/-- **One call,** for an exported one or for another core. -/
theorem Core.Inflate.decode_does {n c : UInt64} (t : Input n) (hs : n.toNat < 2 ^ 63)
    (hs' : c.toNat < 2 ^ 63) (output : Output c) (first : Bool) (limit : UInt64) {used written : Nat}
    {before : Memory} (h : Starts state first t.bytes c.toNat used written before) :
    let m := decode (if first then 1 else 0) limit t output (given n c Codes.size before)
    written ≤ c.toNat ∧
    (∃ used', OneCall (inflate c.toNat t.bytes) state spent 3120 t.bytes c.toNat used
      written limit.toNat before ⟨answerOf m.now.work, m.now, m.log.reverse, m.rounds⟩ used') ∧
      (m.now.work 3104 = 0 ∨ m.now.work 3104 = 1 ∨
        ∃ why, refusalOf (m.now.work 3104) = some why) :=
  have ⟨h1, _, h2, h3, h4⟩ := decode_ends t hs hs' output first limit h
  ⟨h1, oneCall_of_ended t.sized h1 h2 h3 h4⟩

theorem inflateDecoder_eachCall : EachCall inflateDecoder inflate Inflate.budget state := by
  intro first input capacity limit used written before hf hs
  have en : (UInt64.ofNat input.length).toNat = input.length :=
    UInt64.toNat_ofNat_of_lt' (Nat.lt_trans hf.1 (by decide))
  have ec : (UInt64.ofNat capacity).toNat = capacity :=
    UInt64.toNat_ofNat_of_lt' (Nat.lt_trans hf.2.1 (by decide))
  have el : (UInt64.ofNat limit).toNat = limit :=
    UInt64.toNat_ofNat_of_lt' (hf.2.2 limit (.head _))
  simp only [inflateDecoder, dite_eq_left (And.intro hf.1 hf.2.1)]
  obtain ⟨_, ⟨used', this⟩, _⟩ := decode_does (c := .ofNat capacity) (written := written)
    ⟨input, en.symm⟩ (by rw [en]; exact hf.1) (by rw [ec]; exact hf.2.1) ⟨#[]⟩ first (.ofNat limit)
    (by rw [ec]; exact hs)
  rw [ec, el] at this
  exact ⟨used', this.loosen (by decide) (by decide) (by decide)⟩

/-- **The core that runs keeps every promise.** -/
theorem inflate_keeps : Inflate.Promise inflateDecoder := by
  refine keeps_of_eachCall inflate_size inflateDecoder_eachCall ?_
  intro first input capacity limit before hf
  simp only [inflateDecoder, dite_eq_left (And.intro hf.1 hf.2.1)]
  have h := (Core.Inflate.call (.ofNat input.length) (.ofNat capacity) (if first then 1 else 0)
    (.ofNat limit) ⟨input, (UInt64.toNat_ofNat_of_lt' (Nat.lt_trans hf.1 (by decide))).symm⟩ ⟨#[]⟩
    (given _ _ _ before)).honest
  rw [call_before, before_given] at h
  exact ⟨fun p hp => (h.1 p hp).imp fun _ ⟨a, b⟩ => ⟨List.mem_reverse.mpr a, b⟩,
    fun i hi => (h.2 i hi).imp fun _ ⟨a, b⟩ => ⟨List.mem_reverse.mpr a, b⟩⟩

end LeanGz
