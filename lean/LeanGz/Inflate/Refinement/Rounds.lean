-- SPDX-License-Identifier: MIT
import LeanGz.Inflate.Refinement.Dynamic
import LeanGz.Inflate.Refinement.Symbols

/-!
# The start of a call, and its rounds

`run_ends`: a call goes on from the state that the work area holds, to the end, to a refusal or to its
limit. `prepare_ends`: the state that the first call starts from.
-/

namespace LeanGz.Core.Inflate

open LeanGz.Core.Codes (size Step)

variable {n c : UInt64} {old : Nat → UInt8} {first : Nat} {a b : Nat}

/-! ## A header -/

/-- **The header of a block.** Its three first bits pay for the round that reads it. -/
theorem header_ends (t : Input n) (hs : n.toNat < 2 ^ 63) {i buf count o : UInt64}
    {m : Mem n c size} {out : Array UInt8} {rest : Bits} {whole : Decoded}
    (hold : Holds old first m out) (written : o.toNat = out.size) (room : out.size ≤ c.toNat)
    (place : Place m.now.work i buf count o) (hb : Buffer t.bytes i buf count rest)
    (lasting : Lasting t.bytes m.now.work) (status : m.now.work 3104 = going)
    (paid : m.rounds + owed m.now.work + 128 * rest.length + a ≤ b + 2 * out.size + 128)
    (hwhole : whole = readBlocks c.toNat rest out) :
    ∃ last bits, Opened t.bytes old first out whole last a b bits (header t m) ∧
      bits ≤ rest.length ∧ (bits + 3 ≤ rest.length ∨ (header t m).now.work 3104 ≠ going) := by
  unfold header withBits
  simp only [Mem.withWork_eq]
  rw [show (inputAt : UInt64).toNat = 3107 from rfl, show (bufferAt : UInt64).toNat = 3108 from rfl,
    show (countAt : UInt64).toNat = 3109 from rfl, show (writtenAt : UInt64).toNat = 3106 from rfl]
  have s0 : Step m ((((m.noteWork inputAt (by decide)).noteWork bufferAt (by decide)).noteWork countAt
      (by decide)).noteWork writtenAt (by decide)) 0 (fun _ => False) :=
    (((Step.refl.note _ _).note _ _).note _ _).note _ _
  simp only [Mem.now_noteWork, place.i, place.buf, place.count, place.o]
  generalize (((m.noteWork inputAt _).noteWork bufferAt _).noteWork countAt _).noteWork writtenAt _ = m1
    at s0 ⊢
  obtain ⟨i1, buf1, count1, m2, e, hw, s1⟩ := refill_ends t i buf count m1 hb (fun j h1 h2 => by
    rw [s0.same _ id]; exact lasting.tail j h1 h2)
  rw [e]
  have s := s0.trans s1
  clear e s0 s1 m1 hb
  have r := s.rounds
  rw [readBlocks_eq, hw.number (k := 3) (by omega)] at hwhole
  by_cases h3 : count1 < 3
  · have h3' : count1.toNat < 3 := h3
    rw [ite_eq_left h3]
    rw [ite_eq_left h3'] at hwhole
    exact ⟨0, rest.length, .refuse (hold.step s) (Nat.le_refl _) (by omega) (why := .truncated) rfl
      hwhole, Nat.le_refl _, .inr (by rw [(answer_ends _ _).1]; decide)⟩
  have h3' : ¬ count1.toNat < 3 := h3
  rw [ite_eq_right h3]
  rw [ite_eq_right h3'] at hwhole
  dsimp only at hwhole ⊢
  have there := hw.there 3 (by omega)
  have w1 := hw.drop (k := 3) (by simp only [UInt64.reduceToNat]; omega) (ready' := 53)
    (by simp only [UInt64.reduceToNat]; omega)
  rw [show (3 : UInt64).toNat = 3 from rfl] at w1
  have hdrop : (rest.drop 3).length = rest.length - 3 := List.length_drop
  have e1 : (buf1 &&& 1).toNat = buf1.toNat % 2 ^ 1 := and_low _ 1 _ rfl
  have e2 : ((buf1 >>> 1) &&& 3).toNat = (buf1 >>> 1).toNat % 2 ^ 2 := and_low _ 2 _ rfl
  rw [UInt64.toNat_shiftRight] at e2
  simp only [UInt64.reduceToNat, Nat.reduceMod, Nat.shiftRight_eq_div_pow, Nat.reducePow] at e1 e2
  have elast : (decide (buf1.toNat % 2 ^ 3 % 2 = 1)) = decide (buf1 &&& 1 ≠ 0) := by
    refine decide_eq_decide.mpr ⟨fun h h' => ?_, fun h => ?_⟩
    · rw [h'] at e1; simp only [UInt64.reduceToNat] at e1; omega
    · have : (buf1 &&& 1).toNat ≠ 0 := fun h' => h (UInt64.toNat_inj.mp h')
      omega
  have etype : buf1.toNat % 2 ^ 3 / 2 = ((buf1 >>> 1) &&& 3).toNat := by omega
  rw [elast, etype] at hwhole
  generalize rest.drop 3 = rest1 at w1 hdrop hwhole
  generalize buf1 &&& 1 = last at hwhole ⊢
  generalize (buf1 >>> 1) &&& 3 = type at hwhole e2 ⊢
  have s' : Step m (m2.setWork lastAt last (by decide)) 0 (· = 3113) :=
    (s.mono (fun _ h => h.elim)).set _ _ _ rfl
  have hlast : (m2.setWork lastAt last (by decide)).now.work 3113 = last := by word
  generalize m2.setWork lastAt last _ = m3 at s' hlast ⊢
  have same : ∀ j, j ≠ 3113 → m3.now.work j = m.now.work j := s'.same
  have r := s'.rounds
  have hold := hold.step s'
  have lasting' : Lasting t.bytes m3.now.work := by
    refine ⟨⟨fun k e he => ?_, fun k e he => ?_⟩, fun j h1 h2 => ?_, fun h => ?_⟩
    · have : k < 29 := (List.getElem?_eq_some_iff.mp he).1
      rw [same _ (by omega)]; exact lasting.bases.lengths k e he
    · have : k < 30 := (List.getElem?_eq_some_iff.mp he).1
      rw [same _ (by omega)]; exact lasting.bases.distances k e he
    · rw [same _ (by omega)]; exact lasting.tail j h1 h2
    · exact (lasting.fixed ((same _ (by omega)).symm.trans h)).congr fun j _ _ _ => same j (by omega)
  have status' := (same 3104 (by omega)).trans status
  have ho := (same 3106 (by omega)).trans place.o
  have paid' : m3.rounds + owed m3.now.work + 128 * rest1.length + a ≤ b + 2 * out.size := by
    rw [show owed m3.now.work = owed m.now.work by unfold owed; rw [same _ (by omega)]]; omega
  refine ⟨last, rest1.length, ?_, by omega, .inl (by omega)⟩
  by_cases t0 : type = 0
  · rw [ite_eq_left t0]
    subst t0
    exact headerStored_ends t.sized hs hold written room w1 lasting' status' hlast (Nat.le_refl _) paid'
      hwhole
  rw [ite_eq_right t0]
  by_cases t1 : type = 1
  · rw [ite_eq_left t1]
    subst t1
    have k : Step m3 (keepBits m3 i1 (buf1 >>> 3) (count1 - 3)) 0 (fun j => 3107 ≤ j ∧ j ≤ 3109) :=
      ((Step.refl.set _ _ _ (by decide)).set _ _ _ (by decide)).set _ _ _ (by decide)
    have kr := k.rounds
    have k1 : (keepBits m3 i1 (buf1 >>> 3) (count1 - 3)).now.work 3107 = i1 := by word
    have k2 : (keepBits m3 i1 (buf1 >>> 3) (count1 - 3)).now.work 3108 = buf1 >>> 3 := by word
    have k3 : (keepBits m3 i1 (buf1 >>> 3) (count1 - 3)).now.work 3109 = count1 - 3 := by word
    generalize keepBits m3 i1 (buf1 >>> 3) (count1 - 3) = m4 at k kr k1 k2 k3 ⊢
    exact headerFixed_ends (hold.step k) written room
      ⟨k1, k2, k3, (k.same _ (by omega)).trans ho⟩ w1.toBuffer
      (lasting'.congr fun j hj => k.same j (by unfold Scratch at hj; omega))
      ((k.same _ (by omega)).trans status') ((k.same _ (by omega)).trans hlast) (Nat.le_refl _)
      (by rw [show owed m4.now.work = owed m3.now.work by unfold owed; rw [k.same _ (by omega)]]
          omega) hwhole
  rw [ite_eq_right t1]
  by_cases t2 : type = 2
  · rw [ite_eq_left t2]
    subst t2
    obtain ⟨i2, buf2, count2, m4, e, hw2, k⟩ := refill_ends t i1 (buf1 >>> 3) (count1 - 3) m3
      w1.toBuffer lasting'.tail
    rw [e]
    have kr := k.rounds
    exact headerDynamic_ends t (hold.step k) written room hw2 ((k.same _ id).trans ho)
      (lasting'.congr fun j _ => k.same j id)
      ((k.same _ id).trans status') ((k.same _ id).trans hlast) (Nat.le_refl _)
      (by rw [show owed m4.now.work = owed m3.now.work by unfold owed; rw [k.same _ id]]
          omega) hwhole
  rw [ite_eq_right t2]
  have t3 : type.toNat = 3 := by
    have h0 : type.toNat ≠ 0 := fun h => t0 (UInt64.toNat_inj.mp h)
    have h1 : type.toNat ≠ 1 := fun h => t1 (UInt64.toNat_inj.mp h)
    have h2 : type.toNat ≠ 2 := fun h => t2 (UInt64.toNat_inj.mp h)
    omega
  exact .refuse hold (Nat.le_refl _) (by omega) (why := .badBlockType) rfl (by rw [hwhole, t3]; rfl)

/-! ## A round -/

/-- What the work area says between two steps, where `whole` is what the specification makes of the
input. `out` is written, and `rest` is still to be read. -/
def Between (input : List UInt8) (capacity : Nat) (whole : Decoded) (work : Nat → UInt64)
    (out : Array UInt8) (rest : Bits) : Prop :=
  Lasting input work ∧ ∃ d, At input capacity work out rest d ∧
    whole = afterBlock capacity (work 3113 ≠ 0) d

/-- What holds before each round. `left` counts the rounds down. Each took four bits, but for one that
a compressed block still owes. -/
def Ready (input : List UInt8) (old : Nat → UInt8) (first : Nat) (whole : Decoded) (stop a b bits : Nat)
    (left : UInt64) (m : Mem n c size) : Prop :=
  ∃ out rest, Holds old first m out ∧ out.size ≤ stop ∧ rest.length ≤ bits ∧
    m.now.work 3104 = going ∧ Between input c.toNat whole m.now.work out rest ∧
    m.rounds + owed m.now.work + 128 * rest.length + a ≤ b + 2 * out.size ∧
    4 * (2 ^ 64 - 1 - left.toNat) + rest.length ≤
      8 * input.length + if m.now.work 3110 = 1 then 1 else 0

/-- What the last round leaves. -/
def Ended (input : List UInt8) (old : Nat → UInt8) (first : Nat) (whole : Decoded) (stop a b bits : Nat)
    (m : Mem n c size) : Prop :=
  ∃ out rest, Holds old first m out ∧ out.size ≤ stop ∧ rest.length ≤ bits ∧
    m.rounds + 128 * rest.length + a ≤ b + 2 * out.size + 2600 ∧
    (m.now.work 3104 = 0 ∧ whole = (out, .ok rest) ∧
        (m.now.work 3105).toNat = input.length - rest.length / 8 ∧
        (m.now.work 3106).toNat = out.size ∨
      m.now.work 3104 = 1 ∧ out.size = stop ∧ stop < whole.1.size ∧
        Between input c.toNat whole m.now.work out rest ∨
      ∃ why, refusalOf (m.now.work 3104) = some why ∧ whole = (out, .error why))

theorem not_going {status : UInt64} {why : Refusal} (h : refusalOf status = some why) :
    status ≠ going := fun e => by rw [e] at h; cases h

theorem finished_ends {input : List UInt8} {i buf count o : UInt64} {m : Mem n c size}
    {rest : Bits} (place : Place m.now.work i buf count o) (hb : Buffer input i buf count rest) :
    Step m (finished m) 0 (fun j => 3104 ≤ j ∧ j ≤ 3105) ∧ (finished m).now.work 3104 = 0 ∧
      ((finished m).now.work 3105).toNat = input.length - rest.length / 8 := by
  have e : finished m = ((((m.noteWork inputAt (by decide)).noteWork bufferAt (by decide)).noteWork
    countAt (by decide)).setWork usedAt (m.now.work 3107 - (m.now.work 3109 >>> 3)) (by decide)).setWork
      statusAt 0 (by decide) := by
    simp only [finished, withBits, Mem.withWork_eq, Mem.now_noteWork]; rfl
  refine ⟨?_, by rw [e]; word, ?_⟩
  · rw [e]
    exact (((((Step.refl.note _ _).note _ _).note _ _).set _ _ _ (by decide)).set _ _ _ (by decide))
  · rw [show (finished m).now.work 3105 = m.now.work 3107 - (m.now.work 3109 >>> 3) by rw [e]; word]
    show (m.now.work 3107 - (m.now.work 3109 >>> 3)).toNat = _
    have e3 : (count >>> 3).toNat = count.toNat / 8 := by
      rw [UInt64.toNat_shiftRight]; exact Nat.shiftRight_eq_div_pow _ 3
    have := hb.length
    have := hb.within
    have := hb.inside
    rw [place.i, place.count, sub_toNat (by omega), e3]; omega

/-- What a round leaves. -/
def Turned (input : List UInt8) (old : Nat → UInt8) (first : Nat) (whole : Decoded) (stop a b bits : Nat)
    (left : UInt64) : Round n c size (fun _ _ _ _ _ => True) (Mem n c size) left → Prop
  | .again _ _ _ _ m _ => Ready input old first whole stop a b bits left m
  | .stop m => Ended input old first whole stop a b bits m

/-- **After a block.** `bits` were left at the start of the round. -/
theorem nextBlock_ends (t : Input n) (hs : n.toNat < 2 ^ 63) {left : UInt64} (h0 : left ≠ 0)
    {whole d : Decoded} {stop bits bits0 least : Nat} {words : Nat → UInt64} {m : Mem n c size}
    (hc : stop ≤ c.toNat) (lasting : Lasting t.bytes words)
    (hwhole : whole = afterBlock c.toNat (words 3113 ≠ 0) d)
    (h : Left t.bytes old first d stop (a + owed words) (b + 1) bits least words m)
    (fewer : bits ≤ bits0)
    (fuel : 4 * (2 ^ 64 - 1 - left.toNat) + bits ≤ 8 * t.bytes.length + least) :
    Turned t.bytes old first whole stop a b bits0 (left - 1) (nextBlock t m) := by
  obtain ⟨same, out, rest, hold, room, hbits, paid, h⟩ := h
  have ns : ∀ j, 3113 ≤ j → ¬ Scratch j := fun j hj => by unfold Scratch; omega
  have lasting' := lasting.congr same
  have eowed : owed m.now.work = owed words := by unfold owed; rw [same _ (ns _ (by omega))]
  have elast := same _ (ns 3113 (by omega))
  unfold nextBlock
  simp only [Mem.withWork_eq]
  rw [show (statusAt : UInt64).toNat = 3104 from rfl, show (lastAt : UInt64).toNat = 3113 from rfl]
  have s1 : Step m (m.noteWork statusAt (by decide)) 0 (fun _ => False) := Step.refl.note _ _
  have n1 : (m.noteWork statusAt (by decide)).now = m.now := by plain
  generalize m.noteWork statusAt _ = m1 at s1 n1 ⊢
  have r1 := s1.rounds
  rcases h with ⟨status, paid, hleast, hd, i, buf, count, kept, hb⟩ | ⟨status, full, more, hat⟩ |
    ⟨why, status, hd⟩
  · rw [ite_eq_right (fun h => h status)]
    have s2 : Step m1 (m1.noteWork lastAt (by decide)) 0 (fun _ => False) := Step.refl.note _ _
    have n2 : (m1.noteWork lastAt (by decide)).now = m.now := (Mem.now_noteWork ..).trans n1
    generalize m1.noteWork lastAt _ = m2 at s2 n2 ⊢
    have r2 := s2.rounds
    have hold2 := (hold.step s1).step s2
    have := c.toNat_lt
    have eo : (UInt64.ofNat out.size).toNat = out.size := UInt64.toNat_ofNat_of_lt' (by
      show _ < 2 ^ 64; omega)
    have place : Place m2.now.work i buf count (.ofNat out.size) := by
      rw [n2]; exact ⟨kept.i, kept.buf, kept.count, kept.o⟩
    rw [hd] at hwhole
    rw [← elast] at hwhole
    rw [n1]
    by_cases hl : m.now.work 3113 = 0
    · rw [ite_eq_right (fun h => h hl)]
      have hw : whole = readBlocks c.toNat rest out := by
        rw [hwhole, hl]; rfl
      obtain ⟨last, bits', opened, h1, h2⟩ := header_ends t hs (a := a) (b := b) hold2 eo (by omega)
        place hb (by rw [n2]; exact lasting') (by rw [n2]; exact status) (by rw [n2, eowed]; omega) hw
      generalize header t m2 = m3 at opened h2 ⊢
      obtain ⟨hold3, rest3, f3, h⟩ := opened
      have s3 : Step m3 (m3.noteWork statusAt (by decide)) 0 (fun _ => False) := Step.refl.note _ _
      have n3 : (m3.noteWork statusAt (by decide)).now = m3.now := by plain
      generalize m3.noteWork statusAt _ = m4 at s3 n3 ⊢
      have r3 := s3.rounds
      rcases h with ⟨status3, lasting3, last3, paid3, ⟨d3, at3, w3⟩, mode3⟩ | ⟨paid3, why, status3, w3⟩
      · rw [ite_eq_right (fun h => h status3)]
        refine ⟨out, rest3, hold3.step s3, room, by omega, ?_, ?_, ?_, ?_⟩ <;> rw [n3]
        · exact status3
        · exact ⟨lasting3, d3, at3, by rw [last3]; exact w3⟩
        · omega
        · have := toNat_pred h0
          have := left.toNat_lt
          have h2 : bits' + 3 ≤ rest.length := h2.resolve_right fun h => h status3
          rcases mode3 with h | ⟨h, h'⟩
          · rw [ite_eq_left h]; omega
          · rw [ite_eq_right (by rw [h]; decide)]; omega
      · rw [ite_eq_left (not_going status3)]
        exact ⟨out, rest3, hold3.step s3, room, by omega, by omega, .inr (.inr ⟨why, by rw [n3]; exact status3, w3⟩)⟩
    · rw [ite_eq_left hl]
      obtain ⟨s3, h1, h2⟩ := finished_ends place hb
      have r3 := s3.rounds
      refine ⟨out, rest, hold2.step s3, room, by omega, by omega, .inl ⟨h1, ?_, h2, ?_⟩⟩
      · rw [hwhole, decide_eq_true hl]; rfl
      · rw [s3.same _ (by omega), place.o]; exact eo
  · rw [ite_eq_left (by rw [status]; decide)]
    refine ⟨out, rest, hold.step s1, room, by omega, by omega, .inr (.inl ⟨by rw [n1]; exact status, full, ?_,
      by rw [n1]; exact ⟨lasting', d, hat, by rw [elast]; exact hwhole⟩⟩)⟩
    rw [hwhole]; exact Nat.lt_of_lt_of_le more (afterBlock_extends _ _ _).1
  · rw [ite_eq_left (not_going status)]
    exact ⟨out, rest, hold.step s1, room, by omega, by omega, .inr (.inr ⟨why, by rw [n1]; exact status, by
      rw [hwhole, hd]; rfl⟩)⟩

/-- **A call goes on** to the end, to a refusal, or to its limit. -/
theorem run_ends (t : Input n) (hs : n.toNat < 2 ^ 63) (hs' : c.toNat < 2 ^ 63) (output : Output c)
    {stop : UInt64} (hc : stop.toNat ≤ c.toNat) {whole : Decoded} {out : Array UInt8} {rest : Bits}
    {m : Mem n c size} (hold : Holds old first m out) (room : out.size ≤ stop.toNat)
    (between : Between t.bytes c.toNat whole m.now.work out rest)
    (paid : m.rounds + owed m.now.work + 128 * rest.length + a ≤ b + 2 * out.size) :
    Ended t.bytes old first whole stop.toNat a b rest.length (run t output stop m hc) := by
  have hn := t.sized
  generalize hbits : rest.length = bits
  unfold run
  refine loop_rule (fun left _ _ _ _ m => Ready t.bytes old first whole stop.toNat a b bits left m)
    _ ?_ ?_ _ ?_
  · rintro left _ _ _ _ m h0 _ ⟨out, rest, hold, room, fewer, status, ⟨lasting, d, hat, hwhole⟩, paid, fuel⟩
    suffices h : Turned t.bytes old first whole stop.toNat a b bits (left - 1)
        (round t output m.tick hc) by
      revert h; generalize round t output m.tick hc = r; cases r <;> exact id
    unfold round
    simp only [Mem.withWork_eq]
    have s1 : Step m (m.tick.noteWork modeAt (by decide)) 1 (fun _ => False) := Step.refl.tick.note _ _
    have n1 : (m.tick.noteWork modeAt (by decide)).now = m.now := by plain
    rw [show m.tick.now.work (modeAt : UInt64).toNat = m.now.work 3110 by plain; rfl]
    generalize m.tick.noteWork modeAt _ = m1 at s1 n1 ⊢
    have r1 := s1.rounds
    have hold1 := hold.step s1
    rw [← n1] at status hat lasting hwhole paid fuel ⊢
    by_cases h2 : m1.now.work 3110 = 0
    · rw [ite_eq_left h2]
      rw [ite_eq_right (by rw [h2]; decide)] at fuel
      refine nextBlock_ends (a := a) (b := b) t hs h0 hc lasting hwhole (least := 0) ⟨fun _ _ => rfl, out, rest, hold1,
        room, Nat.le_refl _, by omega, .inl ⟨status, by omega, Nat.le_refl _, ?_⟩⟩ fewer fuel
      obtain ⟨i, buf, count, o, mode, left, distance, hk, ho, hb, hpart⟩ := hat
      rw [hk.mode] at h2
      subst h2
      rcases hpart with ⟨_, rfl, rfl, hd⟩ | ⟨h, _⟩ | ⟨h, _⟩
      · exact ⟨hd, i, buf, count, by rw [← ho, UInt64.ofNat_toNat]; exact hk, hb⟩
      · cases h
      · cases h
    rw [ite_eq_right h2]
    by_cases h3 : m1.now.work 3110 = 1
    · rw [ite_eq_left h3]
      rw [ite_eq_left h3] at fuel
      exact nextBlock_ends (a := a) (b := b) t hs h0 hc lasting hwhole (goOnCompressed_ends t output m1 hs' hc hold1 room
        status hat h3 lasting.bases lasting.tail (by omega)) fewer fuel
    · rw [ite_eq_right h3]
      rw [ite_eq_right h3] at fuel
      refine nextBlock_ends (a := a) (b := b) t hs h0 hc lasting hwhole (goOnStored_ends t output m1 hc hold1 room
        status hat ?_ (by omega)) fewer fuel
      obtain ⟨i, buf, count, o, mode, left, distance, hk, ho, hb, hpart⟩ := hat
      rw [hk.mode] at h2 h3 ⊢
      rcases hpart with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
      · exact absurd h h2
      · exact absurd h h3
      · exact h
  · rintro _ _ _ _ m _ ⟨out, rest, _, _, _, _, _, _, fuel⟩
    simp only [UInt64.toNat_zero] at fuel
    split at fuel <;> omega
  · obtain ⟨h1, s⟩ := answer_ends m going
    have r := s.rounds
    obtain ⟨lasting, d, ⟨i, buf, count, o, mode, left, distance, hk, ho, hb, hpart⟩, hwhole⟩ := between
    have hlen := hb.length
    have hwithin := hb.within
    refine ⟨out, rest, hold.step s, room, Nat.le_of_eq hbits, h1, ⟨lasting.congr fun j hj => s.same j (by
        unfold Scratch at hj; omega), d, ⟨i, buf, count, o, mode, left, distance,
        hk.congr fun j _ _ => s.same j (by omega), ho, hb, ?_⟩, by rw [s.same _ (by omega)]; exact hwhole⟩,
      ?_, ?_⟩
    · rcases hpart with h | ⟨h1, h2, h3, codes, h4, h5⟩ | h
      · exact .inl h
      · exact .inr (.inl ⟨h1, h2, h3, codes, h4.congr fun j _ _ _ => s.same j (by omega), h5⟩)
      · exact .inr (.inr h)
    · rw [show owed (answer m going).now.work = owed m.now.work by
        unfold owed; rw [s.same _ (by omega)]]
      omega
    · rw [show (0xffffffffffffffff : UInt64).toNat = 2 ^ 64 - 1 from rfl]; split <;> omega

/-! ## The start -/

theorem lengthEntry_eq : ∀ k : Fin 29, ∀ e ∈ lengthTable[k.val]?,
    (lengthEntry (.ofNat k.val)).toNat = 16 * e.1 + e.2 := by decide

theorem distanceEntry_eq : ∀ k : Fin 30, ∀ e ∈ distanceTable[k.val]?,
    (distanceEntry (.ofNat k.val)).toNat = 16 * e.1 + e.2 := by decide

/-- The next byte goes in at the top. -/
theorem testBit_tail {input : List UInt8} {i j : Nat} (tail : UInt64) (hj : j < 64) :
    ((tail >>> 8) ||| ((input.getD i 0).toUInt64 <<< 56)).toNat.testBit j =
      if j < 56 then tail.toNat.testBit (j + 8) else padded (bitsOf input) (8 * i + (j - 56)) := by
  have hb := (input.getD i 0).toNat_lt
  have e : (input.getD i 0).toUInt64.toNat = (input.getD i 0).toNat := rfl
  have high : tail.toNat.testBit (j + 8) = true → j < 56 := fun h => by
    have := Nat.ge_two_pow_of_testBit h
    have := tail.toNat_lt
    exact Nat.lt_of_not_le fun h' => by
      have := Nat.pow_le_pow_right (n := 2) (by decide) (show 64 ≤ j + 8 by omega)
      omega
  have byte : ∀ r, r < 8 → (input.getD i 0).toNat.testBit r = padded (bitsOf input) (8 * i + r) :=
    fun r hr => by
      have h := testBit_littleEndian ((input.drop i).take 1) r
      rw [bitsOf_take, padded_take, bitsOf_drop, padded_drop, decide_eq_true (by omega),
        Bool.true_and] at h
      rw [← h]
      by_cases hi : i < input.length
      · rw [List.drop_eq_getElem_cons hi, List.take_succ_cons, List.take_zero,
          List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
        simp [littleEndian]
      · rw [List.drop_eq_nil_of_le (by omega), List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
        simp [littleEndian]
  rw [UInt64.toNat_or, Nat.testBit_or, UInt64.toNat_shiftRight, UInt64.toNat_shiftLeft, e,
    Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft]
  simp only [UInt64.reduceToNat, Nat.reduceMod, Nat.testBit_shiftRight, decide_eq_true hj,
    Bool.true_and]
  by_cases h : j < 56
  · rw [ite_eq_left h, decide_eq_false (by omega), Bool.false_and, Bool.or_false, Nat.add_comm]
  · rw [ite_eq_right h, decide_eq_true (by omega), Bool.true_and, byte _ (by omega), Nat.add_comm 8 j]
    cases ht : tail.toNat.testBit (j + 8)
    · rfl
    · exact absurd (high ht) h

theorem keepTail_ends (t : Input n) (last : UInt64) (m : Mem n c size) (hl)
    (h8 : last.toNat = min n.toNat 8) :
    Step m (keepTail t last m hl) last.toNat (· = 3115) ∧
      Tail (keepTail t last m hl).now.work t.bytes := by
  have hn := t.sized
  have el := sub_toNat hl
  unfold keepTail
  refine loop_rule (fun left i tail _ _ m' => i.toNat + left.toNat = n.toNat ∧
      Step m m' (last.toNat - left.toNat) (· = 3115) ∧ left.toNat ≤ last.toNat ∧
      ∀ j, j < 64 → 64 + 8 * (n - last).toNat ≤ 8 * i.toNat + j →
        tail.toNat.testBit j = padded (bitsOf t.bytes) (8 * i.toNat + j - 64))
    (fun m' : Mem n c size => Step m m' last.toNat (· = 3115) ∧ Tail m'.now.work t.bytes) ?_ ?_ _
    ⟨by omega, Step.refl.cast (Nat.sub_self _).symm, Nat.le_refl _, fun j h1 h2 => by omega⟩
  · rintro left i tail _ _ m' h0 _ ⟨hi, hs, hle, ht⟩
    have e := toNat_pred h0
    have e1 : (i + 1).toNat = i.toNat + 1 :=
      toNat_add_of_le (z := n) (by simp only [UInt64.reduceToNat]; omega)
    refine ⟨by omega, (hs.tick.input _ _ _).cast (by omega), by omega, fun j h1 h2 => ?_⟩
    refine (testBit_tail tail h1).trans ?_
    split
    · rw [ht (j + 8) (by omega) (by omega)]; congr 1; omega
    · congr 1; omega
  · rintro i tail _ _ m' _ ⟨hi, hs, _, ht⟩
    simp only [UInt64.toNat_zero, Nat.add_zero, Nat.sub_zero] at hi hs
    refine ⟨hs.set _ _ _ rfl, fun j h1 h2 => ?_⟩
    rw [show ((m'.setWork tailAt tail (by decide)).now.work 3115) = tail by word,
      ht j h1 (by omega), hi, hn]

/-- **The work area is ready.** -/
theorem prepare_ends (t : Input n) (m : Mem n c size) :
    ∃ k, k ≤ 67 ∧ Step m (prepare t m) k (fun _ => True) ∧
      Between t.bytes c.toNat (readBlocks c.toNat (bitsOf t.bytes) #[]) (prepare t m).now.work #[]
        (bitsOf t.bytes) ∧ owed (prepare t m).now.work = 2525 := by
  have hlast : (if n < 8 then n else 8 : UInt64).toNat = min n.toNat 8 := by
    by_cases h : n < 8
    · have : n.toNat < 8 := h
      rw [ite_eq_left h]; omega
    · have : ¬ n.toNat < 8 := h
      rw [ite_eq_right h]; simp only [UInt64.reduceToNat]; omega
  unfold prepare
  dsimp only
  obtain ⟨s1, tail⟩ := keepTail_ends t _ m (by omega) hlast
  generalize keepTail t _ m _ = m1 at s1 tail ⊢
  obtain ⟨s2, v2⟩ := store_ends lengthsBase 29 lengthEntry m1 (by decide)
  generalize store lengthsBase 29 lengthEntry m1 _ = m2 at s2 v2 ⊢
  obtain ⟨s3, v3⟩ := store_ends distancesBase 30 distanceEntry m2 (by decide)
  generalize store distancesBase 30 distanceEntry m2 _ = m3 at s3 v3 ⊢
  rw [show (lengthsBase : UInt64).toNat = 3040 from rfl, show (29 : UInt64).toNat = 29 from rfl] at s2 v2
  rw [show (distancesBase : UInt64).toNat = 3072 from rfl, show (30 : UInt64).toNat = 30 from rfl] at s3 v3
  obtain ⟨k4, s4⟩ := keep_ends m3 0 0 0 0 0 0 0
  generalize keep m3 0 0 0 0 0 0 0 = m4 at k4 s4 ⊢
  have s5 : Step m4 ((m4.setWork lastAt 0 (by decide)).setWork fixedAt 0 (by decide)) 0
      (fun j => 3113 ≤ j ∧ j ≤ 3114) := (Step.refl.set _ _ _ (by decide)).set _ _ _ (by decide)
  have w3 : ((m4.setWork lastAt 0 (by decide)).setWork fixedAt 0 (by decide)).now.work 3113 = 0 := by word
  have w4 : ((m4.setWork lastAt 0 (by decide)).setWork fixedAt 0 (by decide)).now.work 3114 = 0 := by word
  generalize (m4.setWork lastAt 0 _).setWork fixedAt 0 _ = m5 at s5 w3 w4 ⊢
  have all := (((s1.mono (s' := fun _ => True) fun _ _ => trivial).trans
    (s2.mono fun _ _ => trivial)).trans (s3.mono fun _ _ => trivial)).trans
      ((s4.mono fun _ _ => trivial).trans (s5.mono fun _ _ => trivial))
  refine ⟨_, by omega, all, ⟨⟨⟨fun k e he => ?_, fun k e he => ?_⟩, fun j h1 h2 => ?_, fun h => ?_⟩, _,
    ⟨0, 0, 0, 0, 0, 0, 0, k4.congr fun j _ _ => s5.same j (by omega), rfl, ?_,
      .inl ⟨rfl, rfl, rfl, rfl⟩⟩, by rw [w3]; rfl⟩, by rw [owed, w4]; rfl⟩
  · have hk : k < 29 := (List.getElem?_eq_some_iff.mp he).1
    have ek : (UInt64.ofNat k).toNat = k := UInt64.toNat_ofNat_of_lt' (by show k < 2 ^ 64; omega)
    have v := v2 (.ofNat k) (by omega)
    rw [ek] at v
    rw [s5.same _ (by omega), s4.same _ (by omega), s3.same _ (by omega), v]
    exact lengthEntry_eq ⟨k, hk⟩ e he
  · have hk : k < 30 := (List.getElem?_eq_some_iff.mp he).1
    have ek : (UInt64.ofNat k).toNat = k := UInt64.toNat_ofNat_of_lt' (by show k < 2 ^ 64; omega)
    have v := v3 (.ofNat k) (by omega)
    rw [ek] at v
    rw [s5.same _ (by omega), s4.same _ (by omega), v]
    exact distanceEntry_eq ⟨k, hk⟩ e he
  · rw [s5.same _ (by omega), s4.same _ (by omega), s3.same _ (by omega), s2.same _ (by omega)]
    exact tail j h1 h2
  · rw [w4] at h; cases h
  · exact Buffer.empty (input := t.bytes) (i := 0) (Nat.zero_le _)

end LeanGz.Core.Inflate
