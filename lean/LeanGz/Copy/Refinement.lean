-- SPDX-License-Identifier: MIT
import LeanGz.Copy.Impl
import LeanGz.Copy.Spec
import LeanGz.Memory.Refinement

/-!
# What the copies leave

`copyInput_ends`: the bytes of the input, in their place. `copyBack_ends`: every byte is the one
`distance` before it. That determines the match, however the bytes got there. Both say that no other
byte changed, that nothing was read back that was not there, and how many rounds it took.
-/

namespace LeanGz.Core

variable {n c w : UInt64}

/-- From `m` to `m'` the output was written from `o` to before `o'`, in at most `k` rounds. -/
structure Wrote (m m' : Mem n c w) (k o o' : Nat) : Prop where
  /-- The rounds. -/
  rounds : m'.rounds ≤ m.rounds + k
  /-- It is the same call. -/
  before : m'.before = m.before
  /-- The work area is as it was. -/
  work : m'.now.work = m.now.work
  /-- No byte was read back that was not there, and none is left out. -/
  backed : ∀ first, Backed first o m.log → Backed first o' m'.log
  /-- The other bytes are what they were. -/
  same : ∀ p, p < o ∨ o' ≤ p → m'.now.output p = m.now.output p

theorem Wrote.none (m : Mem n c w) (o : Nat) : Wrote m m 0 o o :=
  ⟨Nat.le_refl _, rfl, rfl, fun _ h => h, fun _ _ => rfl⟩

/-- One store more, of `length` bytes from `start`, in `j` rounds. The bytes are `byte`'s. -/
structure Piece (m m' : Mem n c w) (j b start length : Nat) (byte : Nat → UInt8) : Prop where
  /-- The rounds. -/
  rounds : m'.rounds = m.rounds + j
  /-- It is the same call. -/
  before : m'.before = m.before
  /-- The work area is as it was. -/
  work : m'.now.work = m.now.work
  /-- The output has the bytes. -/
  output : ∀ p, m'.now.output p = if start ≤ p ∧ p < start + length then byte p else m.now.output p
  /-- With the bytes to before `b`, those of the store are there too. -/
  backed : ∀ first, Backed first b m.log → Backed first (start + length) m'.log

theorem Wrote.piece {m m1 m2 : Mem n c w} {k j o b start length : Nat} {byte : Nat → UInt8}
    (h : Wrote m m1 k o b) (h' : Piece m1 m2 j b start length byte) (h1 : o ≤ start)
    (h2 : b ≤ start + length) : Wrote m m2 (k + j) o (start + length) where
  rounds := by rw [h'.rounds]; have := h.rounds; omega
  before := h'.before.trans h.before
  work := h'.work.trans h.work
  backed first hb := h'.backed first (h.backed first hb)
  same p hp := by rw [h'.output, ite_eq_right (by omega)]; exact h.same p (by omega)

/-! ## From the input -/

/-- `Wrote`, and the bytes are those of the input from `i`. -/
structure FromInput (input : List UInt8) (m m' : Mem n c w) (k i o o' : Nat) : Prop
    extends Wrote m m' k o o' where
  /-- The bytes. -/
  bytes : ∀ p, o ≤ p → p < o' → m'.now.output p = input.getD (i + (p - o)) 0

theorem FromInput.piece {input : List UInt8} {m m1 m2 : Mem n c w} {k i o b length : Nat}
    (h : FromInput input m m1 k i o b) (ho : o ≤ b)
    (h' : Piece m1 m2 1 b b length fun p => input.getD (i + (b - o) + (p - b)) 0) :
    FromInput input m m2 (k + 1) i o (b + length) where
  toWrote := h.toWrote.piece h' ho (Nat.le_add_right _ _)
  bytes p h1 h2 := by
    rw [h'.output]
    split
    · next e => congr 1; omega
    · exact h.bytes p h1 (by omega)

theorem copyWords_ends (t : Input n) (out : Output c) (count i o : UInt64) (m : Mem n c w) (h) :
    FromInput t.bytes m (copyWords t out count i o m h) count.toNat i.toNat o.toNat
      (o.toNat + 8 * count.toNat) := by
  unfold copyWords
  refine loop_rule (fun left i' o' _ _ m' => ∃ k, k + left.toNat = count.toNat ∧
      i'.toNat = i.toNat + 8 * k ∧ o'.toNat = o.toNat + 8 * k ∧
      FromInput t.bytes m m' k i.toNat o.toNat (o.toNat + 8 * k))
    (fun m' => FromInput t.bytes m m' count.toNat i.toNat o.toNat (o.toNat + 8 * count.toNat))
    ?_ ?_ h ⟨0, Nat.zero_add _, rfl, rfl, .none _ _, fun p h1 h2 => absurd h2 (Nat.not_lt.mpr h1)⟩
  · rintro left i' o' _ _ m' h0 hf ⟨k, hk, hi, ho, hc⟩
    have e := toNat_pred h0
    have := n.toNat_lt
    have := c.toNat_lt
    obtain ⟨h1, h2⟩ := hf
    refine ⟨k + 1, by omega, ?_, ?_, ?_⟩
    · rw [toNat_add_of_le (z := n) (by simp only [UInt64.reduceToNat]; omega)]
      simp only [UInt64.reduceToNat]; omega
    · rw [toNat_add_of_le (z := c) (by simp only [UInt64.reduceToNat]; omega)]
      simp only [UInt64.reduceToNat]; omega
    · refine hc.piece (length := 8) (Nat.le_add_right _ _) ⟨by simp, by simp, by simp, fun p => ?_, fun _ hb => ?_⟩
      · exact putWord_inputWord _ _ t out i' o' (by omega) ho _ _ (by simp) p
      · simp only [Mem.log_putWord, Mem.log_noteInput, Mem.log_tick]
        exact ((hb.other _ (by simp)).store _ 8 (by omega) (by omega))
  · rintro i' o' _ _ m' _ ⟨k, hk, _, _, hc⟩
    simp only [UInt64.toNat_zero, Nat.add_zero] at hk
    exact hk ▸ hc

theorem copyBytes_ends (t : Input n) (out : Output c) (count i o : UInt64) (m : Mem n c w) (h) :
    FromInput t.bytes m (copyBytes t out count i o m h) count.toNat i.toNat o.toNat
      (o.toNat + count.toNat) := by
  unfold copyBytes
  refine loop_rule (fun left i' o' _ _ m' => ∃ k, k + left.toNat = count.toNat ∧
      i'.toNat = i.toNat + k ∧ o'.toNat = o.toNat + k ∧
      FromInput t.bytes m m' k i.toNat o.toNat (o.toNat + k))
    (fun m' => FromInput t.bytes m m' count.toNat i.toNat o.toNat (o.toNat + count.toNat))
    ?_ ?_ h ⟨0, Nat.zero_add _, rfl, rfl, .none _ _, fun p h1 h2 => absurd h2 (Nat.not_lt.mpr h1)⟩
  · rintro left i' o' _ _ m' h0 hf ⟨k, hk, hi, ho, hc⟩
    have e := toNat_pred h0
    have := n.toNat_lt
    have := c.toNat_lt
    obtain ⟨h1, h2⟩ := hf
    refine ⟨k + 1, by omega, ?_, ?_, ?_⟩
    · rw [toNat_add_of_le (z := n) (by simp only [UInt64.reduceToNat]; omega)]
      simp only [UInt64.reduceToNat]; omega
    · rw [toNat_add_of_le (z := c) (by simp only [UInt64.reduceToNat]; omega)]
      simp only [UInt64.reduceToNat]; omega
    · refine hc.piece (length := 1) (Nat.le_add_right _ _) ⟨by simp, by simp, by simp, fun p => ?_, fun _ hb => ?_⟩
      · exact putByte_inputByte _ _ t out i' o' (by omega) ho _ _ (by simp) p
      · simp only [Mem.log_putByte, Mem.log_noteInput, Mem.log_tick]
        exact ((hb.other _ (by simp)).store _ 1 (by omega) (by omega))
  · rintro i' o' _ _ m' _ ⟨k, hk, _, _, hc⟩
    simp only [UInt64.toNat_zero, Nat.add_zero] at hk
    exact hk ▸ hc

/-- **A stored block's bytes.** -/
theorem copyInput_ends (t : Input n) (out : Output c) (count i o : UInt64) (m : Mem n c w) (h) :
    FromInput t.bytes m (copyInput t out count i o m h) count.toNat i.toNat o.toNat
      (o.toNat + count.toNat) := by
  have hs := split8 count
  have hw := whole count
  have ei : (i + (count - (count &&& 7))).toNat = i.toNat + 8 * (count >>> 3).toNat := by
    rw [toNat_add_of_le (z := n) (by omega)]; omega
  have eo : (o + (count - (count &&& 7))).toNat = o.toNat + 8 * (count >>> 3).toNat := by
    rw [toNat_add_of_le (z := c) (by omega)]; omega
  unfold copyInput
  have a := copyWords_ends t out (count >>> 3) i o m (by constructor <;> omega)
  have b := copyBytes_ends t out (count &&& 7) (i + (count - (count &&& 7)))
    (o + (count - (count &&& 7))) (copyWords t out (count >>> 3) i o m (by constructor <;> omega))
    (by constructor <;> omega)
  dsimp only
  generalize copyWords t out (count >>> 3) i o m _ = m1 at a b ⊢
  generalize copyBytes t out (count &&& 7) _ _ m1 _ = m2 at b ⊢
  rw [ei, eo] at b
  refine ⟨⟨?_, b.before.trans a.before, b.work.trans a.work, fun f hf => ?_, fun p hp => ?_⟩,
    fun p h1 h2 => ?_⟩
  · have := a.rounds; have := b.rounds; omega
  · rw [show o.toNat + count.toNat = o.toNat + 8 * (count >>> 3).toNat + (count &&& 7).toNat by omega]
    exact b.backed f (a.backed f hf)
  · rw [b.same p (by omega), a.same p (by omega)]
  · by_cases hp : p < o.toNat + 8 * (count >>> 3).toNat
    · rw [b.same p (.inl hp)]; exact a.bytes p h1 hp
    · rw [b.bytes p (by omega) (by omega)]; congr 1; omega

/-! ## From the output -/

/-- `Wrote`, and every byte is the one `d` before it. -/
structure Repeated (m m' : Mem n c w) (d k o o' : Nat) : Prop extends Wrote m m' k o o' where
  /-- The bytes. -/
  bytes : ∀ p, o ≤ p → p < o' → m'.now.output p = m'.now.output (p - d)

theorem Repeated.none (m : Mem n c w) (d o : Nat) : Repeated m m d 0 o o :=
  ⟨.none _ _, fun _ h1 h2 => absurd h2 (Nat.not_lt.mpr h1)⟩

/-- A store of bytes that were loaded from `d` back. They may be there already. -/
theorem Repeated.piece {m m1 m2 : Mem n c w} {d k j o b start length : Nat} (hd : d ≤ o)
    (h : Repeated m m1 d k o b) (h1 : o ≤ start) (h2 : b ≤ start + length) (h3 : start ≤ b)
    (h4 : length ≤ d) (h' : Piece m1 m2 j b start length fun p => m1.now.output (p - d)) :
    Repeated m m2 d (k + j) o (start + length) where
  toWrote := h.toWrote.piece h' h1 h2
  bytes p p1 p2 := by
    have old : ∀ q, q < b → m2.now.output q = m1.now.output q := fun q hq => by
      rw [h'.output]
      split
      · exact (h.bytes q (by omega) hq).symm
      · rfl
    by_cases hp : p < b
    · rw [old p hp, old (p - d) (by omega)]; exact h.bytes p p1 hp
    · rw [old (p - d) (by omega), h'.output, ite_eq_left (by omega)]

theorem toNat_ofNat_byte (b : UInt8) (k : Nat) :
    UInt8.ofNat (b.toUInt64.toNat / 256 ^ k) = if k = 0 then b else 0 := by
  have hb := b.toNat_lt
  rw [UInt8.toNat_toUInt64]
  split
  · next e => rw [e]; simp
  · next e =>
    rw [Nat.div_eq_of_lt (Nat.lt_of_lt_of_le hb (by
      show 256 ^ 1 ≤ _
      exact Nat.pow_le_pow_right (by decide) (by omega)))]
    rfl

/-- Byte `k` of a word that was loaded from the output. -/
theorem outputWord_byte (m : Mem n c w) (out : Output c) (i : UInt64) (h) {k : Nat} (hk : k < 8) :
    UInt8.ofNat ((m.outputWord out i h).toNat / 256 ^ k) = m.now.output (i.toNat + k) := by
  have small : littleEndian ((List.range 8).map fun k => m.now.output (i.toNat + k)) < 2 ^ 64 :=
    Nat.lt_of_lt_of_le (littleEndian_lt _) (by simp)
  rw [Mem.outputWord, UInt64.toNat_ofNat_of_lt' small, littleEndian_byte, List.getD_eq_getElem?_getD]
  simp [hk]

/-- The bytes of a word that was shifted. -/
theorem shifted_byte (v s : UInt64) {a : Nat} (hs : s.toNat = 8 * a) (ha : a < 8) (k : Nat) :
    UInt8.ofNat ((v >>> s).toNat / 256 ^ k) = UInt8.ofNat (v.toNat / 256 ^ (a + k)) := by
  rw [UInt64.toNat_shiftRight, Nat.mod_eq_of_lt (by omega), Nat.shiftRight_eq_div_pow, hs,
    Nat.pow_mul, Nat.div_div_eq_div_mul, ← Nat.pow_add]

theorem eight_times {x : UInt64} (h : x.toNat < 8) : (x <<< 3).toNat = 8 * x.toNat := by
  rw [UInt64.toNat_shiftLeft, show (3 : UInt64).toNat % 64 = 3 from rfl, Nat.shiftLeft_eq,
    Nat.mod_eq_of_lt (by omega)]
  omega

theorem putHalf_piece (m : Mem n c w) (out : Output c) (x v : UInt64) (h) {b start : Nat}
    {byte : Nat → UInt8} (hx : x.toNat = start) (hb : start ≤ b)
    (hv : ∀ k, k < 4 → UInt8.ofNat (v.toNat / 256 ^ k) = byte (start + k)) :
    Piece m (m.putHalf out x v h) 0 b start 4 byte := by
  subst hx
  refine ⟨by simp, by simp, by simp, fun p => ?_, fun _ h => by
    rw [Mem.log_putHalf]; exact h.store _ _ hb (by omega)⟩
  simp only [Mem.putHalf, Mem.now_of, Record.stored]
  split
  · rw [hv _ (by omega)]; congr 1; omega
  · rfl

theorem putByte_piece (m : Mem n c w) (out : Output c) (x v : UInt64) (h) {b start : Nat}
    {byte : Nat → UInt8} (hx : x.toNat = start) (hb : start ≤ b)
    (hv : UInt8.ofNat (v.toNat / 256 ^ 0) = byte start) :
    Piece m (m.putByte out x v h) 0 b start 1 byte := by
  subst hx
  refine ⟨by simp, by simp, by simp, fun p => ?_, fun _ h => by
    rw [Mem.log_putByte]; exact h.store _ _ hb (by omega)⟩
  simp only [Mem.putByte, Mem.now_of, Record.stored]
  split
  · rw [show p = x.toNat by omega, ← hv]; simp
  · rfl

theorem copyFew_ends (out : Output c) (o distance count : UInt64) (m : Mem n c w) (hd h0 hc)
    (h8 : count.toNat < 8) :
    Repeated m (copyFew out o distance count m hd h0 hc) distance.toNat 0 o.toNat
      (o.toNat + count.toNat) := by
  have es := sub_toNat hd.2
  have fits : (o - distance).toNat + (8 : UInt64).toNat ≤ c.toNat := by
    simp only [UInt64.reduceToNat]; omega
  have base : Repeated m (m.noteOutput (o - distance) 8 fits) distance.toNat 0 o.toNat o.toNat :=
    ⟨⟨Nat.le_of_eq (Mem.rounds_noteOutput ..), by simp, by simp, fun _ hb => by
        rw [Mem.log_noteOutput]; exact hb.load _ _ (by simp only [UInt64.reduceToNat]; omega),
      fun _ _ => by simp⟩, fun _ h1 h2 => absurd h2 (Nat.not_lt.mpr h1)⟩
  unfold copyFew Mem.withOutputWord
  dsimp only
  generalize hv : (m.noteOutput (o - distance) 8 fits).outputWord out (o - distance) (Mem.head_noteOutput ..) = v
  have byte : ∀ k, k < 8 →
      UInt8.ofNat (v.toNat / 256 ^ k) = m.now.output ((o - distance).toNat + k) :=
    fun k hk => by rw [← hv, outputWord_byte _ _ _ _ hk, Mem.now_noteOutput]
  generalize m.noteOutput (o - distance) 8 _ = m1 at base ⊢
  -- The bytes of the word are the ones that a piece needs.
  have at_ : ∀ {m2 : Mem n c w} {b : Nat} (a k : Nat), Repeated m m2 distance.toNat 0 o.toNat b →
      a + k < 8 → UInt8.ofNat (v.toNat / 256 ^ (a + k)) =
        m2.now.output (o.toNat + a + k - distance.toNat) := by
    intro m2 b a k h2 h
    rw [byte _ h, es, h2.same _ (by omega)]
    congr 1; omega
  split
  · next h4 =>
    have h4 : 4 ≤ count.toNat := h4
    have e4 : (count - 4).toNat = count.toNat - 4 := sub_toNat (y := 4) h4
    have eo : (o + (count - 4)).toNat = o.toNat + (count.toNat - 4) := by
      rw [toNat_add_of_le (z := c) (by omega), e4]
    have a := base.piece hd.2 (Nat.le_refl _) (Nat.le_add_right _ _) (Nat.le_refl _) (by omega)
      (putHalf_piece m1 out o v (by omega) rfl (Nat.le_refl _) fun k hk => by
        have := at_ 0 k base (by omega); rwa [Nat.zero_add] at this)
    have b := a.piece hd.2 (Nat.le_add_right _ _) (by omega) (by omega) (by omega)
      (putHalf_piece _ out (o + (count - 4)) (v >>> ((count - 4) <<< 3)) (by omega) eo (by omega)
        fun k hk => by
          rw [shifted_byte v _ (a := count.toNat - 4) (by rw [eight_times (by omega), e4]) (by omega)]
          exact at_ _ k a (by omega))
    have e : o.toNat + (count.toNat - 4) + 4 = o.toNat + count.toNat := by omega
    exact e ▸ b
  · next h4 =>
    have h4 : count.toNat < 4 := Nat.lt_of_not_le h4
    have e1 : (count - 1).toNat = count.toNat - 1 := sub_toNat (y := 1) h0
    have e2 : (count >>> 1).toNat = count.toNat / 2 := by
      rw [UInt64.toNat_shiftRight]; exact Nat.shiftRight_eq_div_pow _ 1
    have eo1 : (o + (count - 1)).toNat = o.toNat + (count.toNat - 1) := by
      rw [toNat_add_of_le (z := c) (by omega), e1]
    have eo2 : (o + (count >>> 1)).toNat = o.toNat + count.toNat / 2 := by
      rw [toNat_add_of_le (z := c) (by omega), e2]
    have a := base.piece hd.2 (Nat.le_refl _) (Nat.le_add_right _ _) (Nat.le_refl _) (by omega)
      (putByte_piece m1 out o v (by omega) rfl (Nat.le_refl _) (at_ 0 0 base (by omega)))
    have b := a.piece hd.2 (Nat.le_add_right _ _) (by omega) (by omega) (by omega)
      (putByte_piece _ out (o + (count >>> 1)) (v >>> ((count >>> 1) <<< 3)) (by omega) eo2 (by omega)
        (by
          rw [shifted_byte v _ (a := count.toNat / 2) (by rw [eight_times (by omega), e2]) (by omega)]
          exact at_ _ 0 a (by omega)))
    have d := b.piece hd.2 (Nat.le_add_right _ _) (by omega) (by omega) (by omega)
      (putByte_piece _ out (o + (count - 1)) (v >>> ((count - 1) <<< 3)) (by omega) eo1 (by omega)
        (by
          rw [shifted_byte v _ (a := count.toNat - 1) (by rw [eight_times (by omega), e1]) (by omega)]
          exact at_ _ 0 b (by omega)))
    have e : o.toNat + (count.toNat - 1) + 1 = o.toNat + count.toNat := by omega
    exact e ▸ d

/-- A word that is loaded and stored. -/
theorem word_piece (m m' : Mem n c w) (out : Output c) (src to : UInt64) (h1 h2 h3)
    {b d start : Nat} (hx : to.toNat = start) (hs : src.toNat + d = start) (hb : start ≤ b) (hsrc : src.toNat + 8 ≤ b)
    (hm : m' = m.noteOutput src 8 h1) {m0 : Mem n c w} (h0 : m.now = m0.now) :
    Piece m (m'.putWord out to (m'.outputWord out src h2) h3) 0 b start 8
      fun p => m0.now.output (p - d) := by
  subst hm hx
  refine ⟨by simp, by simp, by simp, fun p => ?_, fun _ hb' => ?_⟩
  · simp only [Mem.putWord, Mem.now_of, Record.stored]
    split
    · rw [outputWord_byte _ _ _ _ (by omega)]
      rw [Mem.now_noteOutput, h0]
      congr 1; omega
    · exact congrFun (congrArg Memory.output (Mem.now_noteOutput ..)) p
  · rw [Mem.log_putWord, Mem.log_noteOutput]
    exact (hb'.load _ _ hsrc).store _ _ hb (by omega)

/-- Counts a round before a store. -/
theorem Piece.tick {m m' : Mem n c w} {b start length : Nat} {byte : Nat → UInt8}
    (h : Piece m.tick m' 0 b start length byte) : Piece m m' 1 b start length byte :=
  ⟨by rw [h.rounds, Mem.rounds_tick], by rw [h.before, Mem.before_tick], by rw [h.work, Mem.now_tick],
    fun p => by rw [h.output p, Mem.now_tick], fun o hb => h.backed o (by rw [Mem.log_tick]; exact hb)⟩

theorem copyFar_ends (out : Output c) (o distance count : UInt64) (m : Mem n c w) (hd hc) :
    Repeated m (copyFar out o distance count m hd hc) distance.toNat (count.toNat / 8) o.toNat
      (o.toNat + count.toNat) := by
  unfold copyFar
  split
  · next h8 =>
    have h8 : 8 ≤ count.toNat := h8
    have hs := split8 count
    have hd1 := sub_toNat hd.2
    have e8 : (count - 8).toNat = count.toNat - 8 := sub_toNat (y := 8) h8
    have := c.toNat_lt
    have words : ∀ m' : Mem n c w,
        m' = loop (Back c 8) (count >>> 3) (o - distance) o 0 0 m (by constructor <;> omega)
          (fun left src to _ _ m h0 h =>
            have := toNat_pred h0
            m.withOutputWord out src (by obtain ⟨_, _⟩ := h; omega) fun v m =>
            .again (src + 8) (to + 8) 0 0 (m.putWord out to v (by obtain ⟨_, _⟩ := h; omega))
              (Back.next (size := 8) h0 h)) (fun _ _ _ _ m _ => m) →
        Repeated m m' distance.toNat (count >>> 3).toNat o.toNat
          (o.toNat + 8 * (count >>> 3).toNat) := by
      rintro _ rfl
      refine loop_rule (fun left src to _ _ m' => ∃ k, k + left.toNat = (count >>> 3).toNat ∧
          src.toNat + distance.toNat = to.toNat ∧ to.toNat = o.toNat + 8 * k ∧
          Repeated m m' distance.toNat k o.toNat (o.toNat + 8 * k))
        (fun m' => Repeated m m' distance.toNat (count >>> 3).toNat o.toNat
          (o.toNat + 8 * (count >>> 3).toNat)) ?_ ?_ _
        ⟨0, Nat.zero_add _, by omega, rfl, .none _ _ _⟩
      · rintro left src to _ _ m' h0 hf ⟨k, hk, hs, ho, hr⟩
        have e := toNat_pred h0
        obtain ⟨h1, h2⟩ := hf
        refine ⟨k + 1, by omega, ?_, ?_, ?_⟩
        · rw [toNat_add_of_le (z := c) (by simp only [UInt64.reduceToNat]; omega),
            toNat_add_of_le (z := c) (by simp only [UInt64.reduceToNat]; omega)]
          simp only [UInt64.reduceToNat]; omega
        · rw [toNat_add_of_le (z := c) (by simp only [UInt64.reduceToNat]; omega)]
          simp only [UInt64.reduceToNat]; omega
        · have p := word_piece m'.tick _ out src to (by simp only [UInt64.reduceToNat]; omega) (Mem.head_noteOutput ..)
            (by omega) (b := o.toNat + 8 * k) (d := distance.toNat) ho (by omega) (Nat.le_refl _)
            (by omega) rfl (m'.now_tick)
          exact (hr.piece hd.2 (Nat.le_add_right _ _) (Nat.le_add_right _ _) (Nat.le_refl _) hd.1 p.tick :)
      · rintro _ _ _ _ m' _ ⟨k, hk, _, _, hr⟩
        simp only [UInt64.toNat_zero, Nat.add_zero] at hk
        exact hk ▸ hr
    have ek : (count >>> 3).toNat = count.toNat / 8 := by
      rw [UInt64.toNat_shiftRight]; exact Nat.shiftRight_eq_div_pow _ 3
    have words := words _ rfl
    dsimp only
    generalize loop (Back c 8) _ _ _ _ _ _ _ _ _ = m1 at words ⊢
    rw [ek] at words
    split
    · next h7 =>
      have : (count &&& 7).toNat = 0 := by rw [h7]; rfl
      rwa [show o.toNat + 8 * (count.toNat / 8) = o.toNat + count.toNat by omega] at words
    · have e1 : (o + (count - 8)).toNat = o.toNat + (count.toNat - 8) := by
        rw [toNat_add_of_le (z := c) (by omega), e8]
      have e2 : (o + (count - 8) - distance).toNat =
          o.toNat + (count.toNat - 8) - distance.toNat := by rw [sub_toNat (by omega), e1]
      have p := word_piece m1 _ out (o + (count - 8) - distance) (o + (count - 8))
        (by rw [e2]; simp only [UInt64.reduceToNat]; omega) (Mem.head_noteOutput ..) (by omega)
        (b := o.toNat + 8 * (count.toNat / 8)) (d := distance.toNat) e1 (by omega) (by omega)
        (by omega) rfl rfl
      have r := words.piece hd.2 (by omega) (by omega) (by omega) hd.1 p
      rwa [show o.toNat + (count.toNat - 8) + 8 = o.toNat + count.toNat by omega] at r
  · next h8 =>
    have h8 : count.toNat < 8 := Nat.lt_of_not_le h8
    rw [Nat.div_eq_of_lt h8]
    split
    · next h0 => subst h0; exact .none _ _ _
    · exact copyFew_ends out o distance count m hd _ hc h8

theorem copyNear_ends (out : Output c) (o distance count : UInt64) (m : Mem n c w) (hd hc) :
    Repeated m (copyNear out o distance count m hd hc) distance.toNat count.toNat o.toNat
      (o.toNat + count.toNat) := by
  have hd1 := sub_toNat hd.2
  have := c.toNat_lt
  unfold copyNear
  refine loop_rule (fun left src to _ _ m' => ∃ k, k + left.toNat = count.toNat ∧
      src.toNat + distance.toNat = to.toNat ∧ to.toNat = o.toNat + k ∧
      Repeated m m' distance.toNat k o.toNat (o.toNat + k))
    (fun m' => Repeated m m' distance.toNat count.toNat o.toNat (o.toNat + count.toNat)) ?_ ?_ _
    ⟨0, Nat.zero_add _, by omega, rfl, .none _ _ _⟩
  · rintro left src to _ _ m' h0 hf ⟨k, hk, hs, ho, hr⟩
    have e := toNat_pred h0
    obtain ⟨h1, h2⟩ := hf
    refine ⟨k + 1, by omega, ?_, ?_, ?_⟩
    · rw [toNat_add_of_le (z := c) (by simp only [UInt64.reduceToNat]; omega),
        toNat_add_of_le (z := c) (by simp only [UInt64.reduceToNat]; omega)]
      simp only [UInt64.reduceToNat]; omega
    · rw [toNat_add_of_le (z := c) (by simp only [UInt64.reduceToNat]; omega)]
      simp only [UInt64.reduceToNat]; omega
    · refine hr.piece (start := o.toNat + k) (length := 1) hd.2 (Nat.le_add_right _ _)
        (Nat.le_add_right _ _) (Nat.le_refl _) hd.1 ⟨by simp, by simp, by simp, fun p => ?_, fun _ hb => ?_⟩
      · simp only [Mem.putByte, Mem.now_of, Record.stored, Mem.outputByte, ← ho]
        split
        · simp only [UInt8.toUInt8_toUInt64, Mem.now_noteOutput, Mem.now_tick]
          congr 1; omega
        · exact congrFun (congrArg Memory.output ((Mem.now_noteOutput ..).trans m'.now_tick)) p
      · rw [Mem.log_putByte, Mem.log_noteOutput, Mem.log_tick]
        exact (hb.load _ _ (by simp only [UInt64.reduceToNat]; omega)).store _ _ (by omega) (by omega)
  · rintro _ _ _ _ m' _ ⟨k, hk, _, _, hr⟩
    simp only [UInt64.toNat_zero, Nat.add_zero] at hk
    exact hk ▸ hr

/-- What repeats from a multiple of `d` back, after a first part that repeats from `d` back, repeats
from `d` back as well. -/
theorem repeats_of_multiple {f : Nat → UInt8} {o d j a stop : Nat} (hj : 1 ≤ j) (hd : d ≤ o)
    (hja : j * d ≤ a + d) (near : ∀ p, o ≤ p → p < o + a → f p = f (p - d))
    (far : ∀ p, o + a ≤ p → p < stop → f p = f (p - j * d)) :
    ∀ p, o ≤ p → p < stop → f p = f (p - d) := by
  intro p
  induction p using Nat.strongRecOn with
  | _ p ih =>
    intro h1 h2
    by_cases hp : p < o + a
    · exact near p h1 hp
    · rw [far p (by omega) h2]
      have chain : ∀ i, i + 1 ≤ j → f (p - d) = f (p - (i + 1) * d) := by
        intro i
        induction i with
        | zero => intro _; rw [Nat.zero_add, Nat.one_mul]
        | succ i ihi =>
          intro hi
          have h3 : (i + 2) * d ≤ j * d := Nat.mul_le_mul_right _ hi
          rw [show (i + 2) * d = (i + 1) * d + d by rw [Nat.succ_mul (i + 1)]] at h3
          have h4 : (i + 1) * d = i * d + d := Nat.succ_mul _ _
          have h5 : (i + 1 + 1) * d = (i + 1) * d + d := Nat.succ_mul _ _
          rw [ihi (by omega)]
          by_cases h0 : d = 0
          · subst h0; simp
          · rw [ih (p - (i + 1) * d) (by omega) (by omega) (by omega), h5, Nat.sub_sub]
      have := chain (j - 1) (by omega)
      rw [Nat.sub_add_cancel hj] at this
      exact this.symm

/-- **A match.** Every byte is the one `distance` before it. -/
theorem copyBack_ends (out : Output c) (o distance count : UInt64) (m : Mem n c w) (hd hc) :
    Repeated m (copyBack out o distance count m hd hc) distance.toNat count.toNat o.toNat
      (o.toNat + count.toNat) := by
  unfold copyBack
  split
  · next h =>
    have r := copyFar_ends out o distance count m ⟨h, hd.2⟩ hc
    exact { r with rounds := by have := r.rounds; omega }
  · next h =>
    have h : distance.toNat < 8 := Nat.lt_of_not_le h
    have hm := multiple_bounds distance hd.1 h
    split
    · exact copyNear_ends out o distance count m hd hc
    · next h8 =>
      have h8 : 8 < count.toNat := Nat.lt_of_not_le h8
      have e8 : (count - 8).toNat = count.toNat - 8 := sub_toNat (y := 8) (Nat.le_of_lt h8)
      have r8 : (8 : UInt64).toNat = 8 := rfl
      have e : (o + 8).toNat = o.toNat + 8 := toNat_add_of_le (z := c) (by omega)
      have a := copyNear_ends out o distance 8 m hd (by omega)
      have b := copyFar_ends out (o + 8) (multiple distance) (count - 8)
        (copyNear out o distance 8 m hd (by omega)) (by omega) (by omega)
      dsimp only
      generalize copyNear out o distance 8 m _ _ = m1 at a b ⊢
      generalize copyFar out (o + 8) _ _ m1 _ _ = m2 at b ⊢
      rw [e, e8, show o.toNat + 8 + (count.toNat - 8) = o.toNat + count.toNat by omega] at b
      rw [r8] at a
      obtain ⟨j, hj⟩ := Nat.dvd_of_mod_eq_zero hm.2.2
      have hj1 : 1 ≤ j := Nat.one_le_iff_ne_zero.mpr fun e => by subst e; omega
      rw [Nat.mul_comm] at hj
      refine ⟨⟨?_, b.before.trans a.before, b.work.trans a.work, fun f hf => b.backed f (a.backed f hf),
        fun p hp => by rw [b.same p (by omega), a.same p (by omega)]⟩, ?_⟩
      · have := a.rounds; have := b.rounds; omega
      · refine repeats_of_multiple (a := 8) hj1 hd.2 (by omega) (fun p h1 h2 => ?_) (fun p h1 h2 => ?_)
        · rw [b.same p (by omega), b.same (p - distance.toNat) (by omega)]; exact a.bytes p h1 h2
        · rw [← hj]; exact b.bytes p h1 h2

end LeanGz.Core

/-! ## What the specification's match is -/

namespace LeanGz

theorem copyMatch_size (out : Array UInt8) (distance length : Nat) :
    (copyMatch out distance length).size = out.size + length := by
  induction length generalizing out with
  | zero => rfl
  | succ n ih => simp only [copyMatch, ih, Array.size_push]; omega

/-- `b` starts with the bytes of `a`. -/
def Extends (a b : Array UInt8) : Prop :=
  a.size ≤ b.size ∧ ∀ p, p < a.size → b.getD p 0 = a.getD p 0

theorem Extends.refl (a : Array UInt8) : Extends a a := ⟨Nat.le_refl _, fun _ _ => rfl⟩

theorem Extends.trans {a b d : Array UInt8} (h : Extends a b) (h' : Extends b d) : Extends a d :=
  ⟨Nat.le_trans h.1 h'.1, fun p hp => (h'.2 p (Nat.lt_of_lt_of_le hp h.1)).trans (h.2 p hp)⟩

theorem getD_push (a : Array UInt8) (x : UInt8) (p : Nat) :
    (a.push x).getD p 0 = if p = a.size then x else a.getD p 0 := by
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_push]
  split <;> rfl

theorem getD_append (a : Array UInt8) (l : List UInt8) (p : Nat) :
    (a ++ l.toArray).getD p 0 = if p < a.size then a.getD p 0 else l.getD (p - a.size) 0 := by
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_append, List.getElem?_toArray,
    List.getD_eq_getElem?_getD]
  split <;> rfl

theorem Extends.push (a : Array UInt8) (x : UInt8) : Extends a (a.push x) :=
  ⟨by simp, fun p hp => by rw [getD_push, ite_eq_right (Nat.ne_of_lt hp)]⟩

theorem Extends.append (a : Array UInt8) (l : List UInt8) : Extends a (a ++ l.toArray) :=
  ⟨by simp, fun p hp => by rw [getD_append, ite_eq_left hp]⟩

theorem Extends.copyMatch (out : Array UInt8) (distance length : Nat) :
    Extends out (copyMatch out distance length) := by
  induction length generalizing out with
  | zero => exact .refl _
  | succ length ih => exact (Extends.push _ _).trans (ih _)

theorem copyMatch_add (out : Array UInt8) (distance a b : Nat) :
    copyMatch (copyMatch out distance a) distance b = copyMatch out distance (a + b) := by
  induction a generalizing out with
  | zero => rw [Nat.zero_add]; rfl
  | succ a ih => rw [Nat.succ_add]; exact ih _

/-- What repeats from `distance` back is the match. -/
theorem copyMatch_unique (out : Array UInt8) {distance length : Nat} (f : Nat → UInt8)
    (h1 : 1 ≤ distance) (h2 : distance ≤ out.size) (old : ∀ p, p < out.size → f p = out.getD p 0)
    (new : ∀ p, out.size ≤ p → p < out.size + length → f p = f (p - distance)) :
    ∀ p, p < out.size + length → f p = (copyMatch out distance length).getD p 0 := by
  induction length generalizing out with
  | zero => exact old
  | succ length ih =>
    have hs : (out.push (out.getD (out.size - distance) 0)).size = out.size + 1 := Array.size_push _
    intro p hp
    refine ih (out.push (out.getD (out.size - distance) 0)) (by omega) (fun q hq => ?_)
      (fun q hq hq' => new q (by omega) (by omega)) p (by omega)
    rw [getD_push]
    split
    · next e => rw [new q (by omega) (by omega), e, old _ (by omega)]
    · exact old q (by omega)

end LeanGz

/-! ## What a call began with -/

namespace LeanGz.Core

variable {n c w : UInt64} {α : Type} {b : Memory} {Q : α → Prop} {m : Mem n c w}

theorem copyWords_from (hm : m.before = b) (t : Input n) (out : Output c) (count i o : UInt64) (h) :
    (copyWords t out count i o m h).before = b := by
  refine loop_from (Q := Began b) hm h ?_ ?_ <;> unchanged

theorem copyBytes_from (hm : m.before = b) (t : Input n) (out : Output c) (count i o : UInt64) (h) :
    (copyBytes t out count i o m h).before = b := by
  refine loop_from (Q := Began b) hm h ?_ ?_ <;> unchanged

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
    · refine loop_from (Q := Began b) hm _ ?_ ?_ <;> unchanged
    · simp only [Mem.withOutputWord, Mem.before_putWord, Mem.before_noteOutput]
      refine loop_from (Q := Began b) hm _ ?_ ?_ <;> unchanged
  · split
    · exact hm
    · exact copyFew_from hm ..

theorem copyNear_from (hm : m.before = b) (out : Output c) (o distance count : UInt64) (hd hc) :
    (copyNear out o distance count m hd hc).before = b := by
  refine loop_from (Q := Began b) hm _ ?_ ?_ <;> unchanged

theorem copyBack_from (hm : m.before = b) (out : Output c) (o distance count : UInt64) (hd hc) :
    (copyBack out o distance count m hd hc).before = b := by
  unfold copyBack
  split
  · exact copyFar_from hm ..
  · dsimp only
    split
    · exact copyNear_from hm ..
    · exact copyFar_from (copyNear_from hm ..) ..

end LeanGz.Core
