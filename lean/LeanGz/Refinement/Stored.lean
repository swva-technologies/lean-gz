-- SPDX-License-Identifier: MIT
import LeanGz.Core.Stored
import LeanGz.Refinement.Calls
import LeanGz.Refinement.Memory
import LeanGz.Theorems.Stored

/-!
# The stored-block decoder does what its specification says

`stored_keeps` at the end: the core that runs keeps every promise of `Decoder.Keeps`.
-/

namespace LeanGz.Core.Stored

variable {n c : UInt64}

/-! ## Copying -/

/-- What copying `k` bytes from `i` in the input to `o` in the output does. -/
structure Copied (input : List UInt8) (i o k : Nat) (m m' : Mem n c 5) : Prop where
  /-- It leaves the work area alone. -/
  work : m'.now.work = m.now.work
  /-- It goes round at most once for each byte. -/
  rounds : m'.rounds ≤ m.rounds + k
  /-- The bytes are there, and no other byte changed. -/
  output : ∀ p, m'.now.output p =
    if o ≤ p ∧ p < o + k then input.getD (i + (p - o)) 0 else m.now.output p

theorem Copied.trans {input : List UInt8} {i o k k' : Nat} {m m1 m2 : Mem n c 5}
    (h : Copied input i o k m m1) (h' : Copied input (i + k) (o + k) k' m1 m2) :
    Copied input i o (k + k') m m2 where
  work := h'.work.trans h.work
  rounds := by have := h.rounds; have := h'.rounds; omega
  output p := by
    rw [h'.output, h.output]
    by_cases h1 : o ≤ p ∧ p < o + k
    · rw [if_neg (by omega), if_pos h1, if_pos (by omega)]
    · by_cases h2 : o + k ≤ p ∧ p < o + k + k'
      · rw [if_pos h2, if_pos (by omega)]; congr 1; omega
      · rw [if_neg h2, if_neg h1, if_neg (by omega)]

theorem Copied.at {input : List UInt8} {i i' o o' k : Nat} {m m' : Mem n c 5} (hi : i = i')
    (ho : o = o') (h : Copied input i o k m m') : Copied input i' o' k m m' := by
  subst hi ho; exact h

theorem Copied.zero (input : List UInt8) (i o : Nat) (m : Mem n c 5) : Copied input i o 0 m m :=
  ⟨rfl, Nat.le_refl _, fun p => by rw [if_neg (by omega)]⟩

/-- What the loops that copy know, beside `Fit`, after `k` of `total` bytes. -/
def Copying (input : List UInt8) (i o size total : Nat) (m : Mem n c 5) :
    UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → Mem n c 5 → Prop := fun left i' o' _ _ m' =>
  ∃ k, i'.toNat = i + k ∧ o'.toNat = o + k ∧ k + size * left.toNat = total ∧
    Copied input i o k m m'

theorem copyWords_copied (t : Input n) (out : Output c) (count i o : UInt64) (m : Mem n c 5)
    (h : Fit n c 8 count i o 0 0) :
    Copied t.bytes i.toNat o.toNat (8 * count.toNat) m (copyWords t out count i o m h) := by
  unfold copyWords
  refine loop_rule (Copying t.bytes i.toNat o.toNat 8 (8 * count.toNat) m) _ ?_ ?_ h
    ⟨0, rfl, rfl, Nat.zero_add _, .zero _ _ _ _⟩
  · rintro left i' o' _ _ m' h0 ⟨h1, h2⟩ ⟨k, hi, ho, hk, hc⟩
    have := toNat_pred h0
    have e8 : (8 : UInt64).toNat = 8 := rfl
    refine ⟨k + 8, ?_, ?_, by omega, hc.trans ⟨rfl, ?_, fun p => ?_⟩⟩
    · rw [toNat_add_of_le (z := n) (by omega)]; omega
    · rw [toNat_add_of_le (z := c) (by omega)]; omega
    · simp only [Mem.rounds_putWord, Mem.rounds_noteInput, Mem.rounds_tick]; omega
    · exact putWord_inputWord _ _ _ _ _ _ hi ho _ _ _
  · rintro i' o' _ _ m' _ ⟨k, _, _, hk, hc⟩
    rw [show k = 8 * count.toNat by simpa using hk] at hc; exact hc

theorem copyBytes_copied (t : Input n) (out : Output c) (count i o : UInt64) (m : Mem n c 5)
    (h : Fit n c 1 count i o 0 0) :
    Copied t.bytes i.toNat o.toNat count.toNat m (copyBytes t out count i o m h) := by
  unfold copyBytes
  refine loop_rule (Copying t.bytes i.toNat o.toNat 1 count.toNat m) _ ?_ ?_ h
    ⟨0, rfl, rfl, by omega, .zero _ _ _ _⟩
  · rintro left i' o' _ _ m' h0 ⟨h1, h2⟩ ⟨k, hi, ho, hk, hc⟩
    have := toNat_pred h0
    have e1 : (1 : UInt64).toNat = 1 := rfl
    refine ⟨k + 1, ?_, ?_, by omega, hc.trans ⟨rfl, ?_, fun p => ?_⟩⟩
    · rw [toNat_add_of_le (z := n) (by omega)]; omega
    · rw [toNat_add_of_le (z := c) (by omega)]; omega
    · simp only [Mem.rounds_putByte, Mem.rounds_noteInput, Mem.rounds_tick]; omega
    · exact putByte_inputByte _ _ _ _ _ _ hi ho _ _ _
  · rintro i' o' _ _ m' _ ⟨k, _, _, hk, hc⟩
    rw [show k = count.toNat by simpa using hk] at hc; exact hc

theorem copy_copied (t : Input n) (out : Output c) (count i o : UInt64) (m : Mem n c 5)
    (h : i.toNat + count.toNat ≤ n.toNat ∧ o.toNat + count.toNat ≤ c.toNat) :
    Copied t.bytes i.toNat o.toNat count.toNat m (copy t out count i o m h) := by
  have hs := split8 count
  have hw := whole count
  have a := copyWords_copied t out (count >>> 3) i o m (by constructor <;> omega)
  have b := copyBytes_copied t out (count &&& 7) (i + (count - (count &&& 7)))
    (o + (count - (count &&& 7))) (copyWords t out (count >>> 3) i o m (by constructor <;> omega))
    (by
      constructor
      · rw [toNat_add_of_le (z := n) (by omega)]; omega
      · rw [toNat_add_of_le (z := c) (by omega)]; omega)
  have := a.trans (b.at (by rw [toNat_add_of_le (z := n) (by omega), hw])
    (by rw [toNat_add_of_le (z := c) (by omega), hw]))
  rw [hs] at this
  exact this

/-! ## Where the decoder is in the input -/

/-- What decoding gives from inside a block: `left` bytes of it to copy, then the blocks that
follow unless it is the last. -/
def rest (capacity : Nat) (input : List UInt8) (i left : Nat) (last : UInt64)
    (out : Array UInt8) : Array UInt8 × Except Refusal Bits :=
  let out := out ++ ((input.drop i).take left).toArray
  if last ≠ 0 then (out, .ok (bitsOf (input.drop (i + left))))
  else readStoredBlocks capacity (bitsOf (input.drop (i + left))) out

/-- The output region holds the bytes `out`, and decoding goes on from here to what the whole
input gives. -/
structure At (capacity : Nat) (input : List UInt8) (output : Nat → UInt8) (i o left : Nat)
    (last : UInt64) (out : Array UInt8) : Prop where
  /-- They are the bytes written so far. -/
  size : out.size = o
  /-- The region holds them. -/
  bytes : ∀ p, p < o → output p = out.getD p 0
  /-- What is left gives the rest. -/
  rest : rest capacity input i left last out = readStoredBlocks capacity (bitsOf input) #[]

/-- Copying takes the decoder forward. -/
theorem At.copy {input : List UInt8} {i o left k : Nat} {last : UInt64} {out : Array UInt8}
    {m m' : Mem n c 5} (h : At c.toNat input m.now.output i o left last out) (hk : k ≤ left)
    (hi : i + left ≤ input.length) (hc : Copied input i o k m m') :
    At c.toNat input m'.now.output (i + k) (o + k) (left - k) last
      (out ++ ((input.drop i).take k).toArray) where
  size := by
    simp only [Array.size_append, h.size, List.size_toArray, List.length_take, List.length_drop]
    omega
  bytes p hp := by
    rw [hc.output]
    simp only [Array.getD_eq_getD_getElem?, Array.getElem?_append, h.size]
    by_cases hpo : p < o
    · rw [if_neg (by omega), if_pos hpo, h.bytes p hpo, Array.getD_eq_getD_getElem?]
    · rw [if_pos (by omega), if_neg hpo, List.getElem?_toArray, List.getElem?_take_of_lt (by omega),
        List.getElem?_drop, List.getD_eq_getElem?_getD]
  rest := by
    rw [← h.rest]
    have : (input.drop i).take left =
        (input.drop i).take k ++ ((input.drop (i + k)).take (left - k)) := by
      rw [← List.drop_drop, ← List.take_add, Nat.add_sub_cancel' hk]
    simp only [Stored.rest, this, ← List.append_toArray, Array.append_assoc,
      show i + k + (left - k) = i + left by omega]

/-! ## A header -/

/-- What the numbers in word 0 mean, from 2 on. -/
def refusalOf (status : UInt64) : Refusal :=
  if status = 2 then .truncated
  else if status = 3 then .badHeader
  else if status = 4 then .badBlockType
  else if status = 5 then .badStoredLength
  else if status = 6 then .badCodeLengths
  else if status = 7 then .badSymbol
  else if status = 8 then .distanceTooFar
  else if status = 9 then .outputFull
  else if status = 10 then .wrongChecksum
  else .wrongLength

theorem toNat_two_bytes (a b : UInt8) :
    (a.toUInt64 + (b.toUInt64 <<< 8)).toNat = a.toNat + 256 * b.toNat := by
  have := a.toNat_lt
  have := b.toNat_lt
  have h8 : (8 : UInt64).toNat % 64 = 8 := by decide
  rw [UInt64.toNat_add, UInt64.toNat_shiftLeft, h8, Nat.shiftLeft_eq, UInt8.toNat_toUInt64,
    UInt8.toNat_toUInt64]
  omega

theorem type_of_byte (b : UInt8) :
    ((b.toUInt64 >>> 1) &&& 3).toNat = b.toNat / 2 % 4 := by
  have h1 : (1 : UInt64).toNat % 64 = 1 := by decide
  rw [UInt64.toNat_and, UInt64.toNat_shiftRight, h1, UInt8.toNat_toUInt64]
  exact Nat.and_two_pow_sub_one_eq_mod _ 2

theorem last_of_byte (b : UInt8) : (b.toUInt64 &&& 1).toNat = b.toNat % 2 := by
  rw [UInt64.toNat_and, UInt8.toNat_toUInt64]
  exact Nat.and_two_pow_sub_one_eq_mod _ 1

/-- What reading a header comes to: a refusal, or a block to copy. -/
def HeaderRead (input : List UInt8) (i o : UInt64) (out : Array UInt8) (m : Mem n c 5)
    {known : Known} {rounds : UInt64} : Round n c 5 known rounds → Prop
  | .again i' o' left last m' _ => i'.toNat = i.toNat + 5 ∧ o' = o ∧ m'.now = m.now ∧
      m'.rounds = m.rounds ∧ rest c.toNat input (i.toNat + 5) left.toNat last out =
        readStoredBlocks c.toNat (bitsOf (input.drop i.toNat)) out
  | .stop m' => m'.rounds = m.rounds ∧ m'.now.work 0 ≠ 0 ∧ m'.now.work 0 ≠ 1 ∧
      readStoredBlocks c.toNat (bitsOf (input.drop i.toNat)) out =
        (out, .error (refusalOf (m'.now.work 0)))

/-- The length of the block whose header is at `i`. -/
private abbrev length (t : Input n) (i : UInt64) : UInt64 :=
  (t.bytes.getD (i.toNat + 1) 0).toUInt64 + ((t.bytes.getD (i.toNat + 2) 0).toUInt64 <<< 8)

/-- What should be its complement. -/
private abbrev complement (t : Input n) (i : UInt64) : UInt64 :=
  (t.bytes.getD (i.toNat + 3) 0).toUInt64 + ((t.bytes.getD (i.toNat + 4) 0).toUInt64 <<< 8)

theorem header_reads {rounds stop : UInt64} (t : Input n) (i o : UInt64) (m : Mem n c 5)
    (out : Array UInt8) (hi hc hs) (ho : out.size = o.toNat) :
    HeaderRead t.bytes i o out m (header (rounds := rounds) (stop := stop) t i o m hi hc hs) := by
  have hn := t.sized
  have en : (n - i).toNat = n.toNat - i.toNat := UInt64.toNat_sub_of_le n i hi
  have ec : (c - o).toNat = c.toNat - o.toNat := UInt64.toNat_sub_of_le c o hc
  unfold header
  split
  · next h0 =>
    have : t.bytes.length ≤ i.toNat := by
      have := congrArg UInt64.toNat h0
      simp only [UInt64.toNat_zero] at this; omega
    refine ⟨rfl, by simp [refuse], by simp [refuse], ?_⟩
    rw [List.drop_eq_nil_of_le this, readStoredBlocks_nil]; rfl
  · next h0 =>
    have h0 : (n - i).toNat ≠ 0 := fun e => h0 (UInt64.toNat_inj.mp e)
    have get : ∀ k, i.toNat + k < t.bytes.length →
        t.bytes.drop (i.toNat + k) = t.bytes.getD (i.toNat + k) 0 :: t.bytes.drop (i.toNat + k + 1) := by
      intro k hk
      rw [List.drop_eq_getElem_cons hk, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]
      rfl
    have small : ∀ k : UInt64, i.toNat + k.toNat ≤ n.toNat → (i + k).toNat = i.toNat + k.toNat :=
      fun k hk => toNat_add_of_le (z := n) hk
    have first := get 0 (by omega)
    simp only [Nat.add_zero] at first
    have block := readStoredBlocks_cons c.toNat (t.bytes.getD i.toNat 0)
      (t.bytes.drop (i.toNat + 1)) out
    rw [← first, List.length_drop] at block
    simp only [Mem.withByte, Mem.inputByte]
    split
    · next ht =>
      refine ⟨rfl, by simp [refuse], by simp [refuse], ?_⟩
      have ht : ¬ (t.bytes.getD i.toNat 0).toNat / 2 % 4 = 0 :=
        fun e => ht (UInt64.toNat_inj.mp ((type_of_byte _).trans e))
      rw [block, if_pos ht]; rfl
    · next ht =>
      have ht : (t.bytes.getD i.toNat 0).toNat / 2 % 4 = 0 := (type_of_byte _).symm.trans
        (congrArg UInt64.toNat (Decidable.not_not.mp ht))
      rw [if_neg (not_not_intro ht)] at block
      split
      · next h5 =>
        have h5 : (n - i).toNat < 5 := h5
        refine ⟨rfl, by simp [refuse], by simp [refuse], ?_⟩
        rw [block, if_pos (by omega)]; rfl
      · next h5 =>
        have h5 : 5 ≤ (n - i).toNat := Nat.le_of_not_lt h5
        rw [if_neg (by omega)] at block
        have e1 : (i + 1).toNat = i.toNat + 1 := small 1 (by simp; omega)
        have e2 : (i + 2).toNat = i.toNat + 2 := small 2 (by simp; omega)
        have e3 : (i + 3).toNat = i.toNat + 3 := small 3 (by simp; omega)
        have e4 : (i + 4).toNat = i.toNat + 4 := small 4 (by simp; omega)
        have e5 : (i + 5).toNat = i.toNat + 5 := small 5 (by simp; omega)
        have e55 : (n - i - 5).toNat = n.toNat - i.toNat - 5 := by
          rw [UInt64.toNat_sub_of_le _ _ h5, en]; rfl
        have l1 : littleEndian ((t.bytes.drop (i.toNat + 1)).take 2) =
            (t.bytes.getD (i.toNat + 1) 0).toNat + 256 * (t.bytes.getD (i.toNat + 2) 0).toNat := by
          rw [get 1 (by omega), get 2 (by omega)]; simp [littleEndian]
        have l2 : littleEndian (((t.bytes.drop (i.toNat + 1)).drop 2).take 2) =
            (t.bytes.getD (i.toNat + 3) 0).toNat + 256 * (t.bytes.getD (i.toNat + 4) 0).toNat := by
          rw [List.drop_drop, get 3 (by omega), get 4 (by omega)]; simp [littleEndian]
        rw [l1, l2] at block
        simp only [e1, e2, e3, e4]
        have v1 : (length t i).toNat = _ := toNat_two_bytes (t.bytes.getD (i.toNat + 1) 0) (t.bytes.getD (i.toNat + 2) 0)
        have v2 : (complement t i).toNat = _ := toNat_two_bytes (t.bytes.getD (i.toNat + 3) 0) (t.bytes.getD (i.toNat + 4) 0)
        rw [← v1, ← v2] at block
        have b1 := (t.bytes.getD (i.toNat + 1) 0).toNat_lt
        have b2 := (t.bytes.getD (i.toNat + 2) 0).toNat_lt
        have b3 := (t.bytes.getD (i.toNat + 3) 0).toNat_lt
        have b4 := (t.bytes.getD (i.toNat + 4) 0).toNat_lt
        have sum : (length t i + complement t i).toNat = (length t i).toNat + (complement t i).toNat := by
          rw [UInt64.toNat_add]; omega
        split
        · next hs =>
          refine ⟨rfl, by simp [refuse], by simp [refuse], ?_⟩
          have hs : ¬ (length t i).toNat + (complement t i).toNat = 0xffff :=
            fun e => hs (UInt64.toNat_inj.mp (sum.trans e))
          rw [block, if_pos hs]; rfl
        · next hs =>
          have hs : (length t i).toNat + (complement t i).toNat = 0xffff := sum.symm.trans
            (congrArg UInt64.toNat (Decidable.not_not.mp hs))
          rw [if_neg (not_not_intro hs)] at block
          split
          · next hl =>
            have hl : (n - i - 5).toNat < (length t i).toNat := hl
            refine ⟨rfl, by simp [refuse], by simp [refuse], ?_⟩
            rw [block, if_pos (by omega)]; rfl
          · next hl =>
            have hl : (length t i).toNat ≤ (n - i - 5).toNat := Nat.le_of_not_lt hl
            rw [if_neg (by omega)] at block
            split
            · next hf =>
              have hf : (c - o).toNat < (length t i).toNat := hf
              refine ⟨rfl, by simp [refuse], by simp [refuse], ?_⟩
              rw [block, if_pos (by omega)]; rfl
            · next hf =>
              have hf : (length t i).toNat ≤ (c - o).toNat := Nat.le_of_not_lt hf
              rw [if_neg (by omega)] at block
              refine ⟨e5, rfl, rfl, rfl, ?_⟩
              rw [block]
              simp only [rest, List.drop_drop]
              have hlast := last_of_byte (t.bytes.getD i.toNat 0)
              rw [show i.toNat + 1 + (4 + (length t i).toNat) = i.toNat + 5 + (length t i).toNat by omega]
              by_cases h1 : (t.bytes.getD i.toNat 0).toNat % 2 = 1
              · have h : (t.bytes.getD i.toNat 0).toUInt64 &&& 1 ≠ 0 := fun e => by
                  have : _ = 0 := hlast.symm.trans (congrArg UInt64.toNat e)
                  omega
                rw [if_pos h, if_pos h1]
              · have h : (t.bytes.getD i.toNat 0).toUInt64 &&& 1 = 0 :=
                  UInt64.toNat_inj.mp (hlast.trans (Nat.mod_two_ne_one.mp h1))
                rw [if_neg (not_not_intro h), if_neg h1]

/-! ## A call -/

/-- What the work area and the output hold between two calls. -/
def state : State := fun input capacity used written m =>
  ∃ left out, (m.work 1).toNat = used ∧ (m.work 2).toNat = written ∧ (m.work 3).toNat = left ∧
    used + left ≤ input.length ∧ written + left ≤ capacity ∧
    At capacity input m.output used written left (m.work 4) out

/-- What a call comes to that began with `used` bytes of the input used and may write up to
`stop`. -/
def Ends (input : List UInt8) (used stop : Nat) (before : Memory) (m : Mem n c 5) : Prop :=
  ∃ used', used ≤ used' ∧ used' ≤ input.length ∧ m.rounds ≤ used' - used + 1 ∧
    ((m.now.work 0 = 0 ∧ (m.now.work 1).toNat = used' ∧ ∃ out : Array UInt8,
        readStoredBlocks c.toNat (bitsOf input) #[] = (out, .ok (bitsOf (input.drop used'))) ∧
        (m.now.work 2).toNat = out.size ∧ out.size ≤ stop ∧
        (∀ p, p < out.size → m.now.output p = out.getD p 0) ∧
        ∀ p, out.size ≤ p → m.now.output p = before.output p) ∨
      (m.now.work 0 = 1 ∧ state input c.toNat used' stop m.now ∧ (m.now.work 3).toNat ≠ 0 ∧
        ∀ p, stop ≤ p → m.now.output p = before.output p) ∨
      (m.now.work 0 ≠ 0 ∧ m.now.work 0 ≠ 1 ∧ ∃ out : Array UInt8, out.size ≤ stop ∧
        readStoredBlocks c.toNat (bitsOf input) #[] = (out, .error (refusalOf (m.now.work 0)))))

/-- What the loop over blocks knows, beside `Good`, before a round. -/
def Going (input : List UInt8) (used : Nat) (before : Memory) :
    UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → Mem n c 5 → Prop := fun rounds i o left last m =>
  ∃ out, At c.toNat input m.now.output i.toNat o.toNat left.toNat last out ∧
    (∀ p, o.toNat ≤ p → m.now.output p = before.output p) ∧ used ≤ i.toNat ∧
    m.rounds ≤ i.toNat - used ∧ input.length - (i.toNat + left.toNat) < rounds.toNat

/-- What a round comes to: another one, or the end of the call. -/
def RoundGoes (input : List UInt8) (used : Nat) (stop : UInt64) (before : Memory)
    {rounds : UInt64} : Round n c 5 (Good n c stop) rounds → Prop
  | .again i o left last m _ => Going input used before rounds i o left last m
  | .stop m => Ends input used stop.toNat before m

theorem round_goes {rounds stop : UInt64} (t : Input n) (out : Output c) (used : Nat)
    (before : Memory) (i o left last : UInt64) (m : Mem n c 5)
    (h0 : rounds ≠ 0) (h : Good n c stop rounds i o left last)
    (going : Going t.bytes used before rounds i o left last m) :
    RoundGoes t.bytes used stop before (round t out i o left last m.tick h) := by
  have hn := t.sized
  have := toNat_pred h0
  have es : (stop - o).toNat = stop.toNat - o.toNat := UInt64.toNat_sub_of_le stop o h.2.2
  obtain ⟨bytes, hat, frame, hu, hr, hrounds⟩ := going
  obtain ⟨g1, g2, g3⟩ := h
  have hat : At c.toNat t.bytes m.tick.now.output i.toNat o.toNat left.toNat last bytes := hat
  unfold round
  split
  · next hlt =>
    have hlt : (stop - o).toNat < left.toNat := hlt
    have cp := copy_copied t out (stop - o) i o m.tick (by constructor <;> omega)
    have at' := hat.copy (Nat.le_of_lt hlt) (by omega) cp
    simp only
    generalize copy t out (stop - o) i o m.tick _ = m' at cp at'
    have e1 : (i + (stop - o)).toNat = i.toNat + (stop - o).toNat :=
      toNat_add_of_le (z := n) (by omega)
    have e3 : (left - (stop - o)).toNat = left.toNat - (stop - o).toNat :=
      UInt64.toNat_sub_of_le _ _ (Nat.le_of_lt hlt)
    have r := cp.rounds
    rw [Mem.rounds_tick] at r
    rw [← e1, show o.toNat + (stop - o).toNat = stop.toNat by omega] at at'
    refine ⟨(i + (stop - o)).toNat, by omega, by omega, ?_, .inr (.inl ⟨rfl, ?_, ?_, ?_⟩)⟩
    · show m'.rounds ≤ _; omega
    · exact ⟨_, _, rfl, rfl, e3, by omega, by omega, at'⟩
    · show (left - (stop - o)).toNat ≠ 0; omega
    · intro p hp
      show m'.now.output p = _
      rw [cp.output, if_neg (by omega)]; exact frame p (by omega)
  · next hge =>
    have hge : left.toNat ≤ (stop - o).toNat := Nat.le_of_not_lt hge
    have cp := copy_copied t out left i o m.tick ⟨g1, g2⟩
    have at' := hat.copy (Nat.le_refl _) (by omega) cp
    simp only
    generalize copy t out left i o m.tick _ = m' at cp at'
    have e1 : (i + left).toNat = i.toNat + left.toNat := toNat_add_of_le (z := n) g1
    have e2 : (o + left).toNat = o.toNat + left.toNat := toNat_add_of_le (z := c) g2
    have r := cp.rounds
    rw [Mem.rounds_tick] at r
    have frame' : ∀ p, (o + left).toNat ≤ p → m'.now.output p = before.output p := by
      intro p hp
      rw [cp.output, if_neg (by omega)]; exact frame p (by omega)
    have whole := at'.rest
    rw [Nat.sub_self, ← e1] at whole
    have size := at'.size
    rw [← e2] at size
    have held := at'.bytes
    rw [← e2] at held
    generalize bytes ++ ((t.bytes.drop i.toNat).take left.toNat).toArray = bytes' at *
    simp only [rest, List.take_zero, Array.append_empty, Nat.add_zero] at whole
    split
    · next hl =>
      rw [if_pos hl] at whole
      refine ⟨(i + left).toNat, by omega, by omega, ?_, .inl ⟨rfl, rfl, bytes', whole.symm,
        size.symm, by omega, fun p hp => held p (by omega), fun p hp => frame' p (by omega)⟩⟩
      show m'.rounds ≤ _; omega
    · next hl =>
      rw [if_neg hl] at whole
      have read := header_reads (rounds := rounds - 1) (stop := stop) t (i + left) (o + left) m'
        bytes' (by omega) (by omega) (by omega) size
      generalize header t (i + left) (o + left) m' _ _ _ = next at read
      cases next with
      | again i' o' left' last' m2 good =>
        obtain ⟨hi, rfl, hm, hr2, hrest⟩ := read
        obtain ⟨good1, _, _⟩ := good
        refine ⟨bytes', ⟨size, by rw [hm]; exact held, by rw [hi, hrest]; exact whole⟩,
          by rw [hm]; exact frame', by omega, by omega, by omega⟩
      | stop m2 =>
        obtain ⟨hr2, a0, a1, he⟩ := read
        exact ⟨(i + left).toNat, by omega, by omega, by omega,
          .inr (.inr ⟨a0, a1, bytes', by omega, whole.symm.trans he⟩)⟩

/-- How far a call may write. -/
theorem stop_eq (c limit o : UInt64) (ho : o.toNat ≤ c.toNat) :
    (o + if limit < c - o then limit else c - o).toNat =
      o.toNat + min limit.toNat (c.toNat - o.toNat) := by
  have ec : (c - o).toNat = c.toNat - o.toNat := UInt64.toNat_sub_of_le c o ho
  split
  · next h =>
    have h : limit.toNat < (c - o).toNat := h
    rw [toNat_add_of_le (z := c) (by omega)]; omega
  · next h =>
    have h : (c - o).toNat ≤ limit.toNat := Nat.le_of_not_lt h
    rw [toNat_add_of_le (z := c) (by omega)]; omega

theorem run_ends (t : Input n) (out : Output c) (limit i o left last : UInt64) (m : Mem n c 5)
    (h) (hsize : n.toNat < 2 ^ 63) (hm : m.rounds = 0) (bytes : Array UInt8)
    (hat : At c.toNat t.bytes m.now.output i.toNat o.toNat left.toNat last bytes) :
    Ends t.bytes i.toNat (o.toNat + min limit.toNat (c.toNat - o.toNat)) m.now
      (run t out limit i o left last m h) := by
  have hn := t.sized
  have es := stop_eq c limit o (by omega)
  have en : (n + 1).toNat = n.toNat + 1 := by
    rw [UInt64.toNat_add, UInt64.toNat_one]; exact Nat.mod_eq_of_lt (by omega)
  unfold run
  rw [← es]
  refine loop_rule (Going t.bytes i.toNat m.now) _ ?_ ?_ _
    ⟨bytes, hat, fun _ _ => rfl, Nat.le_refl _, by omega, by omega⟩
  · intro rounds i o left last m h0 h going
    have := round_goes t out _ _ i o left last m h0 h going
    split <;> next hr => rw [hr] at this; exact this
  · rintro i o left last m _ ⟨_, _, _, _, _, h⟩
    exact absurd h (Nat.not_lt_zero _)

/-! ## Where a call began

The list of loads and stores is about what changed since `Mem.before`, so that has to stay what
the memory was when the call began, whatever the work area held. -/

theorem copy_before (t : Input n) (out : Output c) (count i o : UInt64) (m : Mem n c 5) (h) :
    (copy t out count i o m h).before = m.before := by
  have words : ∀ h, (copyWords t out (count >>> 3) i o m h).before = m.before := fun h =>
    loop_rule (fun _ _ _ _ _ m' => m'.before = m.before) (·.before = m.before)
      (fun _ _ _ _ _ _ _ _ e => e) (fun _ _ _ _ _ _ e => e) h rfl
  exact loop_rule (fun _ _ _ _ _ m' => m'.before = m.before) (·.before = m.before)
    (fun _ _ _ _ _ _ _ _ e => e) (fun _ _ _ _ _ _ e => e) _ (words _)

/-- The memory that a round leaves. -/
def roundMem {known : Known} {rounds : UInt64} : Round n c 5 known rounds → Mem n c 5
  | .again _ _ _ _ m _ | .stop m => m

theorem header_before {rounds stop : UInt64} (t : Input n) (i o : UInt64) (m : Mem n c 5)
    (hi hc hs) : (roundMem (header (rounds := rounds) (stop := stop) t i o m hi hc hs)).before =
      m.before := by
  unfold header
  simp only [Mem.withByte]
  repeat' split
  all_goals rfl

theorem round_before {rounds stop : UInt64} (t : Input n) (out : Output c)
    (i o left last : UInt64) (m : Mem n c 5) (h : Good n c stop rounds i o left last) :
    (roundMem (round t out i o left last m h)).before = m.before := by
  unfold round
  split
  · exact copy_before t out _ i o m _
  · simp only
    split
    · exact copy_before t out _ i o m _
    · exact (header_before ..).trans (copy_before t out _ i o m _)

theorem run_before (t : Input n) (out : Output c) (limit i o left last : UInt64)
    (m : Mem n c 5) (h) : (run t out limit i o left last m h).before = m.before := by
  unfold run
  refine loop_rule (fun _ _ _ _ _ m' => m'.before = m.before) (·.before = m.before) ?_
    (fun _ _ _ _ _ _ e => e) _ rfl
  intro rounds i o left last m' _ h e
  have := (round_before t out i o left last m'.tick h).trans e
  split <;> next hr => rw [hr] at this; exact this

theorem call_before (n c first limit : UInt64) (t : Input n) (out : Output c) (m : Mem n c 5) :
    (call n c first limit t out m).before = m.before := by
  unfold call
  simp only [Mem.withWork]
  split
  · exact run_before ..
  · split
    · exact run_before ..
    · rfl

/-! ## The decoder -/

/-- What the caller reads in the work area after a call. -/
def answerOf (work : Nat → UInt64) : Answer :=
  if work 0 = 0 then .done (work 1).toNat (work 2).toNat
  else if work 0 = 1 then .more (work 2).toNat
  else .refused (refusalOf (work 0))

/-- The memory that a call is given. -/
def given (n c : UInt64) (before : Memory) : Mem n c 5 :=
  ⟨before, before, [], 0, fun _ h => (by cases h),
    fun _ h => absurd rfl h, fun _ h => absurd rfl h⟩

end LeanGz.Core.Stored

namespace LeanGz

open Core Core.Stored

/-- The core that runs, as its caller sees it. The sizes that no caller can hand over are the
only thing it does not pass on. -/
def storedDecoder : Decoder where
  workWords := 5
  call first input capacity limit before :=
    if h : input.length < 2 ^ 63 ∧ capacity < 2 ^ 63 then
      let m := Core.Stored.call (.ofNat input.length) (.ofNat capacity) (if first then 1 else 0)
        (.ofNat limit) ⟨input, (UInt64.toNat_ofNat_of_lt' (Nat.lt_trans h.1 (by decide))).symm⟩ ⟨#[]⟩
        (given _ _ before)
      ⟨answerOf m.now.work, m.now, m.log.reverse, m.rounds⟩
    else ⟨.refused .truncated, before, [], 0⟩

/-- What `Ends` says, in the words of `OneCall`. -/
theorem oneCall_of_ends {n c : UInt64} {input : List UInt8} {used written limit : Nat}
    {before : Memory} {m : Mem n c 5} (hn : input.length = n.toNat) (hw : written ≤ c.toNat)
    (h : Ends input used (written + min limit (c.toNat - written)) before m) :
    ∃ used', OneCall (inflateStored c.toNat input) state Stored.budget 5 input c.toNat used
      written limit before ⟨answerOf m.now.work, m.now, m.log.reverse, m.rounds⟩ used' := by
  obtain ⟨used', h1, h2, hr, h⟩ := h
  have inside : ∀ a ∈ m.log.reverse, a.Inside input.length c.toNat 5 := fun a ha =>
    hn ▸ m.inside a (List.mem_reverse.mp ha)
  have hr : m.rounds ≤ Stored.budget.perInput * (used' - used) +
      Stored.budget.perOutput * min limit (c.toNat - written) + Stored.budget.fixed := by
    simp only [Stored.budget]; omega
  rcases h with ⟨a0, a1, out, hR, a2, hs, held, frame⟩ | ⟨a0, hst, a3, frame⟩ |
    ⟨a0, a1, out, hs, hR⟩
  · have hb : inflateStored c.toNat input = ⟨out, .ok used'⟩ := by
      simp only [inflateStored, hR, Except.map, length_bitsOf, List.length_drop]
      congr 2; omega
    have ha : answerOf m.now.work = .done used' out.size := by
      rw [answerOf, if_pos a0, a1, a2]
    refine ⟨used', ⟨h1, h2⟩, ?_, ?_, ?_, hr, inside⟩
    · rw [hb, ha, Result.upTo, if_neg (by simp only; omega)]
    · intro w hw
      simp only [ha, Answer.written, Option.some.injEq] at hw
      subst hw
      exact ⟨fun p hp => by rw [hb]; exact held p hp, frame⟩
    · intro hm; simp only [ha, Answer.isMore] at hm; cases hm
  · have ha : answerOf m.now.work = .more (written + min limit (c.toNat - written)) := by
      obtain ⟨_, _, _, a2, _⟩ := hst
      rw [answerOf, if_neg (by rw [a0]; decide), if_pos a0, a2]
    obtain ⟨left, out, _, a2, a3', hi, hc, hat⟩ := hst
    have hl : written + min limit (c.toNat - written) = written + limit := by omega
    rw [hl] at ha hat hc frame a2
    obtain ⟨more, hmore⟩ : ∃ more, (inflateStored c.toNat input).bytes =
        out ++ ((input.drop used').take left).toArray ++ more := by
      simp only [inflateStored, ← hat.rest, rest]
      split
      · exact ⟨#[], by simp⟩
      · exact readStoredBlocks_extends _ _ _
    have hsize : written + limit < (inflateStored c.toNat input).bytes.size := by
      simp only [hmore, Array.size_append, hat.size, List.size_toArray, List.length_take,
        List.length_drop]
      omega
    refine ⟨used', ⟨h1, h2⟩, ?_, ?_, ?_, hr, inside⟩
    · rw [ha, Result.upTo, if_pos hsize]
    · intro w hw
      simp only [ha, Answer.written, Option.some.injEq] at hw
      subst hw
      refine ⟨fun p hp => ?_, frame⟩
      rw [hat.bytes p hp, hmore]
      simp only [Array.getD_eq_getD_getElem?, Array.append_assoc]
      rw [Array.getElem?_append_left (by rw [hat.size]; exact hp)]
    · intro _
      exact ⟨left, out, by assumption, a2, a3', hi, hc, hat⟩
  · have ha : answerOf m.now.work = .refused (refusalOf (m.now.work 0)) := by
      rw [answerOf, if_neg a0, if_neg a1]
    refine ⟨used', ⟨h1, h2⟩, ?_, ?_, ?_, hr, inside⟩
    · simp only [ha, inflateStored, hR, Except.map, Result.upTo]
      rw [if_neg (by omega)]
    · intro w hw; simp only [ha, Answer.written] at hw; cases hw
    · intro hm; simp only [ha, Answer.isMore] at hm; cases hm

theorem call_ends {n c : UInt64} (t : Input n) (out : Output c) (hn : n.toNat < 2 ^ 63)
    (first : Bool) (limit : UInt64) {used written : Nat} {before : Memory}
    (hs : Starts state first t.bytes c.toNat used written before) :
    written ≤ c.toNat ∧ Ends t.bytes used (written + min limit.toNat (c.toNat - written)) before
      (Core.Stored.call n c (if first then 1 else 0) limit t out (given n c before)) := by
  cases first with
  | true =>
    obtain ⟨rfl, rfl⟩ := hs
    exact ⟨Nat.zero_le _, run_ends t out limit 0 0 0 0 (given n c before) (by simp) hn rfl #[]
      ⟨rfl, fun p hp => absurd hp (Nat.not_lt_zero _), by simp [rest]⟩⟩
  | false =>
    obtain ⟨left, bytes, a1, a2, a3, hi, ho, hat⟩ := hs
    subst a1 a2 a3
    rw [t.sized] at hi
    have valid : before.work 1 ≤ n ∧ before.work 3 ≤ n - before.work 1 ∧ before.work 2 ≤ c ∧
        before.work 3 ≤ c - before.work 2 := by
      have h1 : before.work 1 ≤ n := UInt64.le_iff_toNat_le.mpr (by omega)
      have h2 : before.work 2 ≤ c := UInt64.le_iff_toNat_le.mpr (by omega)
      refine ⟨h1, ?_, h2, ?_⟩ <;>
        rw [UInt64.le_iff_toNat_le, UInt64.toNat_sub_of_le _ _ ‹_›] <;> omega
    refine ⟨by omega, ?_⟩
    simp only [Core.Stored.call, Bool.false_eq_true, if_false, ne_eq, not_true]
    simp only [Mem.withWork, Mem.workWord, Mem.now_noteWork]
    split
    · exact run_ends t out limit _ _ _ _ _ _ hn rfl bytes hat
    · next h => exact absurd valid h

theorem storedDecoder_eachCall : EachCall storedDecoder inflateStored Stored.budget state := by
  intro first input capacity limit used written before hf hs
  have en : (UInt64.ofNat input.length).toNat = input.length :=
    UInt64.toNat_ofNat_of_lt' (Nat.lt_trans hf.1 (by decide))
  have ec : (UInt64.ofNat capacity).toNat = capacity :=
    UInt64.toNat_ofNat_of_lt' (Nat.lt_trans hf.2.1 (by decide))
  have el : (UInt64.ofNat limit).toNat = limit :=
    UInt64.toNat_ofNat_of_lt' (hf.2.2 limit (.head _))
  simp only [storedDecoder, dif_pos (And.intro hf.1 hf.2.1)]
  have h := call_ends (c := .ofNat capacity) (written := written) ⟨input, en.symm⟩ ⟨#[]⟩
    (by rw [en]; exact hf.1) first (.ofNat limit) (by rw [ec]; exact hs)
  have := oneCall_of_ends en.symm h.1 h.2
  rw [ec, el] at this
  exact this

/-- **The core that runs keeps every promise,** for DEFLATE with stored blocks only. -/
theorem stored_keeps : storedDecoder.Keeps inflateStored Stored.budget := by
  refine keeps_of_eachCall inflateStored_size storedDecoder_eachCall ?_
  intro first input capacity limit before hf
  simp only [storedDecoder, dif_pos (And.intro hf.1 hf.2.1)]
  have h := (Core.Stored.call (.ofNat input.length) (.ofNat capacity) (if first then 1 else 0)
    (.ofNat limit) ⟨input, (UInt64.toNat_ofNat_of_lt' (Nat.lt_trans hf.1 (by decide))).symm⟩ ⟨#[]⟩
    (given _ _ before)).honest
  rw [call_before] at h
  exact ⟨fun p hp => (h.1 p hp).imp fun _ ⟨a, b⟩ => ⟨List.mem_reverse.mpr a, b⟩,
    fun i hi => (h.2 i hi).imp fun _ ⟨a, b⟩ => ⟨List.mem_reverse.mpr a, b⟩⟩

end LeanGz
