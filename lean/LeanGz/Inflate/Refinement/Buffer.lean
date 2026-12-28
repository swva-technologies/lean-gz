-- SPDX-License-Identifier: MIT
import LeanGz.Bits.Refinement
import LeanGz.Inflate.Impl
import LeanGz.Memory.Refinement
import LeanGz.Words.Refinement

/-!
# The bit buffer

`Buffer` says which bits of the input the buffer's three words stand for. Filling it changes the
words and not the bits (`refill_ends`). After that it is a `Window`: its lowest bits are the next
ones of the input, so a number or a code word can be taken from it.
-/

namespace LeanGz.Core.Inflate

open LeanGz.Core.Codes (size Step)

variable {n c : UInt64}

/-! ## What it holds -/

/-- The three words of the buffer stand for `rest`, the bits that are left of the input. -/
structure Buffer (input : List UInt8) (i buf count : UInt64) (rest : Bits) : Prop where
  /-- What is not in the buffer starts in the input or at its end. -/
  inside : i.toNat ≤ input.length
  /-- There are less than 64 bits. -/
  small : count.toNat ≤ 63
  /-- They come from the input. -/
  within : count.toNat ≤ 8 * i.toNat
  /-- What they stand for. -/
  place : rest = (bitsOf input).drop (8 * i.toNat - count.toNat)
  /-- The bits in it. -/
  low : ∀ k, k < count.toNat → buf.toNat.testBit k = padded rest k
  /-- Above those there are zeros or the bits that follow. -/
  above : ∀ k, buf.toNat.testBit k = true → padded rest k = true

/-- A buffer where the next `ready` bits can be used, as far as there are so many. -/
structure Window (input : List UInt8) (ready : Nat) (i buf count : UInt64) (rest : Bits) : Prop
    extends Buffer input i buf count rest where
  /-- They are right, with zeros after the end of the input. -/
  exact_ : ∀ k, k < ready → buf.toNat.testBit k = padded rest k
  /-- Whether the input has so many shows in the count. -/
  there : ∀ k, k ≤ ready → (rest.length < k ↔ count.toNat < k)

namespace Buffer

variable {input : List UInt8} {i buf count : UInt64} {rest : Bits}

theorem length (h : Buffer input i buf count rest) :
    rest.length + 8 * i.toNat = 8 * input.length + count.toNat := by
  have := h.inside
  have := h.within
  rw [h.place, List.length_drop, length_bitsOf]; omega

/-- An empty buffer at a byte of the input. -/
theorem empty {i : UInt64} (h : i.toNat ≤ input.length) :
    Buffer input i 0 0 (bitsOf (input.drop i.toNat)) where
  inside := h
  small := by decide
  within := Nat.zero_le _
  place := by rw [bitsOf_drop]; rfl
  low k hk := absurd hk (Nat.not_lt_zero _)
  above k hk := by simp at hk

/-- Takes bits off the front. -/
theorem drop (h : Buffer input i buf count rest) {k : UInt64} (hk : k.toNat ≤ count.toNat) :
    Buffer input i (buf >>> k) (count - k) (rest.drop k.toNat) := by
  have hs := h.small
  have hw := h.within
  have e := sub_toNat hk
  have bit : ∀ j, (buf >>> k).toNat.testBit j = buf.toNat.testBit (k.toNat + j) := fun j => by
    rw [UInt64.toNat_shiftRight, Nat.mod_eq_of_lt (by omega), Nat.testBit_shiftRight]
  exact
    { inside := h.inside
      small := by omega
      within := by omega
      place := by rw [h.place, List.drop_drop]; congr 1; omega
      low := fun j hj => by rw [bit, padded_drop]; exact h.low _ (by omega)
      above := fun j hj => by rw [padded_drop]; exact h.above _ (bit j ▸ hj) }

/-- Takes in more bytes from a word `w` that holds the next ones. -/
theorem fill (h : Buffer input i buf count rest) {w i' count' : UInt64} {taken : Nat}
    (hw : ∀ j, j < 64 → w.toNat.testBit j = padded (bitsOf (input.drop i.toNat)) j)
    (hi : i'.toNat = i.toNat + taken) (hc : count'.toNat = count.toNat + 8 * taken)
    (hn : i'.toNat ≤ input.length) (hs : count'.toNat ≤ 63)
    (full : 56 ≤ count'.toNat ∨ i'.toNat = input.length) :
    Window input 56 i' (buf ||| (w <<< count)) count' rest := by
  have hsmall := h.small
  have hwithin := h.within
  have bit : ∀ k, k < 64 → (buf ||| (w <<< count)).toNat.testBit k = padded rest k := by
    intro k hk
    rw [UInt64.toNat_or, UInt64.toNat_shiftLeft, Nat.mod_eq_of_lt (show count.toNat < 64 by omega),
      Nat.testBit_or,
      Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft, decide_eq_true hk, Bool.true_and]
    by_cases hlt : k < count.toNat
    · rw [h.low k hlt, decide_eq_false (by omega), Bool.false_and, Bool.or_false]
    · rw [decide_eq_true (by omega), Bool.true_and, hw _ (by omega), bitsOf_drop, padded_drop]
      have e : padded (bitsOf input) (8 * i.toNat + (k - count.toNat)) = padded rest k := by
        rw [h.place, padded_drop]; congr 1; omega
      rw [e]
      cases hb : buf.toNat.testBit k with
      | true => rw [h.above k hb]; rfl
      | false => rfl
  have place' : rest = (bitsOf input).drop (8 * i'.toNat - count'.toNat) := by
    rw [h.place]; congr 1; omega
  have b : Buffer input i' (buf ||| (w <<< count)) count' rest :=
    { inside := hn, small := hs, within := by omega, place := place'
      low := fun k hk => bit k (by omega)
      above := fun k hk => by
        rw [← bit k (Nat.lt_of_not_le fun hge => ?_)]
        · exact hk
        · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (UInt64.toNat_lt _)
            (Nat.pow_le_pow_right (by decide) hge))] at hk
          cases hk }
  exact { b with
    exact_ := fun k hk => bit k (by omega)
    there := fun k hk => by have := b.length; omega }

end Buffer

namespace Window

variable {input : List UInt8} {ready : Nat} {i buf count : UInt64} {rest : Bits}

theorem drop (h : Window input ready i buf count rest) {k : UInt64}
    (hk : k.toNat ≤ count.toNat) {ready' : Nat} (hready : ready' + k.toNat ≤ ready) :
    Window input ready' i (buf >>> k) (count - k) (rest.drop k.toNat) := by
  have hs := h.small
  have e := sub_toNat hk
  exact { h.toBuffer.drop hk with
    exact_ := fun j hj => by
      rw [UInt64.toNat_shiftRight, Nat.mod_eq_of_lt (by omega), Nat.testBit_shiftRight, padded_drop]
      exact h.exact_ _ (by omega)
    there := fun j hj => by
      have := h.there (j + k.toNat) (by omega)
      rw [List.length_drop]; omega }

theorem lowest_toNat (x : UInt64) {k : UInt64} (hk : k.toNat < 64) :
    (lowest x k).toNat = x.toNat % 2 ^ k.toNat := by
  have e := one_shiftLeft hk
  rw [lowest, UInt64.toNat_and, sub_toNat (by rw [e]; exact Nat.two_pow_pos _), e]
  exact Nat.and_two_pow_sub_one_eq_mod _ _

/-- What the lowest bits of the buffer say. -/
theorem low_bits (h : Window input ready i buf count rest) {k : Nat} (hr : k ≤ ready) :
    buf.toNat % 2 ^ k = numberOf (rest.take k) := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_mod_two_pow, testBit_numberOf, padded_take]
  by_cases hj : j < k
  · rw [h.exact_ j (by omega)]
  · rw [decide_eq_false hj]; rfl

/-- **A number.** The specification takes it from `rest`, and the core from the buffer. -/
theorem number (h : Window input ready i buf count rest) {k : Nat} (hr : k ≤ ready) :
    takeNumber k rest = if count.toNat < k then .error .truncated
      else .ok (buf.toNat % 2 ^ k, rest.drop k) := by
  rw [takeNumber_eq, h.low_bits hr]
  simp only [h.there k hr]

end Window

/-! ## Filling it -/

/-- The word with the end of the input is right. -/
def Tail (work : Nat → UInt64) (input : List UInt8) : Prop :=
  ∀ j, j < 64 → 64 ≤ 8 * input.length + j →
    (work 3115).toNat.testBit j = padded (bitsOf input) (8 * input.length + j - 64)

theorem or_56 : ∀ x : UInt64, x.toNat ≤ 63 →
    (x ||| 56).toNat = x.toNat + 8 * ((63 - x) >>> 3).toNat ∧ ((63 - x) >>> 3).toNat ≤ 7 ∧
      56 ≤ (x ||| 56).toNat ∧ (x ||| 56).toNat ≤ 63 := by
  have : ∀ k : Fin 64, let x := UInt64.ofNat k.val
      (x ||| 56).toNat = x.toNat + 8 * ((63 - x) >>> 3).toNat ∧ ((63 - x) >>> 3).toNat ≤ 7 ∧
      56 ≤ (x ||| 56).toNat ∧ (x ||| 56).toNat ≤ 63 := by decide
  intro x hx
  have := this ⟨x.toNat, by omega⟩
  simpa only [UInt64.ofNat_toNat] using this

theorem testBit_inputWord (m : Mem n c size) (t : Input n) (i : UInt64) (h) (j : Nat)
    (hj : j < 64) :
    (m.inputWord t i h).toNat.testBit j = padded (bitsOf (t.bytes.drop i.toNat)) j := by
  have small : littleEndian ((t.bytes.drop i.toNat).take 8) < 2 ^ 64 :=
    Nat.lt_of_lt_of_le (littleEndian_lt _) (Nat.le_trans
      (Nat.pow_le_pow_right (by decide) (by rw [List.length_take]; exact Nat.min_le_left _ _))
      (by decide))
  rw [Mem.inputWord, UInt64.toNat_ofNat_of_lt' small, testBit_littleEndian, bitsOf_take, padded_take,
    decide_eq_true hj, Bool.true_and]

theorem refillWord_ends (t : Input n) (i buf count : UInt64) (m : Mem n c size) (h)
    {rest : Bits}
    (hb : Buffer t.bytes i buf count rest) :
    ∃ i' buf' count' m',
      (∀ {α : Type} (next : (i buf count : UInt64) → Mem n c size → α),
        refillWord t i buf count m h next = next i' buf' count' m') ∧
      Window t.bytes 56 i' buf' count' rest ∧ 56 ≤ count'.toNat ∧ Step m m' 0 (fun _ => False) := by
  have ho := or_56 count hb.small
  have hn := t.sized
  have e : (i + ((63 - count) >>> 3)).toNat = i.toNat + ((63 - count) >>> 3).toNat :=
    toNat_add_of_le (z := n) (by omega)
  exact ⟨_, _, _, _, fun _ => rfl, hb.fill (testBit_inputWord _ t i (Mem.head_noteInput ..)) e ho.1 (by omega) ho.2.2.2
    (.inl ho.2.2.1), ho.2.2.1, Step.refl.input _ _ _⟩

theorem refillEnd_ends (input : List UInt8) (hn : input.length = n.toNat) (i buf count : UInt64)
    (m : Mem n c size) (hi : ¬ i < safe n)
    {rest : Bits} (hb : Buffer input i buf count rest) (ht : Tail m.now.work input) :
    ∃ i' buf' count' m',
      (∀ {α : Type} (next : (i buf count : UInt64) → Mem n c size → α),
        refillEnd i buf count m next = next i' buf' count' m') ∧
      Window input 56 i' buf' count' rest ∧ Step m m' 0 (fun _ => False) := by
  have ho := or_56 count hb.small
  have hin := hb.inside
  have hs := hb.small
  have en : (n - i).toNat = n.toNat - i.toNat := sub_toNat (by omega)
  have hleft : (n - i).toNat ≤ 7 := by
    have hi : (safe n).toNat ≤ i.toNat := Nat.le_of_not_lt hi
    unfold safe at hi
    split at hi
    · next h7 => have h7 : n.toNat < 7 := h7; omega
    · next h7 =>
      have h7 : 7 ≤ n.toNat := Nat.le_of_not_lt h7
      rw [sub_toNat (y := 7) h7, show (7 : UInt64).toNat = 7 from rfl] at hi; omega
  unfold refillEnd
  simp only [Mem.withWork_eq]
  refine ⟨_, _, _, _, fun _ => rfl, ?_, Step.refl.note _ _⟩
  generalize hr : (63 - count) >>> 3 = room at ho ⊢
  have htaken : (if n - i < room then n - i else room).toNat = min (n - i).toNat room.toNat := by
    split
    · next h => have h : (n - i).toNat < room.toNat := h; omega
    · next h => have h : ¬ (n - i).toNat < room.toNat := h; omega
  generalize (if n - i < room then n - i else room) = taken at htaken ⊢
  have e8 : (taken <<< 3).toNat = 8 * taken.toNat := by
    rw [UInt64.toNat_shiftLeft, show (3 : UInt64).toNat % 64 = 3 from rfl, Nat.shiftLeft_eq,
      Nat.mod_eq_of_lt (by omega)]
    omega
  have ec : (count + (taken <<< 3)).toNat = count.toNat + 8 * taken.toNat := by
    rw [toNat_add_of_le (z := 64) (by rw [e8]; simp only [UInt64.reduceToNat]; omega), e8]
  have ei : (i + taken).toNat = i.toNat + taken.toNat := toNat_add_of_le (z := n) (by omega)
  refine hb.fill (fun j hj => ?_) ei ec (by omega) (by omega) (by omega)
  split
  · next h0 =>
    have : (n - i).toNat = 0 := by rw [h0]; rfl
    rw [padded_of_le (by rw [length_bitsOf, List.length_drop]; omega)]
    simp
  · have e1 : (8 - (n - i)).toNat = 8 - (n - i).toNat := sub_toNat (x := 8) (by
      simp only [UInt64.reduceToNat]; omega)
    have h0 : (n - i).toNat ≠ 0 := fun e => by
      next h => exact h (UInt64.toNat_inj.mp e)
    have e3 : ((8 - (n - i)) <<< 3).toNat = 64 - 8 * (n - i).toNat := by
      rw [UInt64.toNat_shiftLeft, show (3 : UInt64).toNat % 64 = 3 from rfl, Nat.shiftLeft_eq, e1,
        Nat.mod_eq_of_lt (by omega)]
      omega
    rw [UInt64.toNat_shiftRight, e3, Nat.mod_eq_of_lt (by omega), Nat.testBit_shiftRight, bitsOf_drop,
      padded_drop]
    by_cases hj' : 64 - 8 * (n - i).toNat + j < 64
    · rw [show (tailAt : UInt64).toNat = 3115 from rfl, ht _ hj' (by omega)]
      congr 1; omega
    · rw [padded_of_le (by rw [length_bitsOf]; omega)]
      exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (UInt64.toNat_lt _)
        (Nat.pow_le_pow_right (by decide) (by omega)))

/-- **Filling the buffer** changes no bit that it stands for. -/
theorem refill_ends (t : Input n) (i buf count : UInt64) (m : Mem n c size)
    {rest : Bits}
    (hb : Buffer t.bytes i buf count rest) (ht : Tail m.now.work t.bytes) :
    ∃ i' buf' count' m',
      (∀ {α : Type} (next : (i buf count : UInt64) → Mem n c size → α),
        refill t i buf count m next = next i' buf' count' m') ∧
      Window t.bytes 56 i' buf' count' rest ∧ Step m m' 0 (fun _ => False) := by
  by_cases hi : i < safe n
  · obtain ⟨i', buf', count', m', e, hw, _, hs⟩ := refillWord_ends t i buf count m (safe_le hi) hb
    exact ⟨i', buf', count', m', fun next => (dite_eq_left hi).trans (e next), hw, hs⟩
  · obtain ⟨i', buf', count', m', e, hw, hs⟩ := refillEnd_ends t.bytes t.sized i buf count m hi hb ht
    exact ⟨i', buf', count', m', fun next => (dite_eq_right hi).trans (e next), hw, hs⟩

end LeanGz.Core.Inflate
