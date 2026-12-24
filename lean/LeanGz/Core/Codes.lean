-- SPDX-License-Identifier: MIT
import LeanGz.Core.Memory
import LeanGz.Core.Words

/-!
# Code tables

Builds the tables of a code from the lengths of its words, or refuses the lengths, and reads one
symbol with them.

**The main table** has an entry for each value of the next `p` bits. If they start with a word, the
entry is `16 * symbol + length`. If not, it is 0.

**A longer word** is found from the order of the words. Take the next 16 bits as a number, the first
one highest. Those that start with a word of `n` bits are below `limits[n]`, and those that start
with a shorter word are below them. So the first limit above the number gives the length. Then
the word's place in the order of all words gives its symbol. There are no second tables, so the
memory needed is plain from the size of the alphabet.

A code's tables are `2 ^ p` words at `main`, and `48 + slots` words at `aux`:

| Word | Holds |
|---|---|
| `aux` | the answer of the last call: a verdict, or a symbol with a longer word |
| `aux + n`, for a length `n` | `limits[n]` |
| `aux + 16 + n` | what to add to the value of a word of `n` bits to get its place in the order |
| `aux + 32 + n` | while building: how many words have `n` bits, then the place of the next one |
| `aux + 48 + k` | `16 * symbol + length` for the word in place `k` |

The code lengths are in the work area too, one to a word. Only their lowest four bits count.
-/

namespace LeanGz.Core.Codes

variable {n c w : UInt64}

/-- The tables lie inside the work area, one after the other, and `p` is a length. -/
structure Room (w main aux p slots : UInt64) : Prop where
  /-- The main table looks at one bit at least. -/
  least : 1 ≤ p.toNat
  /-- It looks at no more bits than the longest word has. -/
  most : p.toNat ≤ 15
  /-- The main table ends before the rest begins. -/
  apart : main.toNat + 2 ^ p.toNat ≤ aux.toNat
  /-- The rest is inside the work area. -/
  inside : aux.toNat + 48 + slots.toNat ≤ w.toNat

theorem Room.at_ {main aux p slots : UInt64} (h : Room w main aux p slots) {i : UInt64}
    (hi : i.toNat < 48 + slots.toNat) : (aux + i).toNat = aux.toNat + i.toNat :=
  toNat_add_of_le (z := w) (by have := h.inside; omega)

theorem Room.lt {main aux p slots : UInt64} (h : Room w main aux p slots) {i : UInt64}
    (hi : i.toNat < 48 + slots.toNat) : (aux + i).toNat < w.toNat := by
  have := h.inside; rw [h.at_ hi]; omega

theorem Room.entry_lt {main aux p slots : UInt64} (h : Room w main aux p slots) {k : UInt64}
    (hk : k < slots) : (aux + (48 + k)).toNat < w.toNat := h.lt (by
  have hk := UInt64.lt_iff_toNat_lt.mp hk
  have := h.inside; have := w.toNat_lt
  rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by simp only [UInt64.reduceToNat]; omega)]
  simp only [UInt64.reduceToNat]; omega)

/-- Adding a small number to one that is a length. -/
theorem small_add {k i : UInt64} {b : Nat} (hk : k.toNat ≤ 64) (hi : i.toNat < b)
    (hb : b ≤ 2 ^ 63) : (k + i).toNat = k.toNat + i.toNat := by
  rw [UInt64.toNat_add]; exact Nat.mod_eq_of_lt (by omega)

/-- A length, from the word that holds it. -/
@[inline] def lengthOf (x : UInt64) : UInt64 := x &&& 15

theorem lengthOf_toNat (x : UInt64) : (lengthOf x).toNat = x.toNat % 16 := by
  rw [lengthOf, UInt64.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod x.toNat 4

/-! ## Building -/

/-- What a loop over `size` things knows: `i` of them are behind it. -/
@[reducible] def Upto (size : Nat) : Known := fun left i _ _ _ => i.toNat + left.toNat = size

theorem Upto.next {size : Nat} {left i a b d a' b' d' : UInt64} (hs : size < 2 ^ 64)
    (h0 : left ≠ 0) (h : Upto size left i a b d) : Upto size (left - 1) (i + 1) a' b' d' := by
  have e := toNat_pred h0
  simp only [Upto] at h ⊢
  rw [UInt64.toNat_add, UInt64.toNat_one, Nat.mod_eq_of_lt (by omega)]
  omega

/-- Sets the counts to 0. -/
@[noinline] def clear {main aux p slots : UInt64} (m : Mem n c w)
    (h : Room w main aux p slots) : Mem n c w :=
  loop (Upto 16) 16 0 0 0 0 m rfl (fun left i _ _ _ m h0 hi =>
    have e := toNat_pred h0
    have hi' : i.toNat < 16 := by simp only [Upto] at hi; omega
    .again (i + 1) 0 0 0 (m.setWork (aux + (32 + i)) 0
      (h.lt (by rw [small_add (by decide) hi' (by decide)]; simp only [UInt64.reduceToNat]; omega)))
      (hi.next (by decide) h0)) fun _ _ _ _ m _ => m

/-- Counts the words of each length. -/
@[noinline] def tally {main aux p slots : UInt64} (first count : UInt64) (m : Mem n c w)
    (h : Room w main aux p slots) (hf : first.toNat + count.toNat ≤ w.toNat) : Mem n c w :=
  loop (Upto count.toNat) count 0 0 0 0 m (by simp [Upto]) (fun left i _ _ _ m h0 hi =>
    have e := toNat_pred h0
    m.withWork (first + i) (by
      simp only [Upto] at hi
      rw [toNat_add_of_le (z := w) (by omega)]; omega) fun x m =>
    have hx := lengthOf_toNat x
    have at_ : (aux + (32 + lengthOf x)).toNat < w.toNat := h.lt (by
      rw [small_add (b := 16) (by decide) (by omega) (by decide)]
      simp only [UInt64.reduceToNat]; omega)
    m.withWork (aux + (32 + lengthOf x)) at_ fun k m =>
    .again (i + 1) 0 0 0 (m.setWork (aux + (32 + lengthOf x)) (k + 1) at_)
      (hi.next count.toNat_lt h0)) fun _ _ _ _ m _ => m

/-- Turns the counts into limits and places. Goes on with twice the value that would follow the
last word of 15 bits, which is 65536 for a complete code, and with how many words there are. -/
@[inline] def measure {α : Type} {main aux p slots : UInt64} (m : Mem n c w)
    (h : Room w main aux p slots) (next : UInt64 → UInt64 → Mem n c w → α) : α :=
  loop (fun left i _ _ _ => i.toNat + left.toNat = 16) 15 1 0 0 0 m rfl
    (fun left i value place _ m h0 hi =>
      have e := toNat_pred h0
      have hi' : i.toNat < 16 := by omega
      have at_ : ∀ k : UInt64, k.toNat ≤ 32 → (aux + (k + i)).toNat < w.toNat := fun k hk =>
        h.lt (by rw [small_add (by omega) hi' (by decide)]; omega)
      m.withWork (aux + (32 + i)) (at_ 32 (by decide)) fun k m =>
      let m := m.setWork (aux + (32 + i)) place (at_ 32 (by decide))
      let m := m.setWork (aux + (16 + i)) (place - value) (at_ 16 (by decide))
      let m := m.setWork (aux + i) ((value + k) <<< (16 - i)) (h.lt (by omega))
      .again (i + 1) (2 * (value + k)) (place + k) 0 m (Upto.next (a := 0) (b := 0) (d := 0)
        (a' := 0) (b' := 0) (d' := 0) (by decide) h0 hi))
    fun _ value place _ m _ => next value place m

/-- Puts the symbols that have a word in the order of their words. -/
@[noinline] def sort {main aux p slots : UInt64} (first count : UInt64) (m : Mem n c w)
    (h : Room w main aux p slots) (hf : first.toNat + count.toNat ≤ w.toNat) : Mem n c w :=
  loop (Upto count.toNat) count 0 0 0 0 m (by simp [Upto]) (fun left i _ _ _ m h0 hi =>
    have e := toNat_pred h0
    have again := hi.next count.toNat_lt h0
    m.withWork (first + i) (by
      simp only [Upto] at hi
      rw [toNat_add_of_le (z := w) (by omega)]; omega) fun x m =>
    have hx := lengthOf_toNat x
    if lengthOf x = 0 then .again (i + 1) 0 0 0 m again
    else
      have at_ : (aux + (32 + lengthOf x)).toNat < w.toNat := h.lt (by
        rw [small_add (b := 16) (by decide) (by omega) (by decide)]
        simp only [UInt64.reduceToNat]; omega)
      m.withWork (aux + (32 + lengthOf x)) at_ fun k m =>
      -- Always so. The proof that a store is inside cannot look at what memory holds.
      if hk : k < slots then
        let m := m.setWork (aux + (32 + lengthOf x)) (k + 1) at_
        .again (i + 1) 0 0 0
          (m.setWork (aux + (48 + k)) ((i <<< 4) ||| lengthOf x) (h.entry_lt hk)) again
      else .again (i + 1) 0 0 0 m again) fun _ _ _ _ m _ => m

theorem index_lt {p : UInt64} (v : UInt64) (hp : p.toNat ≤ 15) :
    (reversed (v <<< (16 - p))).toNat < 2 ^ p.toNat := by
  have hs : (16 - p).toNat = 16 - p.toNat := UInt64.toNat_sub_of_le 16 p
    (Nat.le_trans hp (by decide))
  refine Nat.lt_pow_two_of_testBit _ fun i hi => ?_
  rw [testBit_reversed, UInt64.toNat_shiftLeft, hs,
    Nat.mod_eq_of_lt (show 16 - p.toNat < 64 by omega), Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft]
  by_cases h : i < 16
  · rw [decide_eq_false (show ¬ 16 - p.toNat ≤ 15 - i by omega)]; simp
  · simp [h]

/-- Puts the words of `n'` bits in the main table: those in places from `k` to before `stop`. The
table has `2 ^ n'` entries so far. -/
@[noinline] def place {main aux p slots : UInt64} (n' k stop : UInt64) (m : Mem n c w)
    (h : Room w main aux p slots) (hn : n'.toNat ≤ p.toNat) : Mem n c w :=
  m.withWork (aux + (16 + n')) (h.lt (by
    have := h.most
    rw [small_add (b := 16) (by decide) (by omega) (by decide)]
    simp only [UInt64.reduceToNat]; omega)) fun shift m =>
  loop (fun _ _ _ _ _ => True) (stop - k) k (k - shift) 0 0 m trivial
    (fun _ k value _ _ m _ _ =>
      if hk : k < slots then
        m.withWork (aux + (48 + k)) (h.entry_lt hk) fun entry m =>
        .again (k + 1) (value + 1) 0 0
          (m.setWork (main + reversed (value <<< (16 - n'))) entry (by
            have := h.apart; have := h.inside
            have := index_lt value (Nat.le_trans hn h.most)
            have := Nat.pow_le_pow_right (n := 2) (by decide) hn
            rw [toNat_add_of_le (z := w) (by omega)]; omega)) trivial
      else .stop m) fun _ _ _ _ m _ => m

/-- Makes a main table of `2 * pairs` entries twice as long, by copying it after itself. -/
@[noinline] def double {main aux p slots : UInt64} (pairs : UInt64) (m : Mem n c w)
    (h : Room w main aux p slots) (hs : 4 * pairs.toNat ≤ 2 ^ p.toNat) : Mem n c w :=
  loop (fun left i to _ _ => i.toNat + 2 * left.toNat = main.toNat + 2 * pairs.toNat ∧
      to.toNat = i.toNat + 2 * pairs.toNat)
    pairs main (main + 2 * pairs) 0 0 m (by
      have := h.apart; have := h.inside; have := w.toNat_lt
      have e : (2 * pairs).toNat = 2 * pairs.toNat := by
        rw [UInt64.toNat_mul]; exact Nat.mod_eq_of_lt (by simp only [UInt64.reduceToNat]; omega)
      exact ⟨rfl, by rw [toNat_add_of_le (z := w) (by omega), e]⟩)
    (fun left i to _ _ m h0 hi =>
      have e := toNat_pred h0
      have ha := h.apart
      have hw := h.inside
      have at_ : ∀ x k : UInt64, x.toNat + k.toNat ≤ main.toNat + 2 ^ p.toNat →
          (x + k).toNat = x.toNat + k.toNat := fun x k hx =>
        toNat_add_of_le (z := w) (by omega)
      have i1 := at_ i 1 (by simp only [UInt64.reduceToNat]; omega)
      have i2 := at_ i 2 (by simp only [UInt64.reduceToNat]; omega)
      have t1 := at_ to 1 (by simp only [UInt64.reduceToNat]; omega)
      have t2 := at_ to 2 (by simp only [UInt64.reduceToNat]; omega)
      m.withWork i (by omega) fun x m =>
      m.withWork (i + 1) (by rw [i1]; simp only [UInt64.reduceToNat]; omega) fun y m =>
      .again (i + 2) (to + 2) 0 0
        ((m.setWork to x (by omega)).setWork (to + 1) y
          (by rw [t1]; simp only [UInt64.reduceToNat]; omega))
        (by rw [i2, t2]; simp only [UInt64.reduceToNat]; omega)) fun _ _ _ _ m _ => m

/-- Fills the main table. For each length in turn it doubles the table, which then has an entry for
each value of that many bits, and puts in the words of that length. -/
@[noinline] def fill {main aux p slots : UInt64} (m : Mem n c w)
    (h : Room w main aux p slots) : Mem n c w :=
  have hl := h.least
  have two : 2 ≤ 2 ^ p.toNat := Nat.pow_le_pow_right (n := 2) (by decide) hl
  have ha := h.apart
  have hw := h.inside
  have one := toNat_add_of_le (x := main) (y := 1) (z := w) (by
    simp only [UInt64.reduceToNat]; omega)
  let m := (m.setWork main 0 (by omega)).setWork (main + 1) 0
    (by rw [one]; simp only [UInt64.reduceToNat]; omega)
  m.withWork (aux + 33) (h.lt (by simp only [UInt64.reduceToNat]; omega)) fun stop m =>
  let m := place 1 0 stop m h hl
  loop (fun left i pairs _ _ => i.toNat + left.toNat = p.toNat + 1 ∧
      pairs.toNat * 2 ^ (left.toNat + 1) = 2 ^ p.toNat)
    (p - 1) 2 1 stop 0 m (by
      have e : (p - 1).toNat = p.toNat - 1 := UInt64.toNat_sub_of_le p 1 hl
      refine ⟨?_, ?_⟩
      · rw [e]; simp only [UInt64.reduceToNat]; omega
      · rw [e, Nat.sub_add_cancel hl]; exact Nat.one_mul _)
    (fun left i pairs k _ m h0 hi =>
      have e := toNat_pred h0
      have hp := h.most
      have hi' : i.toNat < 16 := by omega
      have quarter : 4 * pairs.toNat * 2 ^ (left - 1).toNat = 2 ^ p.toNat := by
        rw [← hi.2, ← e, Nat.pow_succ, Nat.pow_succ, Nat.mul_comm 4, Nat.mul_assoc,
          Nat.mul_assoc _ 2, Nat.mul_comm 4]
      have hs : 4 * pairs.toNat ≤ 2 ^ p.toNat := by
        rw [← quarter]; exact Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
      let m := double pairs m h hs
      m.withWork (aux + (32 + i)) (h.lt (by
        rw [small_add (by decide) hi' (by decide)]; simp only [UInt64.reduceToNat]; omega))
        fun stop m =>
      .again (i + 1) (2 * pairs) stop 0 (place i k stop m h (by omega)) (by
        have := w.toNat_lt
        rw [small_add (by omega) (show (1 : UInt64).toNat < 2 by decide) (by decide),
          UInt64.toNat_mul, Nat.mod_eq_of_lt (by simp only [UInt64.reduceToNat]; omega)]
        refine ⟨by simp only [UInt64.reduceToNat]; omega, ?_⟩
        rw [← quarter, Nat.pow_succ, Nat.mul_comm _ 2, ← Nat.mul_assoc]
        simp only [UInt64.reduceToNat]
        rw [show 2 * pairs.toNat * 2 = 4 * pairs.toNat by omega]))
    fun _ _ _ _ m _ => m

/-- What to say of a code: 1 if it is complete, 2 if it is one of the two others that distances
may have, 0 if it is neither. -/
@[inline] def verdict (value total : UInt64) : UInt64 :=
  if value = 65536 then 1 else if value = total <<< 15 then if total ≤ 1 then 2 else 0 else 0

/-- Builds the tables of the code that `count` lengths from word `first` give, unless its verdict
is 0. Leaves the verdict in word `aux`. -/
@[noinline] def build {main aux p slots : UInt64} (first count : UInt64) (m : Mem n c w)
    (h : Room w main aux p slots) (hf : first.toNat + count.toNat ≤ w.toNat) : Mem n c w :=
  have at_ : aux.toNat < w.toNat := by have := h.inside; omega
  let m := tally first count (clear m h) h hf
  measure m h fun value total m =>
  let v := verdict value total
  if v = 0 then m.setWork aux 0 at_
  else (fill (sort first count m h hf) h).setWork aux v at_

/-! ## Reading -/

/-- Finds the word that starts `bits` if it has more than `p` bits. Leaves its entry in word `aux`,
or 0 if there is none. -/
@[noinline] def readLong {main aux p slots : UInt64} (bits : UInt64) (m : Mem n c w)
    (h : Room w main aux p slots) : Mem n c w :=
  have at0 : aux.toNat < w.toNat := by have := h.inside; omega
  let x := reversed bits
  loop (fun left i _ _ _ => i.toNat + left.toNat = 16) (15 - p) (p + 1) 0 0 0 m
    (by
      have := h.most
      show (p + 1).toNat + (15 - p).toNat = 16
      rw [UInt64.toNat_sub_of_le 15 p this, UInt64.toNat_add]
      simp only [UInt64.reduceToNat]; omega)
    (fun left i _ _ _ m h0 hi =>
      have e := toNat_pred h0
      have hi' : i.toNat < 16 := by omega
      have at_ : ∀ k : UInt64, k.toNat ≤ 32 → (aux + (k + i)).toNat < w.toNat := fun k hk =>
        h.lt (by rw [small_add (by omega) hi' (by decide)]; omega)
      m.withWork (aux + i) (h.lt (by omega)) fun limit m =>
      if x < limit then
        m.withWork (aux + (16 + i)) (at_ 16 (by decide)) fun shift m =>
        let k := (x >>> (16 - i)) + shift
        if hk : k < slots then
          m.withWork (aux + (48 + k)) (h.entry_lt hk) fun entry m =>
          .stop (m.setWork aux entry at0)
        else .stop (m.setWork aux 0 at0)
      else .again (i + 1) 0 0 0 m (Upto.next (a := 0) (b := 0) (d := 0)
        (a' := 0) (b' := 0) (d' := 0) (by decide) h0 hi))
    fun _ _ _ _ m _ => m.setWork aux 0 at0

/-- Goes on with the entry of the word that starts `bits`, or 0 if none does. It looks at the
lowest 15 bits, the first one lowest. `mask` picks the lowest `p`. -/
@[inline] def read {α : Type} {main aux p slots : UInt64} (mask bits : UInt64) (m : Mem n c w)
    (h : Room w main aux p slots) (hm : mask.toNat = 2 ^ p.toNat - 1)
    (next : UInt64 → Mem n c w → α) : α :=
  m.withWork (main + (bits &&& mask)) (by
    have := h.apart; have := h.inside
    have := Nat.two_pow_pos p.toNat
    have : (bits &&& mask).toNat ≤ mask.toNat := by
      rw [UInt64.toNat_and]; exact Nat.and_le_right
    rw [toNat_add_of_le (z := w) (by omega)]; omega) fun entry m =>
  if entry ≠ 0 then next entry m
  else (readLong bits m h).withWork aux (by have := h.inside; omega) next

/-! ## The tables of a block

| Words | Hold |
|---|---|
| 0 to 2383 | the tables for literals and lengths: 11 bits, 288 symbols |
| 2384 to 2719 | those for distances: 8 bits, 32 symbols |
| the same, earlier | those for the code lengths: 7 bits, 19 symbols |
| 2720 to 3039 | the code lengths of a block, literals first |
-/

/-- The size of the work area, in words. -/
abbrev size : UInt64 := 3040

/-- Where the code lengths are. -/
abbrev lengthsAt : UInt64 := 2720

theorem literals : Room size 0 2048 11 288 := by constructor <;> decide
theorem distances : Room size 2384 2640 8 32 := by constructor <;> decide
theorem lengths : Room size 2384 2640 7 32 := by constructor <;> decide

/-- Builds the tables of a block from its code lengths, `count` for literals and `count'` after them
for distances. Goes on with 1, or with 0 if the lengths are refused. -/
@[inline] def buildBlock {α : Type} (count count' : UInt64) (m : Mem n c size)
    (next : UInt64 → Mem n c size → α) : α :=
  if h : count ≤ 288 then if h' : count' ≤ 32 then if 256 < count then
    have h := UInt64.le_iff_toNat_le.mp h
    have h' := UInt64.le_iff_toNat_le.mp h'
    m.withWork (lengthsAt + 256) (by decide) fun x m =>
    if lengthOf x = 0 then next 0 m
    else (build lengthsAt count m literals (by
        show 2720 + count.toNat ≤ 3040
        have h : count.toNat ≤ 288 := h
        omega)).withWork 2048 (by decide) fun v m =>
      if v = 1 then (build (lengthsAt + count) count' m distances (by
          have both : 2720 + count.toNat + count'.toNat ≤ 3040 :=
            Nat.add_le_add (Nat.add_le_add_left h 2720) h'
          rw [toNat_add_of_le (z := size) (Nat.le_trans (Nat.le_add_right _ _) both)]
          exact both)).withWork 2640 (by decide) fun v m =>
        if v = 0 then next 0 m else next 1 m
      else next 0 m
  else next 0 m else next 0 m else next 0 m

/-- `buildBlock` as a call. -/
@[export lean_gz_codes_build] def buildCall (count count' : UInt64) (m : Mem 0 0 size) :
    Reply 0 0 size :=
  buildBlock count count' m fun v m => m.reply v

/-- Builds the tables of the code for code lengths from its own 19 lengths. Gives 1, or 0 if they
are refused. -/
@[export lean_gz_codes_build_lengths] def buildLengthsCall (m : Mem 0 0 size) : Reply 0 0 size :=
  (build lengthsAt 19 m lengths (by decide)).withWork 2640 (by decide) fun v m =>
    if v = 1 then m.reply 1 else m.reply 0

/-- Reads a literal or a length. -/
@[export lean_gz_codes_read_literal] def readLiteral (bits : UInt64) (m : Mem 0 0 size) :
    Reply 0 0 size := read 2047 bits m literals (by decide) fun entry m => m.reply entry

/-- Reads a distance. -/
@[export lean_gz_codes_read_distance] def readDistance (bits : UInt64) (m : Mem 0 0 size) :
    Reply 0 0 size := read 255 bits m distances (by decide) fun entry m => m.reply entry

/-- Reads a code length. -/
@[export lean_gz_codes_read_length] def readLength (bits : UInt64) (m : Mem 0 0 size) :
    Reply 0 0 size := read 127 bits m lengths (by decide) fun entry m => m.reply entry

end LeanGz.Core.Codes
