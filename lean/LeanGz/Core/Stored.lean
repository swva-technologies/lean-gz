-- SPDX-License-Identifier: MIT
import LeanGz.Core.Memory

/-!
# The stored-block decoder

It decodes a DEFLATE stream of stored blocks and refuses the two compressed kinds. It is
the pilot for the inflate core, and has its shape: one loop with its state in four machine
words, a loop inside it that copies, and calls that stop at a limit and go on later.

A round of the loop first copies what is left of a block, then reads the header of the next
one. So a call that goes on starts in the same place as any other round. A header is checked
whole before its first byte is copied: a block that is cut short, or does not fit, writes nothing.
-/

namespace LeanGz.Core.Stored

/-! ## The five words of the work area

* Word 0: the answer. 0 is done, 1 is more, and from 2 on the refusals.
* Word 1: how many bytes of the input are used.
* Word 2: how many bytes of the output are written.
* Word 3: how many bytes of the block are left to copy.
* Word 4: whether the block is the last one.
-/

variable {n c : UInt64}

/-- Ends a call with an answer, and with the state for the next one. -/
@[inline] def finish (m : Mem n c 5) (status i o left last : UInt64) : Mem n c 5 :=
  ((((m.setWork 0 status (by decide)).setWork 1 i (by decide)).setWork 2 o
    (by decide)).setWork 3 left (by decide)).setWork 4 last (by decide)

/-- Ends a call with a refusal. -/
@[inline] def refuse (m : Mem n c 5) (status : UInt64) : Mem n c 5 :=
  m.setWork 0 status (by decide)

/-! ## The copy -/

/-- While `left` pieces of `size` bytes remain, there is room for them. -/
@[reducible] def Fit (n c : UInt64) (size : Nat) : Known := fun left i o _ _ =>
  i.toNat + size * left.toNat ≤ n.toNat ∧ o.toNat + size * left.toNat ≤ c.toNat

theorem toNat_pred {x : UInt64} (h : x ≠ 0) : (x - 1).toNat + 1 = x.toNat := by
  have : x.toNat ≠ 0 := fun e => h (UInt64.toNat_inj.mp e)
  have := x.toNat_lt
  simp only [UInt64.toNat_sub, UInt64.toNat_one]
  omega

theorem toNat_add_of_le {x y z : UInt64} (h : x.toNat + y.toNat ≤ z.toNat) :
    (x + y).toNat = x.toNat + y.toNat := by
  have := z.toNat_lt
  rw [UInt64.toNat_add]; exact Nat.mod_eq_of_lt (by omega)

theorem Fit.next {size left i o d e : UInt64} (h0 : left ≠ 0)
    (h : Fit n c size.toNat left i o d e) :
    Fit n c size.toNat (left - 1) (i + size) (o + size) d e := by
  have e1 := toNat_pred h0
  obtain ⟨h1, h2⟩ := h
  rw [← e1, Nat.mul_add, Nat.mul_one] at h1 h2
  rw [Fit, toNat_add_of_le (z := n) (by omega), toNat_add_of_le (z := c) (by omega)]
  omega

/-- Copies `count` pieces of eight bytes. -/
@[inline] def copyWords (t : @& Input n) (out : @& Output c) (count i o : UInt64)
    (m : Mem n c 5) (h : Fit n c 8 count i o 0 0) : Mem n c 5 :=
  loop (Fit n c 8) count i o 0 0 m h fun left i o _ _ m h0 h =>
    have := toNat_pred h0
    m.withWord t i (by obtain ⟨h, _⟩ := h; omega) fun v m =>
      .again (i + 8) (o + 8) 0 0 (m.putWord out o v (by obtain ⟨_, h⟩ := h; omega))
        (Fit.next (size := 8) h0 h)

/-- Copies `count` bytes, one at a time. -/
@[inline] def copyBytes (t : @& Input n) (out : @& Output c) (count i o : UInt64)
    (m : Mem n c 5) (h : Fit n c 1 count i o 0 0) : Mem n c 5 :=
  loop (Fit n c 1) count i o 0 0 m h fun left i o _ _ m h0 h =>
    have := toNat_pred h0
    m.withByte t i (by obtain ⟨h, _⟩ := h; omega) fun v m =>
      .again (i + 1) (o + 1) 0 0 (m.putByte out o v (by obtain ⟨_, h⟩ := h; omega))
        (Fit.next (size := 1) h0 h)

theorem split8 (x : UInt64) : 8 * (x >>> 3).toNat + (x &&& 7).toNat = x.toNat := by
  have h3 : (3 : UInt64).toNat % 64 = 3 := by decide
  have h7 : (x &&& 7).toNat = x.toNat % 8 := by
    rw [UInt64.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod x.toNat 3
  rw [UInt64.toNat_shiftRight, h3, Nat.shiftRight_eq_div_pow, h7]
  omega

/-- The bytes that whole words cover. -/
theorem whole (x : UInt64) : (x - (x &&& 7)).toNat = 8 * (x >>> 3).toNat := by
  have := split8 x
  have h : (x &&& 7).toNat ≤ x.toNat := by omega
  rw [UInt64.toNat_sub_of_le _ _ h]
  omega

/-- Copies `count` bytes, eight at a time as far as that goes. -/
@[inline] def copy (t : @& Input n) (out : @& Output c) (count i o : UInt64) (m : Mem n c 5)
    (h : i.toNat + count.toNat ≤ n.toNat ∧ o.toNat + count.toNat ≤ c.toNat) : Mem n c 5 :=
  have hs := split8 count
  have hw := whole count
  let m := copyWords t out (count >>> 3) i o m (by constructor <;> omega)
  copyBytes t out (count &&& 7) (i + (count - (count &&& 7)))
    (o + (count - (count &&& 7))) m (by
    constructor
    · rw [toNat_add_of_le (z := n) (by omega)]; omega
    · rw [toNat_add_of_le (z := c) (by omega)]; omega)

/-! ## The blocks -/

/-- What is left of the block is there, and there is room for it. The call may write up to
`stop`. The loop's words are how much of the input is used, how much of the output is written,
what is left of the block, and whether it is the last one. -/
@[reducible] def Good (n c stop : UInt64) : Known := fun _ i o left _ =>
  i.toNat + left.toNat ≤ n.toNat ∧ o.toNat + left.toNat ≤ c.toNat ∧ o.toNat ≤ stop.toNat

/-- Reads a block's header at `i`, which has `n - i` bytes of input from there. -/
@[inline] def header {rounds stop : UInt64} (t : @& Input n) (i o : UInt64) (m : Mem n c 5)
    (hi : i.toNat ≤ n.toNat) (ho : o.toNat ≤ c.toNat) (hs : o.toNat ≤ stop.toNat) :
    Round n c 5 (Good n c stop) rounds :=
  have en : (n - i).toNat = n.toNat - i.toNat := UInt64.toNat_sub_of_le n i hi
  have ec : (c - o).toNat = c.toNat - o.toNat := UInt64.toNat_sub_of_le c o ho
  if h0 : n - i = 0 then .stop (refuse m 2)
  else
    have h0 : (n - i).toNat ≠ 0 := fun e => h0 (UInt64.toNat_inj.mp e)
    m.withByte t i (by omega) fun first m =>
    if (first >>> 1) &&& 3 ≠ 0 then .stop (refuse m 4)
    else if h5 : n - i < 5 then .stop (refuse m 2)
    else
      have h5 : 5 ≤ (n - i).toNat := Nat.le_of_not_lt h5
      have small : ∀ k : UInt64, k.toNat ≤ 5 → (i + k).toNat = i.toNat + k.toNat :=
        fun k hk => toNat_add_of_le (z := n) (by omega)
      m.withByte t (i + 1) (by rw [small _ (by decide)]; simp only [UInt64.reduceToNat]; omega) fun b1 m =>
      m.withByte t (i + 2) (by rw [small _ (by decide)]; simp only [UInt64.reduceToNat]; omega) fun b2 m =>
      m.withByte t (i + 3) (by rw [small _ (by decide)]; simp only [UInt64.reduceToNat]; omega) fun b3 m =>
      m.withByte t (i + 4) (by rw [small _ (by decide)]; simp only [UInt64.reduceToNat]; omega) fun b4 m =>
      let length := b1 + (b2 <<< 8)
      if length + (b3 + (b4 <<< 8)) ≠ 0xffff then .stop (refuse m 5)
      else if hl : n - i - 5 < length then .stop (refuse m 2)
      else if hc : c - o < length then .stop (refuse m 9)
      else
        .again (i + 5) o length (first &&& 1) m (by
          have hl : length.toNat ≤ (n - i - 5).toNat := Nat.le_of_not_lt hl
          have hc : length.toNat ≤ (c - o).toNat := Nat.le_of_not_lt hc
          rw [UInt64.toNat_sub_of_le _ _ h5] at hl
          have := small 5 (by decide)
          simp only [UInt64.reduceToNat] at hl this
          refine ⟨?_, ?_, hs⟩ <;> omega)

/-- One round: copies what is left of a block, as far as `stop`, then reads the next header. -/
@[inline] def round {rounds stop : UInt64} (t : @& Input n) (out : @& Output c)
    (i o left last : UInt64) (m : Mem n c 5)
    (h : Good n c stop rounds i o left last) : Round n c 5 (Good n c stop) (rounds - 1) :=
  have es : (stop - o).toNat = stop.toNat - o.toNat := UInt64.toNat_sub_of_le stop o h.2.2
  if hr : stop - o < left then
    have hr : (stop - o).toNat < left.toNat := hr
    let m := copy t out (stop - o) i o m (by obtain ⟨_, _, _⟩ := h; constructor <;> omega)
    .stop (finish m 1 (i + (stop - o)) stop (left - (stop - o)) last)
  else
    have hr : left.toNat ≤ (stop - o).toNat := Nat.le_of_not_lt hr
    let m := copy t out left i o m ⟨h.1, h.2.1⟩
    if last ≠ 0 then .stop (finish m 0 (i + left) (o + left) 0 last)
    else
      have ei := toNat_add_of_le (z := n) h.1
      have eo := toNat_add_of_le (z := c) h.2.1
      header t (i + left) (o + left) m (ei ▸ h.1) (eo ▸ h.2.1) (by obtain ⟨_, _, _⟩ := h; omega)

/-- Goes on from a state, and writes at most `limit` more bytes. It is not inlined, so that the
compiled core holds one copy of the loop and not two. -/
@[noinline] def run (t : @& Input n) (out : @& Output c) (limit i o left last : UInt64)
    (m : Mem n c 5) (h : i.toNat + left.toNat ≤ n.toNat ∧ o.toNat + left.toNat ≤ c.toNat) :
    Mem n c 5 :=
  have ec : (c - o).toNat = c.toNat - o.toNat := UInt64.toNat_sub_of_le c o (by
    show o.toNat ≤ c.toNat; omega)
  let more := if limit < c - o then limit else c - o
  have hm : more.toNat ≤ c.toNat - o.toNat := by
    simp only [more]; split
    · next hl => exact ec ▸ Nat.le_of_lt hl
    · exact Nat.le_of_eq ec
  have eo : (o + more).toNat = o.toNat + more.toNat := toNat_add_of_le (z := c) (by omega)
  loop (Good n c (o + more)) (n + 1) i o left last m ⟨h.1, h.2, by omega⟩
    fun _ i o left last m _ h => round t out i o left last m h

/-- One call. `first` is not 0 for the first call for an input. A later one goes on from
what the work area holds, which it checks, so that no work area can lead it outside its memory. -/
@[export lean_gz_stored] def call (n c first limit : UInt64) (t : Input n) (out : Output c)
    (m : Mem n c 5) : Mem n c 5 :=
  if first ≠ 0 then
    Mem.after t out (run t out limit 0 0 0 0 m (by simp))
  else
    m.withWork 1 (by decide) fun i m =>
    m.withWork 2 (by decide) fun o m =>
    m.withWork 3 (by decide) fun left m =>
    m.withWork 4 (by decide) fun last m =>
    if h : i ≤ n ∧ left ≤ n - i ∧ o ≤ c ∧ left ≤ c - o then
      Mem.after t out (run t out limit i o left last m (by
        obtain ⟨h1, h2, h3, h4⟩ := h
        have h1 : i.toNat ≤ n.toNat := h1
        have h2 : left.toNat ≤ (n - i).toNat := h2
        have h3 : o.toNat ≤ c.toNat := h3
        have h4 : left.toNat ≤ (c - o).toNat := h4
        rw [UInt64.toNat_sub_of_le _ _ ‹_›] at h2 h4
        omega))
    else Mem.after t out (refuse m 2)

end LeanGz.Core.Stored
