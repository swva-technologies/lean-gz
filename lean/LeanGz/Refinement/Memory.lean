-- SPDX-License-Identifier: MIT
import LeanGz.Core.Memory

/-!
# How to prove something of a core

What each load and store does, and the rule for the one loop.
-/

namespace LeanGz

/-- An access that keeps to its region is one that a call may make. -/
theorem Access.Inside.allowed {a : Access} {n c w : Nat} (h : a.Inside n c w)
    (earlier : List Access) : a.Allowed n c (8 * w) earlier := by
  simp only [Access.Inside, Access.Allowed] at h ⊢
  split at h <;> simp_all

namespace Core

/-- The memory that a call is given. -/
def given (n c w : UInt64) (before : Memory) : Mem n c w :=
  ⟨before, before, [], 0, fun _ h => (by cases h),
    fun _ h => absurd rfl h, fun _ h => absurd rfl h⟩

namespace Mem

variable {n c w : UInt64} (m : Mem n c w)

@[simp] theorem now_noteInput (i k : UInt64) (h : i.toNat + k.toNat ≤ n.toNat) :
    (m.noteInput i k h).now = m.now := rfl
@[simp] theorem before_noteInput (i k : UInt64) (h : i.toNat + k.toNat ≤ n.toNat) :
    (m.noteInput i k h).before = m.before := rfl
@[simp] theorem rounds_noteInput (i k : UInt64) (h : i.toNat + k.toNat ≤ n.toNat) :
    (m.noteInput i k h).rounds = m.rounds := rfl
@[simp] theorem now_noteWork (i : UInt64) (h : i.toNat < w.toNat) :
    (m.noteWork i h).now = m.now := rfl
@[simp] theorem before_noteWork (i : UInt64) (h : i.toNat < w.toNat) :
    (m.noteWork i h).before = m.before := rfl
@[simp] theorem rounds_noteWork (i : UInt64) (h : i.toNat < w.toNat) :
    (m.noteWork i h).rounds = m.rounds := rfl
/-- A load of the work area goes on with what the word holds. -/
theorem withWork_eq {α : Type} (i : UInt64) (h : i.toNat < w.toNat)
    (next : UInt64 → Mem n c w → α) :
    m.withWork i h next = next (m.now.work i.toNat) (m.noteWork i h) := rfl
@[simp] theorem now_tick : m.tick.now = m.now := rfl
@[simp] theorem before_tick : m.tick.before = m.before := rfl
@[simp] theorem rounds_tick : m.tick.rounds = m.rounds + 1 := rfl
@[simp] theorem work_putByte (o : Output c) (i v : UInt64) (h : i.toNat + 1 ≤ c.toNat) :
    (m.putByte o i v h).now.work = m.now.work := rfl
@[simp] theorem before_putByte (o : Output c) (i v : UInt64) (h : i.toNat + 1 ≤ c.toNat) :
    (m.putByte o i v h).before = m.before := rfl
@[simp] theorem rounds_putByte (o : Output c) (i v : UInt64) (h : i.toNat + 1 ≤ c.toNat) :
    (m.putByte o i v h).rounds = m.rounds := rfl
@[simp] theorem before_putWord (o : Output c) (i v : UInt64) (h : i.toNat + 8 ≤ c.toNat) :
    (m.putWord o i v h).before = m.before := rfl
@[simp] theorem rounds_putWord (o : Output c) (i v : UInt64) (h : i.toNat + 8 ≤ c.toNat) :
    (m.putWord o i v h).rounds = m.rounds := rfl
@[simp] theorem output_setWork (i v : UInt64) (h : i.toNat < w.toNat) :
    (m.setWork i v h).now.output = m.now.output := rfl
@[simp] theorem work_setWork (i v : UInt64) (h : i.toNat < w.toNat) (j : Nat) :
    (m.setWork i v h).now.work j = if j = i.toNat then v else m.now.work j := rfl
@[simp] theorem before_setWork (i v : UInt64) (h : i.toNat < w.toNat) :
    (m.setWork i v h).before = m.before := rfl
@[simp] theorem rounds_setWork (i v : UInt64) (h : i.toNat < w.toNat) :
    (m.setWork i v h).rounds = m.rounds := rfl

end Mem

/-- Byte `k` of a number of several bytes. -/
theorem littleEndian_byte (l : List UInt8) (k : Nat) :
    UInt8.ofNat (littleEndian l / 256 ^ k) = l.getD k 0 := by
  induction l generalizing k with
  | nil => simp [littleEndian]
  | cons b l ih =>
    cases k with
    | zero =>
      apply UInt8.toNat_inj.mp
      have := b.toNat_lt
      simp only [littleEndian, Nat.pow_zero, Nat.div_one, UInt8.toNat_ofNat', List.getD_cons_zero]
      omega
    | succ k =>
      have := b.toNat_lt
      rw [littleEndian, Nat.pow_succ', ← Nat.div_div_eq_div_mul,
        show (b.toNat + 256 * littleEndian l) / 256 = littleEndian l by omega, ih,
        List.getD_cons_succ]

theorem littleEndian_lt (l : List UInt8) : littleEndian l < 256 ^ l.length := by
  induction l with
  | nil => simp [littleEndian]
  | cons b l ih =>
    have := b.toNat_lt
    rw [littleEndian, List.length_cons, Nat.pow_succ']
    omega

/-- The byte that a byte's load and store leave. -/
theorem putByte_inputByte {n c w : UInt64} (m m' : Mem n c w) (t : Input n) (out : Output c)
    (i o : UInt64) {a b : Nat} (hi : i.toNat = a)
    (ho : o.toNat = b) (h h') (p : Nat) :
    (m.putByte out o (m'.inputByte t i h) h').now.output p =
      if b ≤ p ∧ p < b + 1 then t.bytes.getD (a + (p - b)) 0
      else m.now.output p := by
  subst hi ho
  simp only [Mem.putByte, Mem.stored, Mem.inputByte]
  split
  · rw [show i.toNat + (p - o.toNat) = i.toNat by omega]; simp
  · rfl

/-- The bytes that a word's load and store leave. -/
theorem putWord_inputWord {n c w : UInt64} (m m' : Mem n c w) (t : Input n) (out : Output c)
    (i o : UInt64) {a b : Nat} (hi : i.toNat = a)
    (ho : o.toNat = b) (h h') (p : Nat) :
    (m.putWord out o (m'.inputWord t i h) h').now.output p =
      if b ≤ p ∧ p < b + 8 then t.bytes.getD (a + (p - b)) 0
      else m.now.output p := by
  subst hi ho
  simp only [Mem.putWord, Mem.stored, Mem.inputWord]
  split
  · have small : littleEndian ((t.bytes.drop i.toNat).take 8) < 2 ^ 64 :=
      Nat.lt_of_lt_of_le (littleEndian_lt _) (Nat.le_trans
        (Nat.pow_le_pow_right (by decide) (by rw [List.length_take]; exact Nat.min_le_left _ _))
        (by decide))
    rw [UInt64.toNat_ofNat_of_lt' small, littleEndian_byte]
    simp only [List.getD_eq_getElem?_getD]
    rw [List.getElem?_take_of_lt (by omega), List.getElem?_drop]
  · rfl

/-- How to prove something of a loop. `P` holds before each round, and `Q` of its result. -/
theorem loop_rule {n c w : UInt64} {α : Type} {known : Known}
    {round : (left a b d e : UInt64) → Mem n c w → left ≠ 0 → known left a b d e →
      Round n c w known α (left - 1)}
    {done : (a b d e : UInt64) → Mem n c w → known 0 a b d e → α}
    (P : UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → Mem n c w → Prop) (Q : α → Prop)
    (step : ∀ left a b d e m h0 h, P left a b d e m → match round left a b d e m.tick h0 h with
      | .again a b d e m _ => P (left - 1) a b d e m
      | .stop result => Q result)
    (out : ∀ a b d e m h, P 0 a b d e m → Q (done a b d e m h))
    {left a b d e : UInt64} {m : Mem n c w} (h : known left a b d e) (start : P left a b d e m) :
    Q (loop known left a b d e m h round done) := by
  fun_induction loop known left a b d e m h round done with
  | case1 a b d e m h => exact out a b d e m h start
  | case2 left a b d e m h h0 a' b' d' e' m' h' hr ih =>
    have := step left a b d e m h0 h start
    rw [hr] at this; exact ih this
  | case3 left a b d e m h h0 result hr =>
    have := step left a b d e m h0 h start
    rw [hr] at this; exact this

end Core

end LeanGz
