-- SPDX-License-Identifier: MIT
import LeanGz.Memory.Impl

/-!
# How to prove something of a core

What each load and store does, the rules for the two loops, and what lending a part of the memory does.
-/

namespace LeanGz

/-- Every byte that an access covers was stored to by an earlier one. -/
def Access.ReadsBack (a : Access) (earlier : List Access) : Prop :=
  a.region = .output → a.store = false →
    ∀ p, a.Covers p → ∃ w ∈ earlier, w.region = .output ∧ w.store ∧ w.Covers p

/-- An access that keeps to its region is one that a call may make, if what it reads of the output
was written before. -/
theorem Access.Inside.allowed {a : Access} {n c w : Nat} (h : a.Inside n c w)
    {earlier : List Access} (back : a.ReadsBack earlier) : a.Allowed n c (8 * w) earlier := by
  obtain ⟨region, store, start, length⟩ := a
  cases region <;> cases store <;> first | exact h | exact back rfl rfl

/-- Where there is no output, nothing is read back. -/
theorem Access.Inside.readsBack {a : Access} {n w : Nat} (h : a.Inside n 0 w)
    (earlier : List Access) : a.ReadsBack earlier := by
  obtain ⟨region, store, start, length⟩ := a
  rintro rfl _ p ⟨h1, h2⟩
  simp only [Access.Inside] at h h1 h2
  omega

/-- What a call may rely on, from its loads and stores with the last one first. Each byte that it read
of the output was there before the call, below `first`, or was stored earlier in it. And it has
stored every byte from `first` to before `o`. -/
structure Backed (first o : Nat) (log : List Access) : Prop where
  /-- Every load. -/
  loads : ∀ later a earlier, log = later ++ a :: earlier → a.region = .output → a.store = false →
    ∀ p, a.Covers p → p < first ∨ ∃ w ∈ earlier, w.region = .output ∧ w.store ∧ w.Covers p
  /-- Every byte. -/
  stores : ∀ p, first ≤ p → p < o → ∃ w ∈ log, w.region = .output ∧ w.store ∧ w.Covers p

namespace Backed

variable {first o : Nat} {log : List Access}

theorem nil (first : Nat) : Backed first first [] :=
  ⟨fun _ _ _ e => (by simp at e), fun _ h h' => absurd h' (Nat.not_lt.mpr h)⟩

theorem cons (h : Backed first o log) (a : Access) {o' : Nat}
    (load : a.region = .output → a.store = false → a.start + a.length ≤ max first o)
    (store : ∀ p, o ≤ p → p < o' → a.region = .output ∧ a.store ∧ a.Covers p) :
    Backed first o' (a :: log) where
  loads later b earlier e hr hs p hp := by
    cases later with
    | nil =>
      cases e
      have := load hr hs
      have := hp.2
      by_cases hf : p < first
      · exact .inl hf
      · exact .inr (h.stores p (by omega) (by omega))
    | cons _ later => cases e; exact h.loads later b earlier rfl hr hs p hp
  stores p hp hp' := by
    by_cases hlt : p < o
    · exact (h.stores p hp hlt).imp fun _ ⟨hw, h⟩ => ⟨.tail _ hw, h⟩
    · exact ⟨a, .head _, store p (by omega) hp'⟩

/-- An access of the input or of the work area changes nothing. -/
theorem other (h : Backed first o log) (a : Access) (ha : a.region ≠ .output) :
    Backed first o (a :: log) :=
  h.cons a (fun e => absurd e ha) fun _ h1 h2 => absurd h2 (Nat.not_lt.mpr h1)

/-- A load of bytes that are there. -/
theorem load (h : Backed first o log) (start length : Nat) (hl : start + length ≤ o) :
    Backed first o (⟨.output, false, start, length⟩ :: log) :=
  h.cons _ (fun _ _ => Nat.le_trans hl (Nat.le_max_right _ _)) fun _ h1 h2 =>
    absurd h2 (Nat.not_lt.mpr h1)

/-- A store of bytes that leaves no gap. -/
theorem store (h : Backed first o log) (start length : Nat) {o' : Nat} (h1 : start ≤ o)
    (h2 : o' ≤ max o (start + length)) :
    Backed first o' (⟨.output, true, start, length⟩ :: log) :=
  h.cons _ (fun _ e => by cases e) fun _ p1 p2 => ⟨rfl, rfl, by
    constructor <;> simp only <;> omega⟩

end Backed

namespace Core

theorem Input.sized {n : UInt64} (t : Input n) : t.bytes.length = n.toNat := by
  rw [Input.bytes, List.length_map, List.length_range]

@[simp] theorem Input.address_of {n : UInt64} (address : UInt64) (source : UInt64 → UInt8) :
    (of address source : Input n).address = address := rfl

/-- The input that a call is given. Its first byte is at `address`. -/
noncomputable def handed (n address : UInt64) (bytes : List UInt8) : Input n :=
  .of address fun a => bytes.getD (a - address).toNat 0

/-- A place in memory, less the address that it is counted from. -/
theorem place_sub (address : UInt64) {k : Nat} (h : k < 2 ^ 64) :
    (address + .ofNat k - address).toNat = k := by
  rw [show address + .ofNat k - address = .ofNat k by
    rw [UInt64.add_comm, UInt64.add_sub_cancel], UInt64.toNat_ofNat_of_lt' h]

@[simp] theorem bytes_handed {n : UInt64} (address : UInt64) {bytes : List UInt8} (h : bytes.length = n.toNat) :
    (handed n address bytes).bytes = bytes := by
  refine List.ext_getElem (by rw [Input.sized, h]) fun k h1 h2 => ?_
  have hk : k < 2 ^ 64 := Nat.lt_trans (h ▸ h2) n.toNat_lt
  simp only [Input.bytes, handed, Input.source_of, Input.address_of, List.getElem_map, List.getElem_range, place_sub address hk]
  exact (List.getElem_eq_getD (fallback := 0)).symm

/-- The memory that a call is given. -/
noncomputable def given (n c w : UInt64) (before : Memory) : Mem n c w :=
  .of ⟨#[], rfl⟩ ⟨before, before, [], 0, fun _ h => (by cases h),
    fun _ h => absurd rfl h, fun _ h => absurd rfl h⟩

namespace Mem

variable {n c w : UInt64} (m : Mem n c w)

@[simp] theorem before_of (place : Place) (r : Record n c w) : (of place r).before = r.before := by
  rw [before, record_of]

@[simp] theorem now_of (place : Place) (r : Record n c w) : (of place r).now = r.now := by
  rw [now, record_of]

@[simp] theorem log_of (place : Place) (r : Record n c w) : (of place r).log = r.log := by
  rw [log, record_of]

@[simp] theorem rounds_of (place : Place) (r : Record n c w) : (of place r).rounds = r.rounds := by
  rw [rounds, record_of]

/-- Everything on the list keeps to its region. -/
theorem inside : ∀ a ∈ m.log, a.Inside n.toNat c.toNat w.toNat := m.record.inside

/-- What changed is on the list. -/
theorem honest : Honest m.before m.now m.log := m.record.honest

/-- The place makes no difference in the model. -/
theorem of_place (place place' : Place) (r : Record n c w) : of place r = of place' r := by
  obtain ⟨_, rfl⟩ := place
  obtain ⟨_, rfl⟩ := place'
  rfl

@[simp] theorem log_noteInput (i k : UInt64) (h : i.toNat + k.toNat ≤ n.toNat) :
    (m.noteInput i k h).log = ⟨.input, false, i.toNat, k.toNat⟩ :: m.log := log_of ..

@[simp] theorem log_noteOutput (i k : UInt64) (h : i.toNat + k.toNat ≤ c.toNat) :
    (m.noteOutput i k h).log = ⟨.output, false, i.toNat, k.toNat⟩ :: m.log := log_of ..

@[simp] theorem log_noteWork (i : UInt64) (h : i.toNat < w.toNat) :
    (m.noteWork i h).log = ⟨.work, false, 8 * i.toNat, 8⟩ :: m.log := log_of ..

@[simp] theorem log_tick : m.tick.log = m.log := log_of ..

@[simp] theorem log_putByte (o : Output c) (i v : UInt64) (h : i.toNat + 1 ≤ c.toNat) :
    (m.putByte o i v h).log = ⟨.output, true, i.toNat, 1⟩ :: m.log := log_of ..

@[simp] theorem log_putHalf (o : Output c) (i v : UInt64) (h : i.toNat + 4 ≤ c.toNat) :
    (m.putHalf o i v h).log = ⟨.output, true, i.toNat, 4⟩ :: m.log := log_of ..

@[simp] theorem log_putWord (o : Output c) (i v : UInt64) (h : i.toNat + 8 ≤ c.toNat) :
    (m.putWord o i v h).log = ⟨.output, true, i.toNat, 8⟩ :: m.log := log_of ..

@[simp] theorem log_setWork (i v : UInt64) (h : i.toNat < w.toNat) :
    (m.setWork i v h).log = ⟨.work, true, 8 * i.toNat, 8⟩ :: m.log := log_of ..

@[simp] theorem now_noteInput (i k : UInt64) (h : i.toNat + k.toNat ≤ n.toNat) :
    (m.noteInput i k h).now = m.now := now_of ..

@[simp] theorem before_noteInput (i k : UInt64) (h : i.toNat + k.toNat ≤ n.toNat) :
    (m.noteInput i k h).before = m.before := before_of ..

@[simp] theorem rounds_noteInput (i k : UInt64) (h : i.toNat + k.toNat ≤ n.toNat) :
    (m.noteInput i k h).rounds = m.rounds := rounds_of ..

@[simp] theorem now_noteOutput (i k : UInt64) (h : i.toNat + k.toNat ≤ c.toNat) :
    (m.noteOutput i k h).now = m.now := now_of ..

@[simp] theorem before_noteOutput (i k : UInt64) (h : i.toNat + k.toNat ≤ c.toNat) :
    (m.noteOutput i k h).before = m.before := before_of ..

@[simp] theorem rounds_noteOutput (i k : UInt64) (h : i.toNat + k.toNat ≤ c.toNat) :
    (m.noteOutput i k h).rounds = m.rounds := rounds_of ..

@[simp] theorem now_noteWork (i : UInt64) (h : i.toNat < w.toNat) :
    (m.noteWork i h).now = m.now := now_of ..

@[simp] theorem before_noteWork (i : UInt64) (h : i.toNat < w.toNat) :
    (m.noteWork i h).before = m.before := before_of ..

@[simp] theorem rounds_noteWork (i : UInt64) (h : i.toNat < w.toNat) :
    (m.noteWork i h).rounds = m.rounds := rounds_of ..

/-- A load of the work area gives what the word holds. -/
theorem workWord_eq (i : UInt64) (h) : m.workWord i h = m.now.work i.toNat := rfl

/-- A load of the work area goes on with what the word holds. -/
theorem withWork_eq {α : Type} (i : UInt64) (h : i.toNat < w.toNat)
    (next : UInt64 → Mem n c w → α) :
    m.withWork i h next = next (m.now.work i.toNat) (m.noteWork i h) := by
  rw [← now_noteWork m i h]; rfl

@[simp] theorem now_tick : m.tick.now = m.now := now_of ..

@[simp] theorem before_tick : m.tick.before = m.before := before_of ..

@[simp] theorem rounds_tick : m.tick.rounds = m.rounds + 1 := rounds_of ..

@[simp] theorem work_putByte (o : Output c) (i v : UInt64) (h : i.toNat + 1 ≤ c.toNat) :
    (m.putByte o i v h).now.work = m.now.work := by
  simp only [putByte, now_of]; rfl

@[simp] theorem work_putHalf (o : Output c) (i v : UInt64) (h : i.toNat + 4 ≤ c.toNat) :
    (m.putHalf o i v h).now.work = m.now.work := by
  simp only [putHalf, now_of]; rfl

@[simp] theorem work_putWord (o : Output c) (i v : UInt64) (h : i.toNat + 8 ≤ c.toNat) :
    (m.putWord o i v h).now.work = m.now.work := by
  simp only [putWord, now_of]; rfl

@[simp] theorem before_putByte (o : Output c) (i v : UInt64) (h : i.toNat + 1 ≤ c.toNat) :
    (m.putByte o i v h).before = m.before := before_of ..

@[simp] theorem rounds_putByte (o : Output c) (i v : UInt64) (h : i.toNat + 1 ≤ c.toNat) :
    (m.putByte o i v h).rounds = m.rounds := rounds_of ..

@[simp] theorem before_putHalf (o : Output c) (i v : UInt64) (h : i.toNat + 4 ≤ c.toNat) :
    (m.putHalf o i v h).before = m.before := before_of ..

@[simp] theorem rounds_putHalf (o : Output c) (i v : UInt64) (h : i.toNat + 4 ≤ c.toNat) :
    (m.putHalf o i v h).rounds = m.rounds := rounds_of ..

@[simp] theorem before_putWord (o : Output c) (i v : UInt64) (h : i.toNat + 8 ≤ c.toNat) :
    (m.putWord o i v h).before = m.before := before_of ..

@[simp] theorem rounds_putWord (o : Output c) (i v : UInt64) (h : i.toNat + 8 ≤ c.toNat) :
    (m.putWord o i v h).rounds = m.rounds := rounds_of ..

@[simp] theorem output_setWork (i v : UInt64) (h : i.toNat < w.toNat) :
    (m.setWork i v h).now.output = m.now.output := by
  simp only [setWork, now_of]; rfl

@[simp] theorem work_setWork (i v : UInt64) (h : i.toNat < w.toNat) (j : Nat) :
    (m.setWork i v h).now.work j = if j = i.toNat then v else m.now.work j := congrFun (congrArg Memory.work (now_of ..)) j

@[simp] theorem before_setWork (i v : UInt64) (h : i.toNat < w.toNat) :
    (m.setWork i v h).before = m.before := before_of ..

@[simp] theorem rounds_setWork (i v : UInt64) (h : i.toNat < w.toNat) :
    (m.setWork i v h).rounds = m.rounds := rounds_of ..

end Mem

section

variable (n c w : UInt64) (before : Memory)

@[simp] theorem before_given : (given n c w before).before = before := Mem.before_of ..

@[simp] theorem now_given : (given n c w before).now = before := Mem.now_of ..

@[simp] theorem log_given : (given n c w before).log = [] := Mem.log_of ..

@[simp] theorem rounds_given : (given n c w before).rounds = 0 := Mem.rounds_of ..

end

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
theorem putByte_inputByte {n c w : UInt64} {m0 : Mem n c w} (m m' : Mem n c w) (t : Input n) (out : Output c)
    (i o : UInt64) {a b : Nat} (hi : i.toNat = a)
    (ho : o.toNat = b) (h h') (same : m.now = m0.now) (p : Nat) :
    (m.putByte out o (m'.inputByte t i h) h').now.output p =
      if b ≤ p ∧ p < b + 1 then t.bytes.getD (a + (p - b)) 0
      else m0.now.output p := by
  subst hi ho
  rw [← same]
  simp only [Mem.putByte, Mem.now_of, Record.stored, Mem.inputByte]
  split
  · rw [show i.toNat + (p - o.toNat) = i.toNat by omega]; simp
  · rfl

/-- The bytes that a word's load and store leave. -/
theorem putWord_inputWord {n c w : UInt64} {m0 : Mem n c w} (m m' : Mem n c w) (t : Input n) (out : Output c)
    (i o : UInt64) {a b : Nat} (hi : i.toNat = a)
    (ho : o.toNat = b) (h h') (same : m.now = m0.now) (p : Nat) :
    (m.putWord out o (m'.inputWord t i h) h').now.output p =
      if b ≤ p ∧ p < b + 8 then t.bytes.getD (a + (p - b)) 0
      else m0.now.output p := by
  subst hi ho
  rw [← same]
  simp only [Mem.putWord, Mem.now_of, Record.stored, Mem.inputWord]
  split
  · have small : littleEndian ((t.bytes.drop i.toNat).take 8) < 2 ^ 64 :=
      Nat.lt_of_lt_of_le (littleEndian_lt _) (Nat.le_trans
        (Nat.pow_le_pow_right (by decide) (by rw [List.length_take]; exact Nat.min_le_left _ _))
        (by decide))
    rw [UInt64.toNat_ofNat_of_lt' small, littleEndian_byte]
    simp only [List.getD_eq_getElem?_getD]
    rw [List.getElem?_take_of_lt (by omega), List.getElem?_drop]
  · rfl

/-- Says what memory holds without the loads and counted rounds on the way. -/
macro "plain" place:(Lean.Parser.Tactic.location)? : tactic => `(tactic|
  simp only [Mem.now_tick, Mem.now_noteWork, Mem.now_noteInput, Mem.now_noteOutput,
    Mem.workWord_eq] $[$place]?)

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

/-- The same for a loop with six words. -/
theorem wideLoop_rule {n c w : UInt64} {α : Type} {known : WideKnown}
    {round : (left a b d e f g : UInt64) → Mem n c w → left ≠ 0 → known left a b d e f g →
      WideRound n c w known α (left - 1)}
    {done : (a b d e f g : UInt64) → Mem n c w → known 0 a b d e f g → α}
    (P : (left a b d e f g : UInt64) → Mem n c w → Prop) (Q : α → Prop)
    (step : ∀ left a b d e f g m h0 h, P left a b d e f g m →
      match round left a b d e f g m.tick h0 h with
      | .again a b d e f g m _ => P (left - 1) a b d e f g m
      | .stop result => Q result)
    (out : ∀ a b d e f g m h, P 0 a b d e f g m → Q (done a b d e f g m h))
    {left a b d e f g : UInt64} {m : Mem n c w} (h : known left a b d e f g)
    (start : P left a b d e f g m) :
    Q (wideLoop known left a b d e f g m h round done) := by
  fun_induction wideLoop known left a b d e f g m h round done with
  | case1 a b d e f g m h => exact out a b d e f g m h start
  | case2 left a b d e f g m h h0 a' b' d' e' f' g' m' h' hr ih =>
    have := step left a b d e f g m h0 h start
    rw [hr] at this; exact ih this
  | case3 left a b d e f g m h h0 result hr =>
    have := step left a b d e f g m h0 h start
    rw [hr] at this; exact this

end Core

end LeanGz

/-! ## What a part of a core leaves -/

namespace LeanGz.Core.Codes

variable {n c w : UInt64}

/-- From `m` to `m'` there were `k` rounds, and only words of the work area in `changed` are not
what they were. -/
structure Step (m m' : Mem n c w) (k : Nat) (changed : Nat → Prop) : Prop where
  /-- The rounds. -/
  rounds : m'.rounds = m.rounds + k
  /-- It is the same call. -/
  before : m'.before = m.before
  /-- The output region is as it was. -/
  output : m'.now.output = m.now.output
  /-- So are the other words. -/
  same : ∀ j, ¬ changed j → m'.now.work j = m.now.work j
  /-- Nothing was read back from the output that was not there. -/
  backed : ∀ first o, Backed first o m.log → Backed first o m'.log

namespace Step

variable {m m' m'' : Mem n c w} {k k' : Nat} {s s' : Nat → Prop}

theorem refl : Step m m 0 s := ⟨rfl, rfl, rfl, fun _ _ => rfl, fun _ _ h => h⟩

theorem mono (h : Step m m' k s) (hs : ∀ j, s j → s' j) : Step m m' k s' :=
  ⟨h.rounds, h.before, h.output, fun j hj => h.same j fun hs' => hj (hs j hs'),
    h.backed⟩

theorem trans (h : Step m m' k s) (h' : Step m' m'' k' s) : Step m m'' (k + k') s :=
  ⟨by rw [h'.rounds, h.rounds, Nat.add_assoc], h'.before.trans h.before, h'.output.trans h.output,
    fun j hj => (h'.same j hj).trans (h.same j hj),
    fun _ _ hb => h'.backed _ _ (h.backed _ _ hb)⟩

theorem tick (h : Step m m' k s) : Step m m'.tick (k + 1) s :=
  ⟨by rw [Mem.rounds_tick, h.rounds, Nat.add_assoc], by rw [Mem.before_tick, h.before],
    by rw [Mem.now_tick, h.output], fun j hj => by rw [Mem.now_tick, h.same j hj],
    fun _ _ hb => by rw [Mem.log_tick]; exact h.backed _ _ hb⟩

theorem note (h : Step m m' k s) (i : UInt64) (hi) : Step m (m'.noteWork i hi) k s :=
  ⟨by rw [Mem.rounds_noteWork, h.rounds], by rw [Mem.before_noteWork, h.before],
    by rw [Mem.now_noteWork, h.output], fun j hj => by rw [Mem.now_noteWork, h.same j hj],
    fun _ _ hb => by rw [Mem.log_noteWork]; exact (h.backed _ _ hb).other _ (by simp)⟩

/-- A load of the work area before the rest makes no difference. -/
theorem after_note {i : UInt64} {hi} (h : Step (m.noteWork i hi) m' k s) : Step m m' k s := by
  simpa only [Nat.zero_add] using (refl.note i hi).trans h

theorem input (h : Step m m' k s) (i length : UInt64) (hi) :
    Step m (m'.noteInput i length hi) k s :=
  ⟨by rw [Mem.rounds_noteInput, h.rounds], by rw [Mem.before_noteInput, h.before],
    by rw [Mem.now_noteInput, h.output], fun j hj => by rw [Mem.now_noteInput, h.same j hj],
    fun _ _ hb => by rw [Mem.log_noteInput]; exact (h.backed _ _ hb).other _ (by simp)⟩

theorem set (h : Step m m' k s) (i v : UInt64) (hi) (hs : s i.toNat) :
    Step m (m'.setWork i v hi) k s :=
  ⟨by rw [Mem.rounds_setWork, h.rounds], by rw [Mem.before_setWork, h.before],
    by rw [Mem.output_setWork, h.output], fun j hj => by
    rw [Mem.work_setWork, ite_eq_right fun e => hj (by rw [e]; exact hs)]; exact h.same j hj,
    fun _ _ hb => by rw [Mem.log_setWork]; exact (h.backed _ _ hb).other _ (by simp)⟩

theorem cast (h : Step m m' k s) (e : k = k') : Step m m' k' s := e ▸ h

end Step

end LeanGz.Core.Codes

/-!
## What lending memory to another core does

The other core runs on memory like that of a call of its own (`given`). These theorems carry what is
known of it over to the memory that it was lent from.
-/

namespace LeanGz

namespace Backed

variable {first o o' : Nat} {log log' : List Access}

/-- One list after another. -/
theorem append (h : Backed first o log) (h' : Backed o o' log') :
    Backed first o' (log' ++ log) where
  loads later a earlier e hr hs p hp := by
    rcases List.append_eq_append_iff.mp e with ⟨l, rfl, h2⟩ | ⟨l, h1, h2⟩
    · exact h.loads l a earlier h2 hr hs p hp
    · cases l with
      | nil => exact h.loads [] a earlier (by simpa using h2.symm) hr hs p hp
      | cons b l =>
        simp only [List.cons_append, List.cons.injEq] at h2
        obtain ⟨rfl, rfl⟩ := h2
        rcases h'.loads later a l h1 hr hs p hp with h3 | h3
        · by_cases h4 : p < first
          · exact .inl h4
          · exact .inr ((h.stores p (by omega) h3).imp fun _ ⟨hw, h⟩ =>
              ⟨List.mem_append_right _ hw, h⟩)
        · exact .inr (h3.imp fun _ ⟨hw, h⟩ => ⟨List.mem_append_left _ hw, h⟩)
  stores p h1 h2 := by
    by_cases h3 : p < o
    · exact (h.stores p h1 h3).imp fun _ ⟨hw, h⟩ => ⟨List.mem_append_right _ hw, h⟩
    · exact (h'.stores p (by omega) h2).imp fun _ ⟨hw, h⟩ => ⟨List.mem_append_left _ hw, h⟩

/-- Accesses that fall elsewhere in the input and the work area. -/
theorem placed (h : Backed first o log) (start : Nat) :
    Backed first o (log.map (·.placed .input start)) := by
  have out : ∀ a : Access, (a.placed .input start).region = .output →
      a.region = .output ∧ a.placed .input start = a := fun a h => by
    obtain ⟨region, store, first, length⟩ := a
    cases region
    · cases h
    · exact ⟨rfl, rfl⟩
    · cases h
  have back : ∀ a : Access, a.region = .output → a.placed .input start = a := fun a h => by
    obtain ⟨region, store, first, length⟩ := a
    cases h; rfl
  constructor
  · intro later a earlier e hr hs p hp
    obtain ⟨l1, l2, rfl, rfl, h2⟩ := List.map_eq_append_iff.mp e
    obtain ⟨b, l3, rfl, rfl, rfl⟩ := List.map_eq_cons_iff.mp h2
    obtain ⟨hb, eb⟩ := out b hr
    rw [eb] at hs hp
    exact (h.loads l1 b l3 rfl hb hs p hp).imp id fun ⟨w, hw, h1, h2⟩ =>
      ⟨w, List.mem_map.mpr ⟨w, hw, back w h1⟩, h1, h2⟩
  · intro p h1 h2
    obtain ⟨w, hw, h3, h4⟩ := h.stores p h1 h2
    exact ⟨w, List.mem_map.mpr ⟨w, hw, back w h3⟩, h3, h4⟩

/-- Accesses of a core that got no output. Its input was input, or bytes of the output that are
there. -/
theorem read (h : Backed first o log) {n w start : Nat} {source : Region}
    (hs : source = .input ∨ source = .output ∧ start + n ≤ o) {log' : List Access}
    (inside : ∀ a ∈ log', a.Inside n 0 w) :
    Backed first o (log'.map (·.placed source start) ++ log) := by
  induction log' with
  | nil => exact h
  | cons a l ih =>
    have ih := ih fun b hb => inside b (.tail _ hb)
    have ha := inside a (.head _)
    obtain ⟨region, store, first, length⟩ := a
    cases region <;> cases store <;> simp only [Access.Inside] at ha
    · rcases hs with rfl | ⟨rfl, hs⟩
      · exact ih.other _ (by simp [Access.placed])
      · exact ih.load (start + first) length (by omega)
    · exact ih.load first length (by omega)
    · exact ih.store first length (by omega) (by omega)
    · exact ih.other _ (by simp [Access.placed])
    · exact ih.other _ (by simp [Access.placed])

end Backed

/-- The memory when the call ended that gave this reply. -/
noncomputable def Core.Reply.mem {n c w : UInt64} (r : Reply n c w) : Mem n c w := .of ⟨#[], rfl⟩ r.record

@[simp] theorem Core.Mem.mem_reply {n c w : UInt64} (m : Mem n c w) (v : UInt64) : (m.reply v).mem = m := by
  obtain ⟨place, _, r, rfl⟩ := m
  exact (congrArg (of _) (record_of place r)).trans (of_place _ place r)

namespace Core.Mem

variable {n c w n' c' w' : UInt64}

/-- The part of the input that another core gets. -/
noncomputable def inputFrom (t : Input n) (start size : UInt64) : Input size :=
  ⟨t.address + start, t.isSource, t.one⟩

/-- The same from the output region. -/
noncomputable def outputFrom (m : Mem n c w) (o : Output c) (start size : UInt64) : Input size :=
  .of (o.address + start) fun a => m.now.output (a - o.address).toNat

/-- That part is the bytes from `start` on, so the address was the right one. -/
theorem bytes_inputFrom (t : Input n) (start size : UInt64) (h : start.toNat + size.toNat ≤ n.toNat) :
    (inputFrom t start size).bytes = (t.bytes.drop start.toNat).take size.toNat := by
  have hl := t.sized
  refine List.ext_getElem (by rw [Input.sized, List.length_take, List.length_drop]; omega) fun k h1 h2 => ?_
  simp only [Input.bytes, List.getElem_map, List.getElem_range, List.getElem_take, List.getElem_drop]
  show t.source (t.address + start + .ofNat k) = _
  rw [UInt64.ofNat_add, UInt64.ofNat_toNat, UInt64.add_assoc]

/-- The same for the output region. -/
theorem bytes_outputFrom (m : Mem n c w) (o : Output c) (start size : UInt64)
    (h : start.toNat + size.toNat ≤ c.toNat) :
    (m.outputFrom o start size).bytes = (List.range size.toNat).map fun k => m.now.output (start.toNat + k) := by
  simp only [Input.bytes, outputFrom, Input.source_of, Input.address_of]
  refine List.map_congr_left fun k hk => congrArg _ ?_
  have hk := List.mem_range.mp hk
  have hc := c.toNat_lt
  rw [← place_sub o.address (k := start.toNat + k) (by omega), UInt64.ofNat_add, UInt64.ofNat_toNat, UInt64.add_assoc]

/-- The memory once another core gave back `r`. -/
noncomputable def returned (m : Mem n c w) (source : Region) (start : Nat) (r : Mem n' c' w')
    (hs : source = .input ∧ start + n'.toNat ≤ n.toNat ∨
      source = .output ∧ start + n'.toNat ≤ c.toNat)
    (hc : c'.toNat ≤ c.toNat) (hw : w'.toNat ≤ w.toNat) : Mem n c w :=
  of m.place (m.record.returned source start r.record hs hc hw)

/-- A core that is lent memory finds what a call of its own would. -/
theorem lent_eq (m : Mem n c w) (n' c' w' : UInt64) :
    of m.place (m.record.lent n' c' w') = given n' c' w' m.now :=
  of_place ..

theorem lendInput_eq (m : Mem n c w) (t : Input n) (start size c' w' : UInt64) (hn hc hw)
    (run : Input size → Mem size c' w' → Mem size c' w') :
    m.lendInput t start size c' w' hn hc hw run =
      m.returned .input start.toNat
        (run (inputFrom t start size) (given size c' w' m.now)) (.inl ⟨rfl, hn⟩) hc hw := by
  rw [← lent_eq]; exact of_place ..

theorem askInput_eq {α : Type} (m : Mem n c w) (t : Input n) (start size : UInt64) (hn)
    (run : Input size → Mem size 0 0 → Reply size 0 0) (next : UInt64 → Mem n c w → α) :
    m.askInput t start size hn run next =
      let r := run (inputFrom t start size) (given size 0 0 m.now)
      next r.value (m.returned .input start.toNat r.mem (.inl ⟨rfl, hn⟩) (Nat.zero_le _) (by simp)) := by
  simp only [returned, Reply.mem, record_of]
  rw [← lent_eq]; rfl

theorem askOutput_eq {α : Type} (m : Mem n c w) (o : Output c) (start size : UInt64) (hn)
    (run : Input size → Mem size 0 0 → Reply size 0 0) (next : UInt64 → Mem n c w → α) :
    m.askOutput o start size hn run next =
      let r := run (m.outputFrom o start size) (given size 0 0 m.now)
      next r.value (m.returned .output start.toNat r.mem (.inr ⟨rfl, hn⟩) (Nat.zero_le _) (by simp)) := by
  simp only [returned, Reply.mem, record_of]
  rw [← lent_eq]; rfl

section

variable (m : Mem n c w) (source : Region) (start : Nat) (r : Mem n' c' w') (hs hc hw)

theorem now_returned : (m.returned source start r hs hc hw).now =
    (m.record.returned source start r.record hs hc hw).now := now_of ..

theorem rounds_returned :
    (m.returned source start r hs hc hw).rounds = m.rounds + r.rounds :=
  rounds_of ..

theorem before_returned : (m.returned source start r hs hc hw).before = m.before :=
  before_of ..

theorem log_returned : (m.returned source start r hs hc hw).log =
    r.log.map (·.placed source start) ++ m.log := log_of ..

/-- The words that were not lent. -/
theorem work_returned_other {j : Nat} (hj : w'.toNat ≤ j) :
    (m.returned source start r hs hc hw).now.work j = m.now.work j := by
  rw [now_returned]
  refine ite_eq_right ?_
  rintro ⟨⟨region, store, first, length⟩, ha, rfl, _, p, ⟨h2, h3⟩, h4⟩
  have := r.inside _ ha
  simp only [Access.Inside] at this h2 h3
  omega

/-- The words that were. -/
theorem work_returned (hb : r.before = m.now) (j : Nat) :
    (m.returned source start r hs hc hw).now.work j = r.now.work j := by
  simp only [now_returned, Record.returned]
  split
  · rfl
  · next h =>
    refine Classical.byContradiction fun hne => h (r.honest.2 j fun h => hne ?_)
    rw [h, hb]; rfl

/-- All of them, if the core changed nothing. -/
theorem work_returned_same (same : r.now = m.now) (j : Nat) :
    (m.returned source start r hs hc hw).now.work j = m.now.work j := by
  simp only [now_returned, Record.returned]
  split
  · exact congrArg (·.work j) same
  · rfl

/-- The output. -/
theorem output_returned (hb : r.before = m.now) :
    (m.returned source start r hs hc hw).now.output = r.now.output := by
  funext p
  simp only [now_returned, Record.returned]
  split
  · rfl
  · next h =>
    refine Classical.byContradiction fun hne => h (r.honest.1 p fun h => hne ?_)
    rw [h, hb]; rfl

/-- The output, if it was not lent. -/
theorem output_returned_none (h0 : c'.toNat = 0) :
    (m.returned source start r hs hc hw).now.output = m.now.output := by
  funext p
  rw [now_returned]
  refine ite_eq_right ?_
  rintro ⟨⟨region, store, first, length⟩, ha, rfl, _, h2, h3⟩
  have := r.inside _ ha
  simp only [Access.Inside] at this h2 h3
  omega

end

/-- **Another core on part of the input,** without any output. -/
theorem returned_step (m : Mem n c w) (start : Nat) (r : Mem n' 0 w') (hs hc hw) :
    Codes.Step m (m.returned .input start r hs hc hw) r.rounds
      (· < w'.toNat) where
  rounds := rounds_returned ..
  before := before_returned ..
  output := output_returned_none _ _ _ _ _ _ _ rfl
  same j hj := work_returned_other _ _ _ _ _ _ _ (by omega)
  backed _ _ h := by rw [log_returned]; exact h.read (.inl rfl) r.inside

/-- The same if it changed nothing. -/
theorem returned_asked (m : Mem n c w) (start : Nat) (r : Mem n' 0 w') (hs hc hw)
    (same : r.now = m.now) (s : Nat → Prop) :
    Codes.Step m (m.returned .input start r hs hc hw) r.rounds s :=
  { returned_step m start r hs hc hw with same := fun j _ => work_returned_same m _ _ r hs hc hw same j }

end Core.Mem

end LeanGz

/-! ## What a call began with -/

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
  have := step left x y d e m.tick h0 h (m.before_tick.trans hm)
  revert this
  generalize round left x y d e m.tick h0 h = r
  cases r <;> exact id

/-- Goes back over loads, stores and counted rounds, in a goal that some memory began as another did. It
unfolds nothing at first, since to unfold a load and a store only to see that they differ is slow. -/
macro "back" : tactic => `(tactic| (
  repeat first
    | with_reducible refine Eq.trans (Mem.before_setWork ..) ?_
    | with_reducible refine Eq.trans (Mem.before_noteWork ..) ?_
    | with_reducible refine Eq.trans (Mem.before_noteInput ..) ?_
    | with_reducible refine Eq.trans (Mem.before_noteOutput ..) ?_
    | with_reducible refine Eq.trans (Mem.before_putByte ..) ?_
    | with_reducible refine Eq.trans (Mem.before_putHalf ..) ?_
    | with_reducible refine Eq.trans (Mem.before_putWord ..) ?_
    | with_reducible refine Eq.trans (Mem.before_tick ..) ?_
    | with_reducible refine Eq.trans (Mem.before_returned ..) ?_
    | (fail_if_success with_reducible assumption); (first
        | dsimp only [Round.From, Began, Mem.withWork_eq]
        | refine Eq.trans (Mem.before_setWork ..) ?_
        | refine Eq.trans (Mem.before_noteWork ..) ?_
        | refine Eq.trans (Mem.before_noteInput ..) ?_
        | refine Eq.trans (Mem.before_noteOutput ..) ?_
        | refine Eq.trans (Mem.before_putByte ..) ?_
        | refine Eq.trans (Mem.before_putHalf ..) ?_
        | refine Eq.trans (Mem.before_putWord ..) ?_
        | refine Eq.trans (Mem.before_tick ..) ?_
        | refine Eq.trans (Mem.before_returned ..) ?_)))

/-- Ends a goal that some memory began as another did, where only loads, stores and counted rounds came
between them. -/
macro "unchanged" : tactic => `(tactic| (
  intros
  first | assumption | (back; first | assumption | exact rfl)))

/-- Follows a function to its ends. -/
macro "follow" : tactic => `(tactic| (
  try simp only [Mem.withWork_eq, Mem.withByte, Mem.withWord, Mem.withOutputByte, Mem.withOutputWord]
  repeat' first
    | split
    | (unchanged; done)))

end LeanGz.Core
