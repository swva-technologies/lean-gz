-- SPDX-License-Identifier: MIT
import LeanGz.Promises

/-!
# The memory a core works on, and the one loop

A core reads the compressed bytes (`Input`), and changes the output region and the work area.
Lean would allocate to give back two changed memories, so one value, `Mem`, stands for both.
In the compiled code a `Mem` is the work area's address and nothing else. The output's address
goes beside it as an `Output`, which only the loads and stores of that region use.

The `extern` definitions here are trusted: nothing proves that the C text does what the Lean
definition beside it says. These facts make them right.

* **Bounds.** Every load and store takes a proof that it is inside its region.
* **The record is honest.** `Mem` lists the loads and stores in the model. A store adds itself.
  A load gives back a word and no memory, so it takes a proof that the last thing on the list
  is that load. A `Mem` also carries the proof that everything on its list is inside, and
  that what changed was stored to. So these promises hold for any core by construction.
* **One owner.** A store in place is right only if nothing else still uses the old contents.
  Lean's compiler shares a value by changing its reference count. The audit of the compiled
  form refuses that, and a core that did it would not link.
* **One output.** A core cannot make an `Output`, only pass on the one it was given.
* **A word in place of an address.** A call whose answer is one word gives back a `Reply`: a word
  in the compiled code, and the word with the memory's record in the model. A core cannot read
  one, only return it.
* **Unaligned words.** An eight-byte load or store at any address assumes a little-endian
  machine and, on AArch64, normal memory with the MMU on.

**Work is counted by the code that runs.** `loop` raises the count of rounds in `Mem`, which
exists only in the model, and is the only recursion the audit lets a core have. So the
count covers loops inside loops. The method is lean-boot's.
-/

namespace LeanGz

/-- A load of the input, or an access of the output or the work area, that keeps to its size, with
`n` bytes of input, `c` of output and `w` words of work area. -/
def Access.Inside (a : Access) (n c w : Nat) : Prop :=
  match a.region, a.store with
  | .input, false => a.start + a.length ≤ n
  | .output, _ => a.start + a.length ≤ c
  | .work, _ => a.start + a.length ≤ 8 * w
  | .input, true => False

/-- What changed between two memories was stored to. -/
def Honest (before after : Memory) (accesses : List Access) : Prop :=
  (∀ p, after.output p ≠ before.output p →
    ∃ a ∈ accesses, a.region = .output ∧ a.store ∧ a.Covers p) ∧
  ∀ i, after.work i ≠ before.work i →
    ∃ a ∈ accesses, a.region = .work ∧ a.store ∧ ∃ p, a.Covers p ∧ p / 8 = i

namespace Core

/-- The compressed bytes, `n` of them. In the compiled code, their address. -/
structure Input (n : UInt64) where
  /-- Their contents, in the model only. -/
  bytes : List UInt8
  /-- There are `n`. -/
  sized : bytes.length = n.toNat

/-- Where the output region is. In the compiled code, its address. The model has nothing to
say about it. -/
structure Output (c : UInt64) where
  /-- Something that a core cannot make without allocating, so that it cannot make one. -/
  token : Array Unit

/-- The output region of `c` bytes and the work area of `w` words. In the compiled code, the
address of the work area. -/
structure Mem (n c w : UInt64) where
  /-- What they held when the call began. -/
  before : Memory
  /-- What they hold. -/
  now : Memory
  /-- The loads and stores so far, the last one first. -/
  log : List Access
  /-- How many rounds loops have made. -/
  rounds : Nat
  /-- Everything on the list keeps to its region. -/
  inside : ∀ a ∈ log, a.Inside n.toNat c.toNat w.toNat
  /-- What changed is on the list. -/
  honest : Honest before now log

/-- What a call gives back whose answer is one word. In the compiled code, that word, in place of an
address. The memory is there in the model only, for its record and for what the call changed in
place. -/
structure Reply (n c w : UInt64) where
  /-- The word. -/
  value : UInt64
  /-- The memory when the call ended. -/
  mem : Mem n c w

namespace Mem

variable {n c w : UInt64}

/-- Puts a load on the list. -/
def noted (m : Mem n c w) (a : Access) (h : a.Inside n.toNat c.toNat w.toNat) : Mem n c w where
  before := m.before
  now := m.now
  log := a :: m.log
  rounds := m.rounds
  inside := by
    intro b hb
    cases hb with
    | head => exact h
    | tail _ hb => exact m.inside b hb
  honest :=
    ⟨fun p hp => (m.honest.1 p hp).imp fun _ ⟨ha, hb⟩ => ⟨.tail _ ha, hb⟩,
      fun i hi => (m.honest.2 i hi).imp fun _ ⟨ha, hb⟩ => ⟨.tail _ ha, hb⟩⟩

/-- Says that `length` bytes of the input from `i` are about to be loaded. Nothing happens
when it runs. -/
@[extern c inline "#4"]
def noteInput (m : Mem n c w) (i length : UInt64) (h : i.toNat + length.toNat ≤ n.toNat) :
    Mem n c w :=
  m.noted ⟨.input, false, i.toNat, length.toNat⟩ h

/-- Says that word `i` of the work area is about to be loaded. Nothing happens when it runs. -/
@[extern c inline "#4"]
def noteWork (m : Mem n c w) (i : UInt64) (h : i.toNat < w.toNat) : Mem n c w :=
  m.noted ⟨.work, false, 8 * i.toNat, 8⟩ (by simp only [Access.Inside]; omega)

/-- Says that `length` bytes of the output from `i` are about to be loaded. That they are bytes
these calls wrote is for the core's proof to show. Nothing happens when it runs. -/
@[extern c inline "#4"]
def noteOutput (m : Mem n c w) (i length : UInt64) (h : i.toNat + length.toNat ≤ c.toNat) :
    Mem n c w :=
  m.noted ⟨.output, false, i.toNat, length.toNat⟩ h

/-- Loads byte `i` of the input. -/
@[extern c inline "((uint64_t)((uint8_t const *)#5)[#6])"]
def inputByte (m : @& Mem n c w) (t : @& Input n) (i : UInt64)
    (_h : m.log.head? = some ⟨.input, false, i.toNat, 1⟩) : UInt64 :=
  (t.bytes.getD i.toNat 0).toUInt64

/-- Loads the eight bytes of the input from `i`, the first one lowest. -/
@[extern c inline "({ uint64_t v; __builtin_memcpy(&v, (uint8_t const *)#5 + #6, 8); v; })"]
def inputWord (m : @& Mem n c w) (t : @& Input n) (i : UInt64)
    (_h : m.log.head? = some ⟨.input, false, i.toNat, 8⟩) : UInt64 :=
  UInt64.ofNat (littleEndian ((t.bytes.drop i.toNat).take 8))

/-- Loads byte `i` of the output. -/
@[extern c inline "((uint64_t)((uint8_t const *)#5)[#6])"]
def outputByte (m : @& Mem n c w) (_o : @& Output c) (i : UInt64)
    (_h : m.log.head? = some ⟨.output, false, i.toNat, 1⟩) : UInt64 :=
  (m.now.output i.toNat).toUInt64

/-- Loads the eight bytes of the output from `i`, the first one lowest. -/
@[extern c inline "({ uint64_t v; __builtin_memcpy(&v, (uint8_t const *)#5 + #6, 8); v; })"]
def outputWord (m : @& Mem n c w) (_o : @& Output c) (i : UInt64)
    (_h : m.log.head? = some ⟨.output, false, i.toNat, 8⟩) : UInt64 :=
  UInt64.ofNat (littleEndian ((List.range 8).map fun k => m.now.output (i.toNat + k)))

/-- Loads word `i` of the work area. -/
@[extern c inline "((uint64_t const *)#4)[#5]"]
def workWord (m : @& Mem n c w) (i : UInt64)
    (_h : m.log.head? = some ⟨.work, false, 8 * i.toNat, 8⟩) : UInt64 :=
  m.now.work i.toNat

/-- What a store of some bytes of the output leaves. -/
def stored (m : Mem n c w) (i : UInt64) (length : Nat) (byte : Nat → UInt8)
    (h : i.toNat + length ≤ c.toNat) : Mem n c w where
  before := m.before
  now := { m.now with output := fun p =>
    if i.toNat ≤ p ∧ p < i.toNat + length then byte (p - i.toNat) else m.now.output p }
  log := ⟨.output, true, i.toNat, length⟩ :: m.log
  rounds := m.rounds
  inside := by
    intro b hb
    cases hb with
    | head => exact h
    | tail _ hb => exact m.inside b hb
  honest := by
    refine ⟨fun p hp => ?_, fun j hj =>
      (m.honest.2 j hj).imp fun _ ⟨ha, hb⟩ => ⟨.tail _ ha, hb⟩⟩
    by_cases e : i.toNat ≤ p ∧ p < i.toNat + length
    · exact ⟨_, .head _, rfl, rfl, e⟩
    · simp only [if_neg e] at hp
      exact (m.honest.1 p hp).imp fun _ ⟨ha, hb⟩ => ⟨.tail _ ha, hb⟩

/-- Stores the lowest byte of `v` at byte `i` of the output. -/
@[extern c inline "(((uint8_t *)#5)[#6] = (uint8_t)#7, #4)"]
def putByte (m : Mem n c w) (_o : @& Output c) (i v : UInt64) (h : i.toNat + 1 ≤ c.toNat) :
    Mem n c w :=
  m.stored i 1 (fun _ => v.toUInt8) h

/-- Stores the four lowest bytes of `v` in the output from `i`, the lowest one first. -/
@[extern c inline "({ uint32_t v = (uint32_t)#7; __builtin_memcpy((uint8_t *)#5 + #6, &v, 4); #4; })"]
def putHalf (m : Mem n c w) (_o : @& Output c) (i v : UInt64) (h : i.toNat + 4 ≤ c.toNat) :
    Mem n c w :=
  m.stored i 4 (fun k => UInt8.ofNat (v.toNat / 256 ^ k)) h

/-- Stores the eight bytes of `v` in the output from `i`, the lowest one first. -/
@[extern c inline "({ uint64_t v = #7; __builtin_memcpy((uint8_t *)#5 + #6, &v, 8); #4; })"]
def putWord (m : Mem n c w) (_o : @& Output c) (i v : UInt64) (h : i.toNat + 8 ≤ c.toNat) :
    Mem n c w :=
  m.stored i 8 (fun k => UInt8.ofNat (v.toNat / 256 ^ k)) h

/-- Stores `v` at word `i` of the work area. -/
@[extern c inline "(((uint64_t *)#4)[#5] = #6, #4)"]
def setWork (m : Mem n c w) (i v : UInt64) (h : i.toNat < w.toNat) : Mem n c w where
  before := m.before
  now := { m.now with work := fun j => if j = i.toNat then v else m.now.work j }
  log := ⟨.work, true, 8 * i.toNat, 8⟩ :: m.log
  rounds := m.rounds
  inside := by
    intro b hb
    cases hb with
    | head => simp only [Access.Inside]; omega
    | tail _ hb => exact m.inside b hb
  honest := by
    refine ⟨fun p hp => (m.honest.1 p hp).imp fun _ ⟨ha, hb⟩ => ⟨.tail _ ha, hb⟩,
      fun j hj => ?_⟩
    by_cases e : j = i.toNat
    · exact ⟨_, .head _, rfl, rfl, 8 * i.toNat, ⟨Nat.le_refl _, by simp only; omega⟩, by omega⟩
    · simp only [if_neg e] at hj
      exact (m.honest.2 j hj).imp fun _ ⟨ha, hb⟩ => ⟨.tail _ ha, hb⟩

/-- Counts one round. Nothing happens when it runs. -/
@[extern c inline "#4"]
def tick (m : Mem n c w) : Mem n c w := { m with rounds := m.rounds + 1 }

/-- Ends the use of the input and the output's address, for an exported call. Lean would
otherwise give back references to them, and they are bare addresses with no count of
references. Nothing happens when it runs. -/
@[extern c inline "#6"]
def after (_t : Input n) (_o : Output c) (m : Mem n c w) : Mem n c w := m

/-- Ends a call whose answer is the word `v`. -/
@[extern c inline "((lean_object *)(uintptr_t)#5)"]
def reply (m : Mem n c w) (v : UInt64) : Reply n c w := ⟨v, m⟩

/-- Loads byte `i` of the input and goes on with it. -/
@[inline] def withByte {α : Type} (m : Mem n c w) (t : @& Input n) (i : UInt64)
    (h : i.toNat + 1 ≤ n.toNat) (next : UInt64 → Mem n c w → α) : α :=
  let m := m.noteInput i 1 h
  next (m.inputByte t i rfl) m

/-- Loads the eight bytes of the input from `i` and goes on with them. -/
@[inline] def withWord {α : Type} (m : Mem n c w) (t : @& Input n) (i : UInt64)
    (h : i.toNat + 8 ≤ n.toNat) (next : UInt64 → Mem n c w → α) : α :=
  let m := m.noteInput i 8 h
  next (m.inputWord t i rfl) m

/-- Loads byte `i` of the output and goes on with it. -/
@[inline] def withOutputByte {α : Type} (m : Mem n c w) (o : @& Output c) (i : UInt64)
    (h : i.toNat + 1 ≤ c.toNat) (next : UInt64 → Mem n c w → α) : α :=
  let m := m.noteOutput i 1 h
  next (m.outputByte o i rfl) m

/-- Loads the eight bytes of the output from `i` and goes on with them. -/
@[inline] def withOutputWord {α : Type} (m : Mem n c w) (o : @& Output c) (i : UInt64)
    (h : i.toNat + 8 ≤ c.toNat) (next : UInt64 → Mem n c w → α) : α :=
  let m := m.noteOutput i 8 h
  next (m.outputWord o i rfl) m

/-- Loads word `i` of the work area and goes on with it. -/
@[inline] def withWork {α : Type} (m : Mem n c w) (i : UInt64) (h : i.toNat < w.toNat)
    (next : UInt64 → Mem n c w → α) : α :=
  let m := m.noteWork i h
  next (m.workWord i rfl) m

end Mem

/-- Ends the use of the input, for an exported call that gives back a word, as `Mem.after` does
for one that gives back memory. -/
@[extern c inline "#5"]
def Reply.after {n c w : UInt64} (_t : Input n) (r : Reply n c w) : Reply n c w := r

/-! ## The loop -/

/-- What a loop knows before a round that leaves `left` others, of its four words. -/
abbrev Known := (left a b d e : UInt64) → Prop

/-- What a round of a loop decides. The compiled code never builds one. -/
inductive Round (n c w : UInt64) (known : Known) (α : Type) (left : UInt64) where
  /-- Go round again, with these words. -/
  | again (a b d e : UInt64) (m : Mem n c w) (h : known left a b d e)
  /-- Stop with this result. -/
  | stop (result : α)

/-- The one loop. It goes round until `round` stops it, and at most `left` times. A round is
given what the loop knows of its words, so that it can access memory without a check. After
the last one, `done` goes on from the loop's words. -/
@[specialize] def loop {n c w : UInt64} {α : Type} (known : Known) (left a b d e : UInt64)
    (m : Mem n c w) (h : known left a b d e)
    (round : (left a b d e : UInt64) → Mem n c w → left ≠ 0 → known left a b d e →
      Round n c w known α (left - 1))
    (done : (a b d e : UInt64) → Mem n c w → known 0 a b d e → α) : α :=
  if h0 : left = 0 then done a b d e m (h0 ▸ h)
  else match round left a b d e m.tick h0 h with
    | .again a b d e m h => loop known (left - 1) a b d e m h round done
    | .stop result => result
termination_by left.toNat
decreasing_by
  have : left.toNat ≠ 0 := fun e => h0 (UInt64.toNat_inj.mp e)
  have := left.toNat_lt
  simp only [UInt64.toNat_sub, UInt64.toNat_one]
  omega

end Core

end LeanGz
