-- SPDX-License-Identifier: MIT
import LeanGz.Bits.Spec

/-!
# The memory a core works on, and the shared loops

A core reads the compressed bytes (`Input`), and changes the output region and the work area.
Lean would allocate to give back two changed memories, so one value, `Mem`, stands for both.
In the compiled code a `Mem` is the work area's address and nothing else: its record is held in a
statement and a proof, which Lean's compiler drops. The output's address
goes beside it as an `Output`, which only the loads and stores of that region use.

The `extern` definitions here are trusted: nothing proves that the C text does what the Lean
definition beside it says. These facts make them right.

* **Bounds.** Every load and store takes a proof that it is inside its region.
* **The record is honest.** `Mem` lists the loads and stores in the model. A store adds itself.
  A load gives back a word and no memory, so it takes a proof that the last thing on the list
  is that load. A `Mem` also carries the proof that everything on its list is inside, and
  that what changed was stored to. So these promises hold for any core by construction.
* **Only this file makes a memory.** A `Mem` made from the address of another, with a record of its
  own choice, would compile to nothing. The audit of the cores refuses one that uses `Mem.of`, a
  constructor, or anything else here that gives back a memory, but for those that it lists.
* **One owner.** A store in place is right only if nothing else still uses the old contents.
  Lean's compiler shares a value by changing its reference count. The audit of the compiled
  form refuses that, and a core that did it would not link.
* **One output.** A core cannot make an `Output`, only pass on the one it was given.
* **A word in place of an address.** A call whose answer is one word gives back a `Reply`: a word
  in the compiled code, and the word with the memory's record in the model. A core cannot read
  one, only return it. One that asked another core gets the word from `askInput` or `askOutput`.
* **Memory is lent and given back.** `lendInput`, `askInput` and `askOutput` let one core call another
  on part of its memory. In the compiled code that is a second address into the same memory, so
  the lender must not touch it in between. The parts of these three are private, and the audit of the
  compiled form refuses a use of memory that is lent.
* **Unaligned words.** An eight-byte load or store at any address assumes a little-endian
  machine and, on AArch64, normal memory with the MMU on.

**Work is counted by the code that runs.** `loop` raises the count of rounds in `Mem`, which
exists only in the model, and is the only recursion the audit lets a core have. So the
count covers loops inside loops. The method is lean-boot's.
-/

namespace LeanGz

namespace Core

namespace Mem

variable {n c w : UInt64}

/-- The memory at `place` with the record `r`. When it runs, it is the address. Only the definitions of
this file may use it: a core that did could say what it likes of the memory. -/
@[macro_inline] def of (place : Place) (r : Record n c w) : Mem n c w := ⟨place, (r = ·), r, rfl⟩

@[simp] theorem record_of (place : Place) (r : Record n c w) : (of place r).record = r :=
  (congrFun (Classical.choose_spec (of place r).one) r).mpr rfl

/-- Says that `length` bytes of the input from `i` are about to be loaded. Nothing happens
when it runs. -/
@[inline] def noteInput (m : Mem n c w) (i length : UInt64) (h : i.toNat + length.toNat ≤ n.toNat) :
    Mem n c w :=
  of m.place (m.record.noted ⟨.input, false, i.toNat, length.toNat⟩ h)

/-- Says that word `i` of the work area is about to be loaded. Nothing happens when it runs. -/
@[inline] def noteWork (m : Mem n c w) (i : UInt64) (h : i.toNat < w.toNat) : Mem n c w :=
  of m.place (m.record.noted ⟨.work, false, 8 * i.toNat, 8⟩ (by simp only [Access.Inside]; omega))

/-- Says that `length` bytes of the output from `i` are about to be loaded. That they are bytes
these calls wrote is for the core's proof to show. Nothing happens when it runs. -/
@[inline] def noteOutput (m : Mem n c w) (i length : UInt64) (h : i.toNat + length.toNat ≤ c.toNat) :
    Mem n c w :=
  of m.place (m.record.noted ⟨.output, false, i.toNat, length.toNat⟩ h)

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

/-- Stores the lowest byte of `v` at byte `i` of the output. -/
@[extern c inline "(((uint8_t *)#5)[#6] = (uint8_t)#7, #4)"]
def putByte (m : Mem n c w) (_o : @& Output c) (i v : UInt64) (h : i.toNat + 1 ≤ c.toNat) :
    Mem n c w :=
  of m.place (m.record.stored i 1 (fun _ => v.toUInt8) h)

/-- Stores the four lowest bytes of `v` in the output from `i`, the lowest one first. -/
@[extern c inline "({ uint32_t v = (uint32_t)#7; __builtin_memcpy((uint8_t *)#5 + #6, &v, 4); #4; })"]
def putHalf (m : Mem n c w) (_o : @& Output c) (i v : UInt64) (h : i.toNat + 4 ≤ c.toNat) :
    Mem n c w :=
  of m.place (m.record.stored i 4 (fun k => UInt8.ofNat (v.toNat / 256 ^ k)) h)

/-- Stores the eight bytes of `v` in the output from `i`, the lowest one first. -/
@[extern c inline "({ uint64_t v = #7; __builtin_memcpy((uint8_t *)#5 + #6, &v, 8); #4; })"]
def putWord (m : Mem n c w) (_o : @& Output c) (i v : UInt64) (h : i.toNat + 8 ≤ c.toNat) :
    Mem n c w :=
  of m.place (m.record.stored i 8 (fun k => UInt8.ofNat (v.toNat / 256 ^ k)) h)

/-- Stores `v` at word `i` of the work area. -/
@[extern c inline "(((uint64_t *)#4)[#5] = #6, #4)"]
def setWork (m : Mem n c w) (i v : UInt64) (h : i.toNat < w.toNat) : Mem n c w :=
  of m.place (m.record.worked i v h)

/-- Counts one round. Nothing happens when it runs. -/
@[inline] def tick (m : Mem n c w) : Mem n c w :=
  of m.place { m.record with rounds := m.record.rounds + 1 }

/-- Ends the use of the input and the output's address, for an exported call. Lean would
otherwise give back references to them, and they are bare addresses with no count of
references. Nothing happens when it runs. -/
@[extern c inline "#6"]
def after (_t : Input n) (_o : Output c) (m : Mem n c w) : Mem n c w := m

/-- Ends a call whose answer is the word `v`. -/
@[extern c inline "((lean_object *)(uintptr_t)#5)"]
def reply (m : Mem n c w) (v : UInt64) : Reply n c w := ⟨v, m⟩

theorem head_noteInput (m : Mem n c w) (i length : UInt64) (h) :
    (m.noteInput i length h).log.head? = some ⟨.input, false, i.toNat, length.toNat⟩ := by
  simp [noteInput, log, Record.noted]

theorem head_noteOutput (m : Mem n c w) (i length : UInt64) (h) :
    (m.noteOutput i length h).log.head? = some ⟨.output, false, i.toNat, length.toNat⟩ := by
  simp [noteOutput, log, Record.noted]

theorem head_noteWork (m : Mem n c w) (i : UInt64) (h) :
    (m.noteWork i h).log.head? = some ⟨.work, false, 8 * i.toNat, 8⟩ := by
  simp [noteWork, log, Record.noted]

/-- Loads byte `i` of the input and goes on with it. -/
@[inline] def withByte {α : Type} (m : Mem n c w) (t : @& Input n) (i : UInt64)
    (h : i.toNat + 1 ≤ n.toNat) (next : UInt64 → Mem n c w → α) : α :=
  let m := m.noteInput i 1 h
  next (m.inputByte t i (head_noteInput ..)) m

/-- Loads the eight bytes of the input from `i` and goes on with them. -/
@[inline] def withWord {α : Type} (m : Mem n c w) (t : @& Input n) (i : UInt64)
    (h : i.toNat + 8 ≤ n.toNat) (next : UInt64 → Mem n c w → α) : α :=
  let m := m.noteInput i 8 h
  next (m.inputWord t i (head_noteInput ..)) m

/-- Loads byte `i` of the output and goes on with it. -/
@[inline] def withOutputByte {α : Type} (m : Mem n c w) (o : @& Output c) (i : UInt64)
    (h : i.toNat + 1 ≤ c.toNat) (next : UInt64 → Mem n c w → α) : α :=
  let m := m.noteOutput i 1 h
  next (m.outputByte o i (head_noteOutput ..)) m

/-- Loads the eight bytes of the output from `i` and goes on with them. -/
@[inline] def withOutputWord {α : Type} (m : Mem n c w) (o : @& Output c) (i : UInt64)
    (h : i.toNat + 8 ≤ c.toNat) (next : UInt64 → Mem n c w → α) : α :=
  let m := m.noteOutput i 8 h
  next (m.outputWord o i (head_noteOutput ..)) m

/-- Loads word `i` of the work area and goes on with it. -/
@[inline] def withWork {α : Type} (m : Mem n c w) (i : UInt64) (h : i.toNat < w.toNat)
    (next : UInt64 → Mem n c w → α) : α :=
  let m := m.noteWork i h
  next (m.workWord i (head_noteWork ..)) m

/-! ### Lending

One core calls another on part of its memory. The other one sees an input, an output region and a work
area of its own, and its record starts empty. When it is done, what it stored and its record
become the lender's, with each access where it falls in the lender's memory. -/

/-- The memory that another core gets: the output region up to some byte, and the work area from word
`base`. -/
@[extern c inline "((lean_object *)((uint64_t *)#4 + #5))"]
private def lend (m : @& Mem n c w) (base : UInt64) (n' c' w' : UInt64) : Mem n' c' w' :=
  of m.place (m.record.lent base.toNat n' c' w')

/-- The input of another core: `size` bytes of this one from `start`. -/
@[extern c inline "((lean_object *)((uint8_t const *)#2 + #3))"]
private def inputPart (t : @& Input n) (start size : UInt64)
    (h : start.toNat + size.toNat ≤ n.toNat) : Input size where
  bytes := (t.bytes.drop start.toNat).take size.toNat
  sized := by rw [List.length_take, List.length_drop, t.sized]; omega

/-- The same from the output region. It is made from memory that was lent without any output, so
no store changes these bytes while they are in use. -/
@[extern c inline "((lean_object *)((uint8_t const *)#5 + #6))"]
private def outputPart (m : @& Mem n 0 w) (_o : @& Output c) (start size : UInt64)
    (_h : start.toNat + size.toNat ≤ c.toNat) : Input size where
  bytes := (List.range size.toNat).map fun k => m.now.output (start.toNat + k)
  sized := by simp

/-- The word of a reply. -/
@[extern c inline "((uint64_t)(uintptr_t)#4)"]
private def word (r : @& Reply n c w) : UInt64 := r.value

/-- Ends the lending to a core whose input was part of this one's. -/
@[extern c inline "#7"]
private def backInput {n' c' w' : UInt64} (m : Mem n c w) (start base : UInt64) (_t : Input n')
    (r : Reply n' c' w') (hn : start.toNat + n'.toNat ≤ n.toNat) (hc : c'.toNat ≤ c.toNat)
    (hw : base.toNat + w'.toNat ≤ w.toNat) : Mem n c w :=
  of m.place (m.record.returned .input start.toNat base.toNat r.mem.record (.inl ⟨rfl, hn⟩) hc hw)

/-- Ends the lending to a core whose input was part of the output. -/
@[extern c inline "#6"]
private def backOutput {n' w' : UInt64} (m : Mem n c w) (start base : UInt64) (_t : Input n')
    (r : Reply n' 0 w') (hn : start.toNat + n'.toNat ≤ c.toNat)
    (hw : base.toNat + w'.toNat ≤ w.toNat) : Mem n c w :=
  of m.place (m.record.returned .output start.toNat base.toNat r.mem.record (.inr ⟨rfl, hn⟩) (Nat.zero_le _) hw)

/-- Calls another core. It gets `size` bytes of the input from `start`, the first `c'` bytes of the output
region, and `w'` words of the work area from `base`. -/
@[inline] def lendInput (m : Mem n c w) (t : @& Input n) (start size c' base w' : UInt64)
    (hn : start.toNat + size.toNat ≤ n.toNat) (hc : c'.toNat ≤ c.toNat)
    (hw : base.toNat + w'.toNat ≤ w.toNat)
    (run : Input size → Mem size c' w' → Mem size c' w') : Mem n c w :=
  let part := inputPart t start size hn
  let r := (run part (m.lend base size c' w')).reply 0
  m.backInput start base part r hn hc hw

/-- The same for a core that answers with a word, and gets no output. Goes on with the word. -/
@[inline] def askInput {α : Type} (m : Mem n c w) (t : @& Input n) (start size base w' : UInt64)
    (hn : start.toNat + size.toNat ≤ n.toNat) (hw : base.toNat + w'.toNat ≤ w.toNat)
    (run : Input size → Mem size 0 w' → Reply size 0 w') (next : UInt64 → Mem n c w → α) : α :=
  let part := inputPart t start size hn
  let r := run part (m.lend base size 0 w')
  let v := word r
  next v (m.backInput start base part r hn (Nat.zero_le _) hw)

/-- The same for a core whose input is `size` bytes of the output region from `start`. -/
@[inline] def askOutput {α : Type} (m : Mem n c w) (o : @& Output c) (start size base w' : UInt64)
    (hn : start.toNat + size.toNat ≤ c.toNat) (hw : base.toNat + w'.toNat ≤ w.toNat)
    (run : Input size → Mem size 0 w' → Reply size 0 w') (next : UInt64 → Mem n c w → α) : α :=
  let lent := m.lend base size 0 w'
  let part := lent.outputPart o start size hn
  let r := run part lent
  let v := word r
  next v (m.backOutput start base part r hn hw)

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

/-- The shared loop. It goes round until `round` stops it, and at most `left` times. A round is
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

/-! ## The same loop with six words

The checksum needs one word for its place in the input and five for its state. This is `loop` with room
for them. Making `loop` out of it would be shorter, but then Lean allocates. -/

/-- What a loop knows before a round that leaves `left` others, of its six words. -/
abbrev WideKnown := (left a b d e f g : UInt64) → Prop

/-- What a round of a loop with six words decides. The compiled code never builds one. -/
inductive WideRound (n c w : UInt64) (known : WideKnown) (α : Type) (left : UInt64) where
  /-- Go round again, with these words. -/
  | again (a b d e f g : UInt64) (m : Mem n c w) (h : known left a b d e f g)
  /-- Stop with this result. -/
  | stop (result : α)

/-- The loop with six words. It counts its rounds as `loop` does. -/
@[specialize] def wideLoop {n c w : UInt64} {α : Type} (known : WideKnown)
    (left a b d e f g : UInt64) (m : Mem n c w) (h : known left a b d e f g)
    (round : (left a b d e f g : UInt64) → Mem n c w → left ≠ 0 → known left a b d e f g →
      WideRound n c w known α (left - 1))
    (done : (a b d e f g : UInt64) → Mem n c w → known 0 a b d e f g → α) : α :=
  if h0 : left = 0 then done a b d e f g m (h0 ▸ h)
  else match round left a b d e f g m.tick h0 h with
    | .again a b d e f g m h => wideLoop known (left - 1) a b d e f g m h round done
    | .stop result => result
termination_by left.toNat
decreasing_by
  have : left.toNat ≠ 0 := fun e => h0 (UInt64.toNat_inj.mp e)
  have := left.toNat_lt
  simp only [UInt64.toNat_sub, UInt64.toNat_one]
  omega

end Core

end LeanGz
