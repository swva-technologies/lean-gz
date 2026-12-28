-- SPDX-License-Identifier: MIT

/-!
# Memory, and what a call does to it

The vocabulary of every promise about a core: the regions a caller hands over, and the loads and
stores that a call may make. Then the model of the memory that a core works on, whose record of
loads and stores is honest by construction. `Impl` has the code of each load and store.
-/

namespace LeanGz

/-- The three pieces of memory a caller hands over. -/
inductive Region where
  /-- The compressed bytes. -/
  | input
  /-- Where the decoded bytes go. It is also the history that matches copy from. -/
  | output
  /-- Where a decoder keeps its state and its tables. -/
  | work
  deriving DecidableEq, Repr

/-- One load or store of a core. A core has no other way to touch memory. -/
structure Access where
  /-- Which piece of memory. -/
  region : Region
  /-- Whether it is a store. -/
  store : Bool
  /-- The first byte, as an offset from the start of the region. -/
  start : Nat
  /-- How many bytes. -/
  length : Nat

/-- The access touches this byte of its region. -/
def Access.Covers (a : Access) (p : Nat) : Prop := a.start ≤ p ∧ p < a.start + a.length

/-- What a call may touch, given the sizes in bytes and the accesses `earlier` than this
one. The input is only read. A byte of the output is read only after it was written. -/
def Access.Allowed (a : Access) (input capacity work : Nat) (earlier : List Access) : Prop :=
  match a.region, a.store with
  | .input, false => a.start + a.length ≤ input
  | .input, true => False
  | .output, false =>
    ∀ p, a.Covers p → ∃ w ∈ earlier, w.region = .output ∧ w.store ∧ w.Covers p
  | .output, true => a.start + a.length ≤ capacity
  | .work, _ => a.start + a.length ≤ work

/-- Every access of a list, first to last, is allowed. -/
def AllAllowed (accesses : List Access) (input capacity work : Nat) : Prop :=
  ∀ earlier a later, accesses = earlier ++ a :: later → a.Allowed input capacity work earlier

/-- What the memory that a core may change holds. It covers more than the caller handed
over, so that a statement can say that the rest stays as it was. -/
structure Memory where
  /-- The byte at each offset from the start of the output region. -/
  output : Nat → UInt8
  /-- The 64-bit word at each index of the work area. Word `i` is bytes `8 * i` to
  `8 * i + 7`. -/
  work : Nat → UInt64

/-! ## The model that a core works on -/

/-- A load of the input, or an access of the output or the work area, that keeps to its size, with
`n` bytes of input, `c` of output and `w` words of work area. -/
def Access.Inside (a : Access) (n c w : Nat) : Prop :=
  match a.region, a.store with
  | .input, false => a.start + a.length ≤ n
  | .output, _ => a.start + a.length ≤ c
  | .work, _ => a.start + a.length ≤ 8 * w
  | .input, true => False

/-- Where an access of a core falls in the memory of the one that called it. The input began at byte
`start` of `source`, and the other two where the caller's do. -/
noncomputable def Access.placed (a : Access) (source : Region) (start : Nat) : Access :=
  match a.region with
  | .input => ⟨source, a.store, start + a.start, a.length⟩
  | .output => a
  | .work => a

/-- What changed between two memories was stored to. -/
def Honest (before after : Memory) (accesses : List Access) : Prop :=
  (∀ p, after.output p ≠ before.output p →
    ∃ a ∈ accesses, a.region = .output ∧ a.store ∧ a.Covers p) ∧
  ∀ i, after.work i ≠ before.work i →
    ∃ a ∈ accesses, a.region = .work ∧ a.store ∧ ∃ p, a.Covers p ∧ p / 8 = i

namespace Core

/-- The compressed bytes, `n` of them. In the compiled code, the address of the first.

What is at each address is held as the property of being that. Lean's compiler drops properties and proofs
from every type, so it keeps the address alone, as one word. -/
structure Input (n : UInt64) where
  /-- The address of the first byte. -/
  address : UInt64
  /-- Being what is at each address. -/
  isSource : (UInt64 → UInt8) → Prop
  /-- There is something. -/
  one : ∃ source, (source = ·) = isSource

/-- What is at each address, as far as an input knows. -/
noncomputable def Input.source {n : UInt64} (t : Input n) : UInt64 → UInt8 := Classical.choose t.one

/-- The bytes of an input: those from its address on. -/
noncomputable def Input.bytes {n : UInt64} (t : Input n) : List UInt8 :=
  (List.range n.toNat).map fun k => t.source (t.address + .ofNat k)

/-- Where the output region is. In the compiled code, its address, as one word. -/
structure Output (c : UInt64) where
  /-- The address of the first byte. -/
  address : UInt64

/-- What the output region of `c` bytes and the work area of `w` words hold during a call, and what the
call did to them. It exists in the model only. -/
structure Record (n c w : UInt64) where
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

/-- Where the work area is. In the compiled code, its address. The model has nothing to say about it:
all of them are equal. -/
structure Place where
  /-- Something that a core cannot make without allocating, so that it cannot make one. -/
  token : Array Unit
  /-- It says nothing. -/
  empty : token = #[]

/-- The output region and the work area. In the compiled code, the address of the work area.

The record is held as the property of being that record, as the bytes of an `Input` are. So code that only
changes the record compiles to nothing. -/
structure Mem (n c w : UInt64) where
  /-- The address. -/
  place : Place
  /-- Being the record. -/
  isRecord : Record n c w → Prop
  /-- There is one. -/
  one : ∃ r, (r = ·) = isRecord

/-- What a call gives back whose answer is one word. In the compiled code, that word. The record of the
memory is there in the model only. -/
structure Reply (n c w : UInt64) where
  /-- The word. -/
  value : UInt64
  /-- Being the record when the call ended. -/
  isRecord : Record n c w → Prop
  /-- There is one. -/
  one : ∃ r, (r = ·) = isRecord

/-- The record of a memory when the call ended that gave this reply. -/
noncomputable def Reply.record {n c w : UInt64} (r : Reply n c w) : Record n c w := Classical.choose r.one

namespace Mem

variable {n c w : UInt64}

/-- The record of a memory. -/
noncomputable def record (m : Mem n c w) : Record n c w := Classical.choose m.one

/-- What it held when the call began. -/
noncomputable def before (m : Mem n c w) : Memory := m.record.before

/-- What it holds. -/
noncomputable def now (m : Mem n c w) : Memory := m.record.now

/-- The loads and stores so far, the last one first. -/
noncomputable def log (m : Mem n c w) : List Access := m.record.log

/-- How many rounds loops have made. -/
noncomputable def rounds (m : Mem n c w) : Nat := m.record.rounds

end Mem

namespace Record

variable {n c w : UInt64}

/-- Puts a load on the list. -/
noncomputable def noted (m : Record n c w) (a : Access) (h : a.Inside n.toNat c.toNat w.toNat) : Record n c w where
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

/-- What a store of some bytes of the output leaves. -/
noncomputable def stored (m : Record n c w) (i : UInt64) (length : Nat) (byte : Nat → UInt8)
    (h : i.toNat + length ≤ c.toNat) : Record n c w where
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
    · simp only [ite_eq_right e] at hp
      exact (m.honest.1 p hp).imp fun _ ⟨ha, hb⟩ => ⟨.tail _ ha, hb⟩

/-- What a store of a word of the work area leaves. -/
noncomputable def worked (m : Record n c w) (i v : UInt64) (h : i.toNat < w.toNat) : Record n c w where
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
    · simp only [ite_eq_right e] at hj
      exact (m.honest.2 j hj).imp fun _ ⟨ha, hb⟩ => ⟨.tail _ ha, hb⟩

/-! ### Lending

One core calls another on part of its memory. The other one sees an input, an output region and a work
area of its own, and its record starts empty. When it is done, what it stored and its record
become the lender's, with each access where it falls in the lender's memory. -/

/-- What a core begins with that is lent the first bytes of the output region and the first words of the
work area. -/
noncomputable def lent (m : Record n c w) (n' c' w' : UInt64) : Record n' c' w' where
  before := m.now
  now := m.now
  log := []
  rounds := 0
  inside := fun _ h => by cases h
  honest := ⟨fun _ h => absurd rfl h, fun _ h => absurd rfl h⟩

/-- What `m` is once a core gave back `r`, which ran on part of it. Bytes and words that it stored to are
as it left them, and the others as they were. Its input began at byte `start` of `source`. -/
noncomputable def returned {n' c' w' : UInt64} (m : Record n c w) (source : Region) (start : Nat)
    (r : Record n' c' w')
    (hs : source = .input ∧ start + n'.toNat ≤ n.toNat ∨
      source = .output ∧ start + n'.toNat ≤ c.toNat)
    (hc : c'.toNat ≤ c.toNat) (hw : w'.toNat ≤ w.toNat) : Record n c w where
  before := m.before
  now := open Classical in {
    output := fun p =>
      if ∃ a ∈ r.log, a.region = .output ∧ a.store ∧ a.Covers p then r.now.output p
      else m.now.output p
    work := fun j =>
      if ∃ a ∈ r.log, a.region = .work ∧ a.store ∧ ∃ p, a.Covers p ∧ p / 8 = j then r.now.work j
      else m.now.work j }
  log := r.log.map (·.placed source start) ++ m.log
  rounds := m.rounds + r.rounds
  inside := by
    intro b hb
    rcases List.mem_append.mp hb with hb | hb
    · obtain ⟨⟨region, store, first, length⟩, ha, rfl⟩ := List.mem_map.mp hb
      have h := r.inside _ ha
      cases region <;> cases store <;> rcases hs with ⟨rfl, hs⟩ | ⟨rfl, hs⟩ <;>
        simp only [Access.placed, Access.Inside] at h ⊢ <;> omega
    · exact m.inside b hb
  honest := by
    refine ⟨fun p hp => ?_, fun j hj => ?_⟩
    · dsimp only at hp
      split at hp
      · next h =>
        obtain ⟨⟨region, store, first, length⟩, ha, rfl, h1, h2⟩ := h
        exact ⟨_, List.mem_append_left _ (List.mem_map_of_mem ha), rfl, h1, h2⟩
      · exact (m.honest.1 p hp).imp fun _ ⟨ha, h⟩ => ⟨List.mem_append_right _ ha, h⟩
    · dsimp only at hj
      split at hj
      · next h =>
        obtain ⟨⟨region, store, first, length⟩, ha, rfl, h1, h2⟩ := h
        exact ⟨_, List.mem_append_left _ (List.mem_map_of_mem ha), rfl, h1, h2⟩
      · exact (m.honest.2 j hj).imp fun _ ⟨ha, h⟩ => ⟨List.mem_append_right _ ha, h⟩

end Record

end Core

end LeanGz
