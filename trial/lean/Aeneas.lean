-- SPDX-License-Identifier: MIT
module

public import Init
public meta import Aeneas.Header

/-!
# What the Rust operations in the translation mean

Aeneas translates Rust into Lean that calls a library: machine integers, slices, and a
result that is a value, a panic or running for ever. The library that comes with it needs
Mathlib and a later Lean. This file gives the same names for the few operations that the
trial uses, on Lean core alone. It is written from Rust's documentation, and copies nothing.

**It is trusted.** If a definition here differs from what Rust does, the theorems are about
another program. A `usize` has 64 bits here, so they are about 64-bit targets.
-/

@[expose] public section

/-- Marks the body of a loop in a translation. Has no effect. -/
macro "rust_loop_body" : attr => `(attr| noinline)
/-- Marks a loop in a translation. Has no effect. -/
macro "rust_loop" : attr => `(attr| noinline)

namespace Aeneas.Std

/-! ## Results -/

/-- Why a program panics. -/
inductive Error where
  /-- A number does not fit in its type. -/
  | integerOverflow
  /-- An index or a range is not inside its slice. -/
  | arrayOutOfBounds
  /-- Any other reason. -/
  | panic

/-- What running Rust code gives: `none` if it runs for ever, or else a value or a panic. -/
abbrev Result (α : Type) : Type := ExceptT Error Option α

namespace Result

/-- It ends with a value. -/
@[match_pattern] def ok {α : Type} (a : α) : Result α := some (.ok a)

/-- It panics. -/
@[match_pattern] def fail {α : Type} (e : Error) : Result α := some (.error e)

end Result

open Result

/-- Whether a loop goes round again, and with what. -/
inductive ControlFlow (α β : Type) where
  /-- Go round again. -/
  | cont (a : α)
  /-- Stop. -/
  | done (b : β)

/-- Runs `body` until it stops. -/
def loop {α β : Type} (body : α → Result (ControlFlow α β)) (a : α) : Result β := do
  match ← body a with
  | .cont a => loop body a
  | .done b => ok b
partial_fixpoint

/-! ## Numbers -/

/-- A `u8`. -/
abbrev U8 := UInt8

/-- A `usize` of a 64-bit machine. -/
structure Usize where
  /-- The number. -/
  val : Nat
  /-- It fits. -/
  small : val < 2 ^ 64

/-- A number as a `usize`, which panics if it does not fit. -/
def Usize.check (n : Nat) : Result Usize :=
  if h : n < 2 ^ 64 then ok ⟨n, h⟩ else fail .integerOverflow

/-- `a + b`, with the check for overflow on. -/
instance : HAdd Usize Usize (Result Usize) := ⟨fun a b => Usize.check (a.val + b.val)⟩

/-- `a - b`, with the check for overflow on. -/
instance : HSub Usize Usize (Result Usize) :=
  ⟨fun a b => if b.val ≤ a.val then Usize.check (a.val - b.val) else fail .integerOverflow⟩

instance : LT Usize := ⟨fun a b => a.val < b.val⟩
instance : LE Usize := ⟨fun a b => a.val ≤ b.val⟩
instance (a b : Usize) : Decidable (a < b) := inferInstanceAs (Decidable (a.val < b.val))
instance (a b : Usize) : Decidable (a ≤ b) := inferInstanceAs (Decidable (a.val ≤ b.val))

/-- A `usize` written as a number, as in `8#usize`. -/
macro:max n:num noWs "#usize" : term => `((⟨$n, by decide⟩ : Usize))

/-! ## Slices -/

/-- A slice, as the values in it. A change gives a new one. -/
structure Slice (α : Type) where
  /-- The values. -/
  val : List α
  /-- A length is a `usize`. -/
  small : val.length < 2 ^ 64

namespace Slice

variable {α : Type}

/-- `s.len()`. -/
def len (s : Slice α) : Usize := ⟨s.val.length, s.small⟩

/-- `s[i]`, which panics outside the slice. -/
def index_usize (s : Slice α) (i : Usize) : Result α :=
  match s.val[i.val]? with
  | some a => ok a
  | none => fail .arrayOutOfBounds

/-- `s[i] = a`, which panics outside the slice. -/
def update (s : Slice α) (i : Usize) (a : α) : Result (Slice α) :=
  if i.val < s.val.length then ok ⟨s.val.set i.val a, by simpa using s.small⟩
  else fail .arrayOutOfBounds

end Slice

/-- `start..end`. -/
structure core.ops.range.Range (α : Type) where
  /-- The first. -/
  start : α
  /-- The one after the last. -/
  «end» : α

/-- `start..`. -/
structure core.ops.range.RangeFrom (α : Type) where
  /-- The first. -/
  start : α

/-- `..end`. -/
structure core.ops.range.RangeTo (α : Type) where
  /-- The one after the last. -/
  «end» : α

/-- How a type indexes a slice: the trait `SliceIndex`, as far as the trial needs it. -/
structure core.slice.index.SliceIndex (ι α β : Type) where
  /-- Borrows the part. -/
  index : ι → α → Result β
  /-- Borrows the part to change it. Also gives the whole, from what the part has become. -/
  index_mut : ι → α → Result (β × (β → α))

namespace core.slice.index

variable {ι α β : Type}

/-- `&s[i]`. -/
def Slice.index (how : SliceIndex ι (Slice α) β) (s : Slice α) (i : ι) : Result β :=
  how.index i s

/-- `&mut s[i]`. -/
def Slice.index_mut (how : SliceIndex ι (Slice α) β) (s : Slice α) (i : ι) :
    Result (β × (β → Slice α)) :=
  how.index_mut i s

/-- The values of `s` from `start` up to `stop`. -/
def part (s : Slice α) (start stop : Nat) : Slice α :=
  ⟨(s.val.take stop).drop start, by
    have := s.small
    rw [List.length_drop, List.length_take]; omega⟩

/-- `s` with `new` in place of its values from `start`. A borrowed part keeps its length, so
nothing is said of a `new` that does not fit. -/
def putBack (s : Slice α) (start : Nat) (new : Slice α) : Slice α :=
  if h : start + new.val.length ≤ s.val.length then
    ⟨s.val.take start ++ (new.val ++ s.val.drop (start + new.val.length)), by
      have := s.small
      simp only [List.length_append, List.length_take, List.length_drop]; omega⟩
  else s

/-- Indexing with `start..end`, which panics if the range is backward or goes past the end. -/
def SliceIndexRangeUsizeSlice (α : Type) :
    SliceIndex (core.ops.range.Range Usize) (Slice α) (Slice α) where
  index r s :=
    if r.start.val ≤ r.end.val ∧ r.end.val ≤ s.val.length then
      ok (part s r.start.val r.end.val)
    else fail .arrayOutOfBounds
  index_mut r s :=
    if r.start.val ≤ r.end.val ∧ r.end.val ≤ s.val.length then
      ok (part s r.start.val r.end.val, putBack s r.start.val)
    else fail .arrayOutOfBounds

/-- Indexing with `start..`, which panics if it starts past the end. -/
def SliceIndexRangeFromUsizeSlice (α : Type) :
    SliceIndex (core.ops.range.RangeFrom Usize) (Slice α) (Slice α) where
  index r s :=
    if r.start.val ≤ s.val.length then ok (part s r.start.val s.val.length)
    else fail .arrayOutOfBounds
  index_mut r s :=
    if r.start.val ≤ s.val.length then
      ok (part s r.start.val s.val.length, putBack s r.start.val)
    else fail .arrayOutOfBounds

/-- Indexing with `..end`, which panics if it goes past the end. -/
def SliceIndexRangeToUsizeSlice (α : Type) :
    SliceIndex (core.ops.range.RangeTo Usize) (Slice α) (Slice α) where
  index r s :=
    if r.end.val ≤ s.val.length then ok (part s 0 r.end.val) else fail .arrayOutOfBounds
  index_mut r s :=
    if r.end.val ≤ s.val.length then ok (part s 0 r.end.val, putBack s 0)
    else fail .arrayOutOfBounds

end core.slice.index

/-- The type can be copied: the trait `Copy`. The trial needs no more of it. -/
structure core.marker.Copy (α : Type) where

/-- A `u8` can be copied. -/
def core.marker.CopyU8 : core.marker.Copy U8 := ⟨⟩

/-- `to.copy_from_slice(from)`, which panics if the lengths differ. -/
def core.slice.Slice.copy_from_slice {α : Type} (_ : core.marker.Copy α) (to «from» : Slice α) :
    Result (Slice α) :=
  if to.val.length = «from».val.length then ok «from» else fail .panic

end Aeneas.Std
