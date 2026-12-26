-- SPDX-License-Identifier: MIT
import LeanGz.Spec.Encode

/-!
# What Lean-gz promises

Every theorem this project exists to prove, as a statement a reader can check without
reading a proof. The names that end in `Promise` are the lists of promises; each field of a
list is one promise. `lean/LeanGzAudit/Kept.lean` lists what is proved so far, and the
step of `planning/PLAN.md` that builds a core proves its list.

**How to read it.** The statements take the core as a parameter. The
specification they compare it with does: `inflate`, `gunzip` and `crc32`. Everything is in plain numbers, offsets and lengths, which are
unbounded here. A core works on machine words, and proving that its words mean these
numbers is part of `exact`.

**Rules for changing it.** A statement changes only in a pull request that says so. One that
turns out false or too strong is reported to the maintainer, never weakened quietly.
`lean/LeanGzAudit/Consistent.lean` proves that nothing here contradicts itself: a stand-in
that is not a core meets each list.
-/

namespace LeanGz

/-! ## Decoders

`Decoder.Keeps`, in `lean/LeanGz/Decoder/Spec.lean`, is the list. It serves inflate and gzip. The other
lists are in `Spec.lean` of `Inflate`, `Crc32` and `Codes`. -/

/-- The most work the gzip core may do. -/
noncomputable def Gzip.budget : Budget := ⟨1024, 4, 8192⟩

/-- **C. Gzip.** What the core for one gzip member promises. -/
def Gzip.Promise (d : Decoder) : Prop := d.Keeps gunzip Gzip.budget

/-! ## The specification means something

This list is about the specification alone. -/

/-- **7.** Decoding what an encoder made gives back what it was given, says how much
input that took, and is not disturbed by what follows. -/
def RoundTrip (encode : List UInt8 → List UInt8) (spec : Nat → List UInt8 → Result) : Prop :=
  ∀ bytes rest capacity, bytes.length ≤ capacity →
    spec capacity (encode bytes ++ rest) = ⟨bytes.toArray, .ok (encode bytes).length⟩

/-- **7. Both formats round-trip.** -/
structure Encoder.Promise : Prop where
  /-- Through a DEFLATE stream of stored blocks. -/
  deflate : RoundTrip deflateStored inflate
  /-- Through a gzip member with such a stream. -/
  gzip : RoundTrip gzipStored gunzip

end LeanGz
