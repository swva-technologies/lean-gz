-- SPDX-License-Identifier: MIT
import LeanGz.Spec.Encode

/-!
# What Lean-gz promises

Every theorem this project exists to prove, as a statement a reader can check without
reading a proof. The names that end in `Promise` are the lists of promises; each field of a
list is one promise. `lean/LeanGzAudit/Kept.lean` lists what is proved so far, and the
step of `planning/PLAN.md` that builds a core proves its list.

**How to read it.** The statements take the core as a parameter. The
specification they compare it with does: `inflate`, `gunzip` and `crc32` in
`lean/LeanGz/Spec/`. Everything is in plain numbers, offsets and lengths, which are
unbounded here. A core works on machine words, and proving that its words mean these
numbers is part of `exact`.

**Rules for changing it.** A statement changes only in a pull request that says so. One that
turns out false or too strong is reported to the maintainer, never weakened quietly.
`lean/LeanGzAudit/Consistent.lean` proves that nothing here contradicts itself: a stand-in
that is not a core meets each list.
-/

namespace LeanGz

/-! ## Decoders

`Decoder.Keeps`, in `lean/LeanGz/Decoder/Spec.lean`, is the list. It serves inflate and gzip. -/

/-- The most work the inflate core may do. `planning/PLAN.md` derives the numbers from the
design of the tables. -/
noncomputable def Inflate.budget : Budget := ⟨1024, 4, 8192⟩

/-- **B. Inflate.** What the core for one DEFLATE stream promises. -/
def Inflate.Promise (d : Decoder) : Prop := d.Keeps inflate Inflate.budget

/-- The most work the gzip core may do. -/
noncomputable def Gzip.budget : Budget := ⟨1024, 4, 8192⟩

/-- **C. Gzip.** What the core for one gzip member promises. -/
def Gzip.Promise (d : Decoder) : Prop := d.Keeps gunzip Gzip.budget

/-! ## CRC-32 -/

/-- The CRC-32 core as its caller sees it. -/
structure Checksum where
  /-- The size of its tables, in 64-bit words. -/
  workWords : Nat
  /-- Fills the tables. Gives what the work area then holds, the accesses and the rounds. -/
  prepare : (work : Nat → UInt64) → (Nat → UInt64) × List Access × Nat
  /-- Goes on from the CRC-32 of some bytes to that of those and `input` after them. Gives
  the new one, the accesses and the rounds. It returns no memory, so it changes none. -/
  update : (work : Nat → UInt64) → (crc : UInt32) → (input : List UInt8) →
    UInt32 × List Access × Nat

/-- **A, 6. CRC-32.** What its core promises. -/
structure Crc32.Promise (c : Checksum) : Prop where
  /-- It equals the bit-by-bit definition, in one call or in many: with prepared tables, going on
  from the CRC-32 of `done`, which is 0 for no bytes, gives that of `done ++ input`. -/
  exact : ∀ work done input, input.length < 2 ^ 63 →
    (c.update (c.prepare work).1 (crc32 done) input).1 = crc32 (done ++ input)
  /-- Preparing touches only the work area. -/
  prepare_in_bounds : ∀ work, AllAllowed (c.prepare work).2.1 0 0 (8 * c.workWords)
  /-- What preparing changed, it stored to. -/
  changes_are_stores : ∀ work i, (c.prepare work).1 i ≠ work i →
    ∃ a ∈ (c.prepare work).2.1, a.region = .work ∧ a.store ∧ ∃ p, a.Covers p ∧ p / 8 = i
  /-- An update reads only the input and the tables, and stores nothing. -/
  update_in_bounds : ∀ work crc input, input.length < 2 ^ 63 →
    AllAllowed (c.update work crc input).2.1 input.length 0 (8 * c.workWords) ∧
      ∀ a ∈ (c.update work crc input).2.1, a.store = false
  /-- Preparing does a fixed amount of work. -/
  prepare_bounded : ∀ work, (c.prepare work).2.2 ≤ 4096
  /-- An update goes round at most once for each byte, and 8 times more. -/
  update_bounded : ∀ work crc input, input.length < 2 ^ 63 →
    (c.update work crc input).2.2 ≤ input.length + 8

/-! ## The specification means something

These two lists are about the specification alone. -/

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

/-- **Codes are unambiguous.** Unless some lengths ask for more words than there are, each
symbol's word reads back as that symbol, whatever follows it. -/
def Codes.Promise : Prop :=
  ∀ lengths symbol rest, (∀ n ∈ lengths, n ≤ longestWord) →
    used lengths ≤ 2 ^ longestWord →
    lengths.getD symbol 0 ≠ 0 →
    (codeOf lengths).read (wordOf lengths symbol ++ rest) = .ok (symbol, rest)

end LeanGz
