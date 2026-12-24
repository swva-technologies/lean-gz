-- SPDX-License-Identifier: MIT
import LeanGz.Spec.Encode
import LeanGz.Spec.Stored

/-!
# What Lean-gz promises

Every theorem this project exists to prove, as a statement a reader can check without
reading a proof. The names that end in `Promise` are the lists of promises; each field of a
list is one promise. `lean/LeanGzAudit/Kept.lean` lists what is proved so far, and the
step of `planning/PLAN.md` that builds a core proves its list.

**How to read it.** Most cores do not exist yet, so the statements take them as a parameter. The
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

/-! ## Vocabulary: memory, and what a call does to it -/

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

/-- A limit on work: at most `perInput * i + perOutput * o + fixed` rounds. -/
structure Budget where
  /-- For each byte of input. -/
  perInput : Nat
  /-- For each byte of output. -/
  perOutput : Nat
  /-- For each call. -/
  fixed : Nat

/-! ## Decoders

One list of promises serves inflate and gzip. They differ in the specification. -/

/-- What a call answers. -/
inductive Answer where
  /-- The input was accepted: it used `consumed` bytes of it and wrote `written` in all. -/
  | done (consumed written : Nat)
  /-- There is more to write. So far `written` bytes are there, counted from the first call. -/
  | more (written : Nat)
  /-- The input was refused. -/
  | refused (why : Refusal)
  deriving DecidableEq, Repr

/-- How many bytes of the output an answer vouches for. None after a refusal. -/
def Answer.written : Answer → Option Nat
  | .done _ written | .more written => some written
  | .refused _ => none

/-- The answer is `more`. -/
def Answer.isMore : Answer → Bool
  | .more _ => true
  | _ => false

/-- What one call did. -/
structure Outcome where
  /-- What it answered. -/
  answer : Answer
  /-- What memory holds after it. -/
  after : Memory
  /-- Its loads and stores, first to last. -/
  accesses : List Access
  /-- How many times its loops went round, those inside other loops included. Table
  building is loops too. -/
  rounds : Nat

/-- A decoder as its caller sees it. -/
structure Decoder where
  /-- The size of its work area, in 64-bit words. -/
  workWords : Nat
  /-- One call: the first for an input, or a later one that goes on from what the work area
  holds. It writes at most `limit` more bytes. -/
  call : (first : Bool) → (input : List UInt8) → (capacity limit : Nat) → Memory → Outcome

/-- Calls for one input, each going on from the one before, until one answers something other than
`more` or the limits run out. -/
def Decoder.goOn (d : Decoder) (first : Bool) (input : List UInt8) (capacity : Nat) :
    (limits : List Nat) → Memory → List Outcome
  | [], _ => []
  | limit :: limits, before =>
    let o := d.call first input capacity limit before
    o :: if o.answer.isMore then d.goOn false input capacity limits o.after else []

/-- All the calls for one input, from the first. -/
def Decoder.calls (d : Decoder) := d.goOn true

/-- Sizes that a caller can really hand over. No Rust slice is longer than `2^63 - 1`
bytes, and a limit is a machine word. -/
def Fits (input : List UInt8) (capacity : Nat) (limits : List Nat) : Prop :=
  input.length < 2 ^ 63 ∧ capacity < 2 ^ 63 ∧ ∀ limit ∈ limits, limit < 2 ^ 64

/-- The right answer once `limit` bytes in all were allowed. It is `more` exactly when the
specification has another byte to write after them. So a limit equal to the capacity is
enough to finish. -/
def Result.upTo (r : Result) (limit : Nat) : Answer :=
  if limit < r.bytes.size then .more limit
  else match r.ending with
    | .ok consumed => .done consumed r.bytes.size
    | .error why => .refused why

/-- What a decoder promises, for the format that `spec` describes: **for every input**, and
whatever the output region and the work area held before. -/
structure Decoder.Keeps (d : Decoder) (spec : Nat → List UInt8 → Result) (budget : Budget) :
    Prop where
  /-- **1. Exact.** The first call answers what the specification says. Where it answers
  with a length, the output region holds the specification's bytes up to there. A
  limit of at least the capacity makes it one complete call. -/
  exact : ∀ input capacity limit before, Fits input capacity [limit] →
    let r := spec capacity input
    let o := d.call true input capacity limit before
    o.answer = r.upTo limit ∧
      ∀ w, o.answer.written = some w → ∀ p, p < w → o.after.output p = r.bytes.getD p 0
  /-- **2. In bounds.** Over any sequence of calls, every load is inside the input or
  the work area, or reads bytes of the output that these calls have already written. Every
  store is inside the output region or the work area. -/
  in_bounds : ∀ input capacity limits before, Fits input capacity limits →
    AllAllowed ((d.calls input capacity limits before).flatMap (·.accesses))
      input.length capacity (8 * d.workWords)
  /-- The list of accesses is honest: a byte or a word that changed was stored to. -/
  changes_are_stores : ∀ first input capacity limit before, Fits input capacity [limit] →
    let o := d.call first input capacity limit before
    (∀ p, o.after.output p ≠ before.output p →
      ∃ a ∈ o.accesses, a.region = .output ∧ a.store ∧ a.Covers p) ∧
    ∀ i, o.after.work i ≠ before.work i →
      ∃ a ∈ o.accesses, a.region = .work ∧ a.store ∧ ∃ p, a.Covers p ∧ p / 8 = i
  /-- **3. Frame.** After any sequence of calls, output bytes past the length that the last
  one answered are what they were before the first. -/
  frame : ∀ input capacity limits before, Fits input capacity limits →
    ∀ o ∈ (d.calls input capacity limits before).getLast?, ∀ w, o.answer.written = some w →
      ∀ p, w ≤ p → o.after.output p = before.output p
  /-- **4. Bounded work.** One call, wherever it comes in a sequence. -/
  bounded : ∀ input capacity limits before, Fits input capacity limits →
    ∀ x ∈ limits.zip (d.calls input capacity limits before),
      x.2.rounds ≤ budget.perInput * input.length + budget.perOutput * min x.1 capacity +
        budget.fixed
  /-- All calls together. The input is paid for once, not once for each call. -/
  bounded_together : ∀ input capacity limits before, Fits input capacity limits →
    ((d.calls input capacity limits before).map (·.rounds)).sum ≤
      budget.perInput * input.length + budget.perOutput * min limits.sum capacity +
        budget.fixed * limits.length
  /-- **5. Resumable.** Any sequence of calls ends like one call that is allowed as many
  bytes in all. Past the capacity a limit makes no difference. -/
  resumable : ∀ input capacity limits limit before before',
    limits ≠ [] → Fits input capacity limits → limit < 2 ^ 64 →
    min limits.sum capacity = min limit capacity →
    let one := d.call true input capacity limit before'
    ∀ o ∈ (d.calls input capacity limits before).getLast?,
      o.answer = one.answer ∧
        ∀ w, o.answer.written = some w → ∀ p, p < w → o.after.output p = one.after.output p

/-- The most work the stored-block decoder may do: a round for each byte of input, and one
more for each call. -/
def Stored.budget : Budget := ⟨1, 0, 1⟩

/-- **The pilot.** What the core for a stream of stored blocks promises. It goes when the
inflate core replaces the pilot. -/
def Stored.Promise (d : Decoder) : Prop := d.Keeps inflateStored Stored.budget

/-- The most work the inflate core may do. `planning/PLAN.md` derives the numbers from the
design of the tables. -/
def Inflate.budget : Budget := ⟨1024, 4, 8192⟩

/-- **B. Inflate.** What the core for one DEFLATE stream promises. -/
def Inflate.Promise (d : Decoder) : Prop := d.Keeps inflate Inflate.budget

/-- The most work the gzip core may do. -/
def Gzip.budget : Budget := ⟨1024, 4, 8192⟩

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
