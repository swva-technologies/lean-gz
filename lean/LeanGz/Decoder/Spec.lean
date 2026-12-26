-- SPDX-License-Identifier: MIT
import LeanGz.Memory.Spec

/-!
# Decoders: why an input is refused, what a call answers, and what a decoder promises

`Decoder.Keeps` is the list of promises. It serves inflate and gzip, which differ in the
specification. The sizes are plain numbers, unbounded here. A core works on machine words, and
proving that its words mean these numbers is part of `exact`.
-/

namespace LeanGz

/-- Why an input is refused. Decoding reads from the front and stops at the first reason
it meets, so every refused input has exactly one. -/
inductive Refusal where
  /-- The input ends before the format says it may. -/
  | truncated
  /-- The gzip header is not one of RFC 1952's: wrong magic bytes, a method other than 8, a
  reserved flag, or a header checksum that does not match. -/
  | badHeader
  /-- A block of the reserved type 3. -/
  | badBlockType
  /-- A stored block whose length and the complement of it disagree. -/
  | badStoredLength
  /-- Code lengths that make no acceptable set of codes. -/
  | badCodeLengths
  /-- Bits that are no code word, or a symbol with no meaning. -/
  | badSymbol
  /-- A match that starts before the first byte of the output. -/
  | distanceTooFar
  /-- The next bytes do not fit in the output's capacity. -/
  | outputFull
  /-- The output's CRC-32 is not the one in the gzip trailer. -/
  | wrongChecksum
  /-- The output's length, modulo 2^32, is not the one in the gzip trailer. -/
  | wrongLength
  deriving DecidableEq, Repr

/-- What decoding an input gives. -/
structure Result where
  /-- The bytes, in order. After a refusal, those that came before it. -/
  bytes : Array UInt8
  /-- How many bytes of the input were used, or why it was refused. -/
  ending : Except Refusal Nat

/-- A limit on work: at most `perInput * i + perOutput * o + fixed` rounds. -/
structure Budget where
  /-- For each byte of input. -/
  perInput : Nat
  /-- For each byte of output. -/
  perOutput : Nat
  /-- For each call. -/
  fixed : Nat

/-! ## Calls -/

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
noncomputable def Answer.written : Answer → Option Nat
  | .done _ written | .more written => some written
  | .refused _ => none

/-- The answer is `more`. -/
noncomputable def Answer.isMore : Answer → Bool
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
noncomputable def Decoder.goOn (d : Decoder) (first : Bool) (input : List UInt8) (capacity : Nat) :
    (limits : List Nat) → Memory → List Outcome
  | [], _ => []
  | limit :: limits, before =>
    let o := d.call first input capacity limit before
    o :: if o.answer.isMore then d.goOn false input capacity limits o.after else []

/-- All the calls for one input, from the first. -/
noncomputable def Decoder.calls (d : Decoder) := d.goOn true

/-- Sizes that a caller can really hand over. No Rust slice is longer than `2^63 - 1`
bytes, and a limit is a machine word. -/
def Fits (input : List UInt8) (capacity : Nat) (limits : List Nat) : Prop :=
  input.length < 2 ^ 63 ∧ capacity < 2 ^ 63 ∧ ∀ limit ∈ limits, limit < 2 ^ 64

/-- The right answer once `limit` bytes in all were allowed. It is `more` exactly when the
specification has another byte to write after them. So a limit equal to the capacity is
enough to finish. -/
noncomputable def Result.upTo (r : Result) (limit : Nat) : Answer :=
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

end LeanGz
