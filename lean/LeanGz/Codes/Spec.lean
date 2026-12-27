-- SPDX-License-Identifier: MIT
import LeanGz.Bits.Spec

/-!
# Codes given by their lengths

RFC 1951, section 3.2.2. An alphabet's codes are fixed by the length of each symbol's code
word, 0 for a symbol that has none.
-/

namespace LeanGz

/-- The longest code word of any alphabet. -/
noncomputable def longestWord : Nat := 15

/-- How many symbols have a word of `n` bits: the RFC's `bl_count`, where no word has 0. -/
noncomputable def countOf (lengths : List Nat) (n : Nat) : Nat := if n = 0 then 0 else lengths.count n

/-- The value of the first word of `n` bits: the RFC's `next_code`, before step 3. -/
noncomputable def firstWord (lengths : List Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => 2 * (firstWord lengths n + countOf lengths n)

/-- The `n` bits of a value, highest first: the order in which a code word is stored. -/
noncomputable def wordBits (n value : Nat) : Bits := (List.range n).map fun i => value.testBit (n - 1 - i)

/-- The word of a symbol: words of one length have consecutive values, in the order of
their symbols. -/
noncomputable def wordOf (lengths : List Nat) (symbol : Nat) : Bits :=
  let n := lengths.getD symbol 0
  wordBits n (firstWord lengths n + (lengths.take symbol).count n)

/-- Code words that may still come, each with its symbol. -/
abbrev Code := List (Bits × Nat)

/-- The code that some lengths give. -/
noncomputable def codeOf (lengths : List Nat) : Code :=
  ((List.range lengths.length).filter (lengths.getD · 0 ≠ 0)).map fun s => (wordOf lengths s, s)

/-- What is left of a code after one bit: the words that start with it, without it. -/
noncomputable def Code.after (bit : Bool) (code : Code) : Code :=
  code.filterMap fun
    | (b :: word, s) => if b = bit then some (word, s) else none
    | ([], _) => none

/-- Reads one symbol, a bit at a time. It refuses as soon as no word can match, and asks
for a bit only while one still can. -/
noncomputable def Code.read (code : Code) : Bits → Except Refusal (Nat × Bits)
  | [] => if code.isEmpty then .error .badSymbol else .error .truncated
  | bit :: rest =>
    let left := code.after bit
    match left.find? (·.1.isEmpty) with
    | some (_, s) => .ok (s, rest)
    | none => if left.isEmpty then .error .badSymbol else left.read rest

theorem Code.read_shorter {code : Code} {bits rest : Bits} {s : Nat}
    (h : code.read bits = .ok (s, rest)) : rest.length < bits.length := by
  induction bits generalizing code with
  | nil => unfold Code.read at h; split at h <;> cases h
  | cons b bits ih =>
    unfold Code.read at h
    dsimp only at h
    split at h
    · cases h; simp
    · split at h
      · cases h
      · have := ih h; simp only [List.length_cons]; omega

/-- How much of all possible words of 15 bits a set of lengths takes up. -/
noncomputable def used (lengths : List Nat) : Nat :=
  ((List.range (longestWord + 1)).map fun n => countOf lengths n * 2 ^ (longestWord - n)).sum

/-- Every sequence of bits starts with exactly one word: the lengths ask for neither too
many words nor too few. -/
def Complete (lengths : List Nat) : Prop := used lengths = 2 ^ longestWord

/-- The two incomplete sets of distance codes that section 3.2.7 allows: no code at all,
and a single one of one bit. -/
def FewDistances (lengths : List Nat) : Prop :=
  ∀ n ∈ lengths, n = 0 ∨ n = 1 ∧ lengths.count 1 = 1

noncomputable instance (lengths : List Nat) : Decidable (Complete lengths) :=
  inferInstanceAs (Decidable (_ = _))

noncomputable instance (lengths : List Nat) : Decidable (FewDistances lengths) := by
  unfold FewDistances; infer_instance

/-! ## What is promised

It is about the specification alone. -/

/-- **Codes are unambiguous.** Unless some lengths ask for more words than there are, each
symbol's word reads back as that symbol, whatever follows it. -/
def Codes.Promise : Prop :=
  ∀ lengths symbol rest, (∀ n ∈ lengths, n ≤ longestWord) →
    used lengths ≤ 2 ^ longestWord →
    lengths.getD symbol 0 ≠ 0 →
    (codeOf lengths).read (wordOf lengths symbol ++ rest) = .ok (symbol, rest)

end LeanGz
