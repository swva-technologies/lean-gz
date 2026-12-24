-- SPDX-License-Identifier: MIT

/-!
# Why an input is refused, and what decoding gives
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

end LeanGz
