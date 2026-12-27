-- SPDX-License-Identifier: MIT
import LeanGz.Gzip.Spec

/-!
# A simple encoder

It compresses nothing: every byte goes into a stored block. It exists for one theorem, that
the decoder's specification gives back what was encoded, and never runs in a product.
-/

namespace LeanGz

/-- A number as `n` bytes, lowest first. -/
noncomputable def littleBytes : (n : Nat) → Nat → List UInt8
  | 0, _ => []
  | n + 1, value => UInt8.ofNat value :: littleBytes n (value / 256)

/-- One stored block. The first byte holds its three header bits, and nothing else. -/
noncomputable def storedBlock (last : Bool) (bytes : List UInt8) : List UInt8 :=
  UInt8.ofNat last.toNat ::
    (littleBytes 2 bytes.length ++ littleBytes 2 (0xffff - bytes.length) ++ bytes)

/-- A DEFLATE stream that holds some bytes, 65,535 to a block. -/
noncomputable def deflateStored (bytes : List UInt8) : List UInt8 :=
  if bytes.length ≤ 0xffff then storedBlock true bytes
  else storedBlock false (bytes.take 0xffff) ++ deflateStored (bytes.drop 0xffff)
termination_by bytes.length
decreasing_by simp only [List.length_drop]; omega

/-- A gzip member that holds some bytes, with no optional field in its header. -/
noncomputable def gzipStored (bytes : List UInt8) : List UInt8 :=
  [0x1f, 0x8b, 8, 0, 0, 0, 0, 0, 0, 255] ++ deflateStored bytes ++
    littleBytes 4 (crc32 bytes).toNat ++ littleBytes 4 bytes.length

/-! ## What is promised

It is about the specification alone: that it means something. -/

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
