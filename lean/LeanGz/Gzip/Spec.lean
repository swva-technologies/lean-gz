-- SPDX-License-Identifier: MIT
import LeanGz.Crc32.Spec
import LeanGz.Inflate.Spec

/-!
# Gzip

RFC 1952: one member, which is a header, a DEFLATE stream, and a trailer with the CRC-32
and the length of what comes out. `docs/FORMAT.md` lists the choices the RFC leaves open.
-/

namespace LeanGz

/-- Skips an optional field of the header that ends with a zero byte. -/
noncomputable def skipText (present : Bool) (input : List UInt8) (start : Nat) : Except Refusal Nat :=
  if present then
    match (input.drop start).idxOf? 0 with
    | none => .error .truncated
    | some length => .ok (start + length + 1)
  else .ok start

/-- Skips the optional extra field: two bytes of length, then that many. What is in them is
not looked at. -/
noncomputable def skipExtra (present : Bool) (input : List UInt8) (start : Nat) : Except Refusal Nat :=
  if present then
    let next := start + 2 + littleEndian ((input.drop start).take 2)
    if input.length < start + 2 ∨ input.length < next then .error .truncated else .ok next
  else .ok start

/-- Checks and skips the optional checksum of the header: the low 16 bits of the CRC-32 of
all the header's bytes before it. -/
noncomputable def skipChecksum (present : Bool) (input : List UInt8) (start : Nat) : Except Refusal Nat :=
  if present then
    if input.length < start + 2 then .error .truncated
    else if littleEndian ((input.drop start).take 2) = (crc32 (input.take start)).toNat % 2 ^ 16 then
      .ok (start + 2)
    else .error .badHeader
  else .ok start

/-- The length of a member's header. -/
noncomputable def headerLength (input : List UInt8) : Except Refusal Nat := do
  if input.length < 10 then throw .truncated
  let flags := (input.getD 3 0).toNat
  if input.take 3 ≠ [0x1f, 0x8b, 8] ∨ 32 ≤ flags then throw .badHeader
  let start ← skipExtra (flags.testBit 2) input 10
  let start ← skipText (flags.testBit 3) input start
  let start ← skipText (flags.testBit 4) input start
  skipChecksum (flags.testBit 1) input start

/-- Checks the eight bytes after the DEFLATE stream against what came out. -/
noncomputable def checkTrailer (bytes trailer : List UInt8) : Except Refusal Unit :=
  if trailer.length < 8 then .error .truncated
  else if littleEndian (trailer.take 4) ≠ (crc32 bytes).toNat then .error .wrongChecksum
  else if littleEndian ((trailer.drop 4).take 4) ≠ bytes.length % 2 ^ 32 then .error .wrongLength
  else .ok ()

/-- **What a gzip member means.** `input` starts with the member, and may go on after it.
At most `capacity` bytes come out. -/
noncomputable def gunzip (capacity : Nat) (input : List UInt8) : Result :=
  match headerLength input with
  | .error why => ⟨#[], .error why⟩
  | .ok header =>
    let body := inflate capacity (input.drop header)
    ⟨body.bytes, do
      let used ← body.ending
      checkTrailer body.bytes.toList (input.drop (header + used))
      return header + used + 8⟩

/-! ## What is promised -/

/-- The most work the gzip core may do. -/
noncomputable def Gzip.budget : Budget := ⟨1024, 4, 8192⟩

/-- **C. Gzip.** What the core for one gzip member promises. -/
def Gzip.Promise (d : Decoder) : Prop := d.Keeps gunzip Gzip.budget

end LeanGz
