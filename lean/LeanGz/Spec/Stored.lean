-- SPDX-License-Identifier: MIT
import LeanGz.Spec.Inflate

/-!
# DEFLATE with stored blocks only

What the pilot core decodes. It is `inflate` with the two compressed kinds of block refused,
as if their types were not defined. It goes when the inflate core replaces the pilot.
-/

namespace LeanGz

/-- Stored blocks, up to and including the one marked as the last. -/
def readStoredBlocks (capacity : Nat) (bits : Bits) (out : Array UInt8) :
    Array UInt8 × Except Refusal Bits :=
  match _h : takeNumber 3 bits with
  | .error why => (out, .error why)
  | .ok (header, rest) =>
    if header / 2 ≠ 0 then (out, .error .badBlockType)
    else match _h' : readBlock 0 capacity rest out with
      | (out, .error why) => (out, .error why)
      | (out, .ok rest') =>
        if header % 2 = 1 then (out, .ok rest') else readStoredBlocks capacity rest' out
termination_by bits.length
decreasing_by have := takeNumber_shorter _h; have := readBlock_shorter _h'; omega

/-- What a DEFLATE stream of stored blocks means. -/
def inflateStored (capacity : Nat) (input : List UInt8) : Result :=
  let (bytes, ending) := readStoredBlocks capacity (bitsOf input) #[]
  ⟨bytes, ending.map fun rest => input.length - rest.length / 8⟩

end LeanGz
