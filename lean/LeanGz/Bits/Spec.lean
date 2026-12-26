-- SPDX-License-Identifier: MIT
import LeanGz.Decoder.Spec

/-!
# Reading bits

RFC 1951, section 3.1.1. The bits of a byte come lowest first, and a number of several bits
comes lowest bit first. An input is a whole number of bytes, so the bits still to be read
say where the byte boundaries are: at one, their number is a multiple of 8.
-/

namespace LeanGz

/-- Bits still to be read, the next one first. -/
abbrev Bits := List Bool

/-- The bits of a byte, lowest first. -/
noncomputable def bitsOfByte (b : UInt8) : Bits := (List.range 8).map b.toNat.testBit

/-- The bits of some bytes. -/
noncomputable def bitsOf (bytes : List UInt8) : Bits := bytes.flatMap bitsOfByte

/-- The number that some bits make, lowest first. -/
noncomputable def numberOf : Bits → Nat
  | [] => 0
  | b :: rest => b.toNat + 2 * numberOf rest

/-- Reads a number of `n` bits. -/
noncomputable def takeNumber (n : Nat) (bits : Bits) : Except Refusal (Nat × Bits) :=
  let taken := bits.take n
  if taken.length < n then .error .truncated else .ok (numberOf taken, bits.drop n)

/-- Skips to the next byte boundary. -/
noncomputable def align (bits : Bits) : Bits := bits.drop (bits.length % 8)

/-- Reads `n` whole bytes, from a byte boundary. -/
noncomputable def takeBytes : Nat → Bits → Except Refusal (List UInt8 × Bits)
  | 0, bits => .ok ([], bits)
  | n + 1, bits => do
    let (byte, bits) ← takeNumber 8 bits
    let (bytes, bits) ← takeBytes n bits
    return (UInt8.ofNat byte :: bytes, bits)

theorem takeNumber_shorter {n k : Nat} {bits rest : Bits}
    (h : takeNumber n bits = .ok (k, rest)) : rest.length + n = bits.length := by
  simp only [takeNumber, List.length_take] at h
  split at h
  · cases h
  · cases h; simp only [List.length_drop]; omega

theorem takeBytes_shorter {n : Nat} {l : List UInt8} {bits rest : Bits}
    (h : takeBytes n bits = .ok (l, rest)) : rest.length + 8 * n = bits.length := by
  induction n generalizing l bits with
  | zero => cases h; rfl
  | succ n ih =>
    simp only [takeBytes, bind, Except.bind] at h
    split at h
    · cases h
    · next v hv =>
      split at h
      · cases h
      · next w hw =>
        cases h
        have := takeNumber_shorter (rest := v.2) hv
        have := ih (l := w.1) hw
        omega

theorem align_length (bits : Bits) : (align bits).length ≤ bits.length := by simp [align]

/-- A number of several bytes, lowest first. -/
noncomputable def littleEndian : List UInt8 → Nat
  | [] => 0
  | b :: rest => b.toNat + 256 * littleEndian rest

end LeanGz
