-- SPDX-License-Identifier: MIT
import LeanGz.Memory.Spec

/-!
# CRC-32, bit by bit

RFC 1952, section 8, gives the checksum as C code with a table. Each entry of that table is
eight steps of `crcBit`, so this is the same function with the table taken out. GPT
partition tables use the same checksum.
-/

namespace LeanGz

/-- One step of CRC-32, for one bit. -/
noncomputable def crcBit (c : UInt32) : UInt32 :=
  if c &&& 1 = 1 then (c >>> 1) ^^^ 0xedb88320 else c >>> 1

/-- One byte: eight steps, its lowest bit first. -/
noncomputable def crcByte (c : UInt32) (b : UInt8) : UInt32 :=
  crcBit (crcBit (crcBit (crcBit (crcBit (crcBit (crcBit (crcBit (c ^^^ b.toUInt32))))))))

/-- The CRC-32 of some bytes. -/
noncomputable def crc32 (bytes : List UInt8) : UInt32 :=
  ~~~ bytes.foldl crcByte 0xffffffff

/-! ## What is promised -/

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

end LeanGz
