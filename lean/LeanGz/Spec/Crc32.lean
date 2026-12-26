-- SPDX-License-Identifier: MIT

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

end LeanGz
