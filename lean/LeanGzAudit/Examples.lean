-- SPDX-License-Identifier: MIT
import LeanGzAudit.Specifications

/-!
# Small checks of the specification

A promise is only as good as the definitions it is written in. These run them on values
known from elsewhere: the RFCs, and files made by zlib. The build fails if one is wrong.
`scripts/compare_zlib.py` compares many more with zlib.
-/

namespace LeanGzAudit

open LeanGz

/-- Decoding ends with this refusal. -/
def refuses (r : Result) (why : Refusal) : Bool :=
  match r.ending with
  | .error w => w = why
  | .ok _ => false

/-- Decoding gives these bytes and uses this much input. -/
def gives (r : Result) (bytes : List UInt8) (used : Nat) : Bool :=
  match r.ending with
  | .ok u => u = used ∧ r.bytes.toList = bytes
  | .error _ => false

/-- The bytes of a text. -/
def text (s : String) : List UInt8 := s.toUTF8.toList

/-- Bits as bytes, the last one filled up with zeros. -/
def packed (bits : List Bits) : List UInt8 :=
  let all := bits.flatten
  (List.range ((all.length + 7) / 8)).map fun i =>
    UInt8.ofNat (numberOf ((all.drop (8 * i)).take 8))

/-- A number in `width` bits, lowest first. -/
def number (width value : Nat) : Bits := (List.range width).map value.testBit

/-! ## CRC-32 -/

-- The published check value, and the checksum of nothing.
#guard crc32 (text "123456789") = 0xcbf43926
#guard crc32 [] = 0

/-! ## Codes -/

-- The two examples of RFC 1951, section 3.2.2.
#guard (List.range 4).map (wordOf [2, 1, 3, 3]) =
  [[true, false], [false], [true, true, false], [true, true, true]]
#guard (List.range 8).map (numberOf ∘ List.reverse ∘ wordOf [3, 3, 3, 3, 3, 2, 4, 4]) =
  [2, 3, 4, 5, 6, 0, 14, 15]

-- The fixed codes, at both ends of each row of the table in section 3.2.6.
#guard [0, 143, 144, 255, 256, 279, 280, 287].map (fun s =>
    (fixedCodes.literals.find? (·.2 = s)).map fun e => (e.1.length, numberOf e.1.reverse)) =
  [(8, 0b00110000), (8, 0b10111111), (9, 0b110010000), (9, 0b111111111), (7, 0b0000000),
   (7, 0b0010111), (8, 0b11000000), (8, 0b11000111)].map some

-- Both ends of the tables of section 3.2.5. Symbol 284 with all its extra bits is 258.
#guard lengthTable.length = 29 ∧ distanceTable.length = 30
#guard lengthTable.getLast? = some (258, 0) ∧ lengthTable[27]? = some (227, 5)
#guard distanceTable.getLast?.map (fun e => e.1 + 2 ^ e.2 - 1) = some 32768

-- Complete, too many, too few, and the two exceptions for distances.
#guard Complete [1, 1] ∧ Complete [2, 1, 3, 3] ∧ ¬ Complete [1, 1, 1] ∧ ¬ Complete [1]
#guard FewDistances [0, 0] ∧ FewDistances [0, 1, 0] ∧ ¬ FewDistances [1, 1] ∧ ¬ FewDistances [2]

/-- `Codes.Promise` for one list of lengths, with two bits after each word. -/
def readsBack (lengths : List Nat) : Bool :=
  (List.range lengths.length).all fun s => lengths.getD s 0 == 0 ||
    match (codeOf lengths).read (wordOf lengths s ++ [true, false]) with
    | .ok found => found == (s, [true, false])
    | .error _ => false

-- It holds for every four lengths up to 4 that do not ask for too many words, and fails
-- for some that do.
#guard (List.range 625).all fun n =>
  let lengths := [n % 5, n / 5 % 5, n / 25 % 5, n / 125]
  2 ^ 15 < used lengths || readsBack lengths
#guard readsBack [5, 0, 15, 3, 2, 1] && !readsBack [1, 1, 1]

/-! ## DEFLATE -/

/-- A fixed block that zlib made of `hello hello hello hello, Lean-gz!`. -/
def hello : List UInt8 :=
  [203, 72, 205, 201, 201, 87, 200, 64, 39, 117, 20, 124, 82, 19, 243, 116, 211, 171, 20, 1]

#guard gives (inflate 100 hello) (text "hello hello hello hello, Lean-gz!") 20
-- What follows the stream is left alone.
#guard gives (inflate 100 (hello ++ [1, 2, 3])) (text "hello hello hello hello, Lean-gz!") 20
-- The capacity is a hard limit: 33 bytes fit in 33, and not in 32.
#guard gives (inflate 33 hello) (text "hello hello hello hello, Lean-gz!") 20
#guard refuses (inflate 32 hello) .outputFull
#guard (List.range 20).all fun n => refuses (inflate 100 (hello.take n)) .truncated

-- A copy may overlap itself: one byte, then 258 copies of it, by symbol 285 at distance 1.
#guard gives (inflate 300 (packed [number 3 3, wordBits 8 0x31, wordBits 8 0b11000101,
  number 5 0, number 7 0])) (.replicate 259 1) 4
-- The same length by symbol 284 with all its extra bits.
#guard gives (inflate 300 (packed [number 3 3, wordBits 8 0x31, wordBits 8 0b11000100,
  number 5 31, number 5 0, number 7 0])) (.replicate 259 1) 5

-- Each way to refuse a block.
#guard refuses (inflate 9 []) .truncated
#guard refuses (inflate 9 [7]) .badBlockType
#guard refuses (inflate 9 [1, 1, 0, 0xff, 0xff, 65]) .badStoredLength
#guard gives (inflate 9 [1, 1, 0, 0xfe, 0xff, 65]) [65] 6
#guard refuses (inflate 9 (packed [number 3 3, wordBits 8 0b11000110])) .badSymbol -- 286
#guard refuses (inflate 9 (packed [number 3 3, wordBits 8 0b11000111])) .badSymbol -- 287
#guard refuses (inflate 9 (packed [number 3 3, wordBits 8 0x31, wordBits 7 1, wordBits 5 30]))
  .badSymbol
#guard refuses (inflate 9 (packed [number 3 3, wordBits 8 0x31, wordBits 7 1, wordBits 5 31]))
  .badSymbol
#guard refuses (inflate 9 (packed [number 3 3, wordBits 8 0x31, wordBits 7 1, wordBits 5 1]))
  .distanceTooFar

/-- A last dynamic block. The length code gives four bits to every length up to 15, and no
word to a repeat, so each length is written out. -/
def dynamic (literals distances : List Nat) (body : List Bits) : List UInt8 :=
  packed ([number 3 5, number 5 (literals.length - 257), number 5 (distances.length - 1),
      number 4 15] ++
    lengthOrder.map (fun s => number 3 (if s < 16 then 4 else 0)) ++
    (literals ++ distances).map (wordBits 4) ++ body)

/-- Lengths for `count` symbols, given for some of them. -/
def lengths (count : Nat) (known : List (Nat × Nat)) : List Nat :=
  (List.range count).map fun s => (known.lookup s).getD 0

/-- A code with words `0` for the byte 65, `10` for the end, and `11` for length 3. -/
def three : List Nat := lengths 258 [(65, 1), (256, 2), (257, 2)]

-- One distance of one bit, 31 and 32 distance codes, and none at all.
#guard gives (inflate 9 (dynamic three [1] [[false, true, true, false, true, false]]))
  (.replicate 4 65) 140
#guard gives (inflate 9 (dynamic three (lengths 31 [(0, 1), (30, 1)])
  [[false, true, true, false, true, false]])) (.replicate 4 65) 155
#guard gives (inflate 9 (dynamic three (.replicate 32 0) [[false, true, false]])) [65] 155
-- The unused word of that one distance, a match without distances, and symbol 30.
#guard refuses (inflate 9 (dynamic three [1] [[false, true, true, true]])) .badSymbol
#guard refuses (inflate 9 (dynamic three [0] [[false, true, true, true]])) .badSymbol
#guard refuses (inflate 9 (dynamic three (lengths 31 [(0, 1), (30, 1)])
  [[false, true, true, true]])) .badSymbol
-- No end of block, too many words, too few, one alone, and 287 literal codes.
#guard refuses (inflate 9 (dynamic (lengths 257 [(65, 1), (66, 1)]) [1] [])) .badCodeLengths
#guard refuses (inflate 9 (dynamic (lengths 257 [(65, 1), (66, 1), (256, 1)]) [1] []))
  .badCodeLengths
#guard refuses (inflate 9 (dynamic (lengths 257 [(65, 1), (256, 2)]) [1] [])) .badCodeLengths
#guard refuses (inflate 9 (dynamic (lengths 257 [(256, 1)]) [1] [[false]])) .badCodeLengths
#guard refuses (inflate 9 (dynamic (lengths 287 [(65, 1), (256, 1)]) [1] [])) .badCodeLengths
#guard refuses (inflate 9 (dynamic three [2] [])) .badCodeLengths
#guard refuses (inflate 9 (dynamic three [1, 1, 1] [])) .badCodeLengths

/-! ## Gzip -/

/-- A member with every optional field, around `hello`. `flags` and what follows the
header's checksum can be spoiled. -/
def member (flags : UInt8) (checksum trailer : List UInt8) : List UInt8 :=
  [0x1f, 0x8b, 8, flags, 0, 0, 0, 0, 0, 3, 2, 0, 7, 7] ++ text "a" ++ [0] ++ text "bc" ++ [0] ++
    checksum ++ hello ++ trailer

/-- The right checksum of that header. -/
def headerSum : List UInt8 := littleBytes 2 (crc32 ((member 0x1f [] []).take 19)).toNat

/-- The right trailer. -/
def trailer : List UInt8 :=
  littleBytes 4 (crc32 (text "hello hello hello hello, Lean-gz!")).toNat ++ [33, 0, 0, 0]

#guard gives (gunzip 99 (member 0x1f headerSum trailer ++ [9]))
  (text "hello hello hello hello, Lean-gz!") 49
#guard refuses (gunzip 99 (member 0x1f [1, 2] trailer)) .badHeader
#guard refuses (gunzip 99 (member 0x3f headerSum trailer)) .badHeader
#guard refuses (gunzip 99 (member 0x1f headerSum ([0] ++ trailer.drop 1))) .wrongChecksum
#guard refuses (gunzip 99 (member 0x1f headerSum (trailer.take 7 ++ [1]))) .wrongLength
#guard refuses (gunzip 99 (member 0x1f headerSum (trailer.take 7))) .truncated
#guard refuses (gunzip 32 (member 0x1f headerSum trailer)) .outputFull
#guard gives (gunzip 5 (gzipStored (text "Adler"))) (text "Adler") 28

end LeanGzAudit
