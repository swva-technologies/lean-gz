-- SPDX-License-Identifier: MIT
import LeanGz.Promises

/-!
Prints what the specification answers for inputs made from a fixed seed, for the core that its
argument names. The first word is how many cases follow. Bytes are in hexadecimal and
numbers in decimal.

* `stored`, for `src/replay.rs`: DEFLATE streams of stored blocks, and corrupted ones. A case is the
  input, the capacity, the bytes that come out, how many calls there are, and for each its
  limit and its answer.
* `crc32`, for `src/crc32.rs`. A case is the input, how many pieces it comes in, and for each its
  length and the CRC-32 of all the bytes up to its end.
* `codes`, for `src/codes.rs`. A case is the lengths of the words for literals, those for distances,
  whether the specification accepts them, how many numbers there are to read, and for each the
  number and what the specification reads from its 15 lowest bits in either code: 16 times the
  symbol plus the bits used, or 0. Where there are no distances, it is a code for code lengths.
-/

open LeanGz

/-- The next pseudorandom number, by splitmix64. -/
def next (s : UInt64) : UInt64 × UInt64 :=
  let s := s + 0x9e3779b97f4a7c15
  let z := (s ^^^ (s >>> 30)) * 0xbf58476d1ce4e5b9
  let z := (z ^^^ (z >>> 27)) * 0x94d049bb133111eb
  (z ^^^ (z >>> 31), s)

/-- A number below `n`. -/
def below (n : Nat) : StateM UInt64 Nat := do
  let r ← modifyGet next
  return r.toNat % n

/-- One of some values, or the first if there are none. -/
def pick (values : List Nat) : StateM UInt64 Nat := do
  return values.getD (← below values.length) 0

/-- Some pseudorandom bytes. -/
def bytes (n : Nat) : StateM UInt64 (List UInt8) :=
  (List.range n).mapM fun _ => return (← below 256).toUInt8

/-- A stream of stored blocks of many sizes, empty ones among them. The five bits of a
header that mean nothing are pseudorandom. -/
def stream : StateM UInt64 (List UInt8) := do
  let count := 1 + (← below 5)
  let mut out := []
  for i in List.range count do
    let size ← pick [0, 1, 7, 8, 9, ← below 40, ← below 40, ← below 300]
    let last := if i + 1 = count then 1 else 0
    let header := UInt8.ofNat (last + 8 * (← below 32))
    out := out ++ (header :: (storedBlock false (← bytes size)).tail)
  return out ++ (← bytes (← below 4))

/-- An input: as it was made, or cut short, or with a few bytes changed. -/
def input : StateM UInt64 (List UInt8) := do
  let whole ← stream
  match ← below 6 with
  | 0 | 1 | 2 => return whole
  | 3 => return whole.take (← below (whole.length + 1))
  | 4 => return whole.set (← below whole.length) (← below 256).toUInt8
  | _ => return whole.set (← below 5) (← below 8).toUInt8

/-- Bytes in hexadecimal, or `-` for none. -/
def hex (bytes : List UInt8) : String :=
  let digit n := "0123456789abcdef".toList.getD n '0'
  if bytes.isEmpty then "-"
  else bytes.foldl (fun s b => (s.push (digit (b.toNat / 16))).push (digit (b.toNat % 16))) ""

/-- An answer: 0 and two numbers, 1 and one number, or 2 and why. -/
def printed : Answer → String
  | .done consumed written => s!"0 {consumed} {written}"
  | .more written => s!"1 {written}"
  | .refused .truncated => "2 truncated"
  | .refused .badBlockType => "2 type"
  | .refused .badStoredLength => "2 length"
  | .refused .outputFull => "2 full"
  | .refused _ => "2 other"

/-- The calls for an input: limits, and the answer to each, up to the last. -/
def calls (r : Result) (style : Nat) : (fuel total : Nat) → StateM UInt64 (List String)
  | 0, _ => return []
  | fuel + 1, total => do
    let limit ← match style with
      | 0 => pure (2 ^ 64 - 1)
      | 1 => below 20
      | _ => pick [0, 1, 7, 8, 9, 64, ← below 300, 2 ^ 63, 2 ^ 64 - 1]
    let answer := r.upTo (total + limit)
    let line := s!"{limit} {printed answer}"
    if answer.isMore then return line :: (← calls r style fuel (total + limit)) else return [line]

/-- One case for stored blocks. -/
def one : StateM UInt64 String := do
  let input ← input
  let free := (inflateStored 4096 input).bytes.size
  let capacity ← match ← below 4 with
    | 0 => below (free + 1)
    | 1 => pure free
    | _ => return ← finish input (free + (← below 20))
  finish input capacity
where
  /-- The case, once its capacity is known. -/
  finish (input : List UInt8) (capacity : Nat) : StateM UInt64 String := do
    let r := inflateStored capacity input
    let calls ← calls r (← below 3) 100 0
    return s!"{hex input} {capacity} {hex r.bytes.toList} {calls.length} {" ".intercalate calls}"

/-- One input for CRC-32, in pieces. -/
def checksums : StateM UInt64 String := do
  let sizes ← (List.range (1 + (← below 4))).mapM fun _ => do
    pick [0, 1, 7, 8, 9, ← below 20, ← below 70, ← below 70, ← below 300]
  let input ← bytes sizes.sum
  let ends := (List.range sizes.length).map fun i => (sizes.take (i + 1)).sum
  let pieces := (sizes.zip ends).map fun (size, last) => s!"{size} {(crc32 (input.take last)).toNat}"
  return s!"{hex input} {sizes.length} {" ".intercalate pieces}"

/-- The lengths of a complete code with `count` words, in the order that they come up: it takes a word
and puts two in its place, which are one bit longer. -/
def split (longest count : Nat) : StateM UInt64 (List Nat) := do
  let mut words := [0]
  for _ in List.range (4 * count) do
    if words.length < count then
      -- Often the newest word, so that long ones come up.
      let i ← if (← below 3) = 0 then pure 0 else below words.length
      let n := words.getD i 0
      if n < longest then words := (n + 1) :: (n + 1) :: words.eraseIdx i
  return words

/-- Code lengths for `size` symbols, of which about `count` have a word. Symbol `always` does. -/
def codeLengths (longest size count always : Nat) : StateM UInt64 (List Nat) := do
  let mut out := List.replicate size 0
  let mut free := (List.range size).erase always
  let mut next := always
  for n in ← split longest count do
    out := out.set next n
    next := free.getD (← below free.length) 0
    free := free.erase next
  return out

/-- Lengths as they are, or with one of them changed. -/
def spoiled (lengths : List Nat) : StateM UInt64 (List Nat) := do
  if (← below 6) = 0 then return lengths.set (← below lengths.length) (← below 16)
  else return lengths

/-- What `Code.read` says of the 15 lowest bits of a number, as an entry of the tables does. -/
def entryOf (code : Code) (bits : UInt64) : Nat :=
  let bits := (List.range 15).map bits.toNat.testBit
  match code.read bits with
  | .ok (symbol, rest) => 16 * symbol + (15 - rest.length)
  | .error _ => 0

/-- A pseudorandom number that often starts with a word of the code. -/
def startOf (code : Code) : StateM UInt64 UInt64 := do
  let r ← modifyGet next
  match code[← below (code.length + 1)]? with
  | none => return r
  | some (word, _) => return (r <<< word.length.toUInt64) ||| UInt64.ofNat (numberOf word)

/-- One case for code tables. -/
def codeCase : StateM UInt64 String := do
  let (literals, distances) ← if (← below 4) = 0 then
      pure (← codeLengths 7 19 (2 + (← below 18)) (← below 19), [])
    else
      let size := 257 + (← below 32)
      let count ← pick [2, 3, 2 + (← below 40), 2 + (← below 255), 256]
      let size' := 1 + (← below 32)
      let code ← match ← below 6 with
        | 0 => pure (.replicate size' 0)
        | 1 => pure ((List.replicate size' 0).set (← below size') 1)
        | _ => codeLengths 15 size' (min size' (2 + (← below 31))) 0
      pure (← codeLengths 15 size count 256, code)
  let literals ← spoiled literals
  let distances ← if distances.isEmpty then pure [] else spoiled distances
  let good := if distances.isEmpty then decide (Complete literals)
    else match codesOf literals distances with
      | .ok _ => true
      | .error _ => false
  let (first, second) := (codeOf literals, codeOf distances)
  let mut reads := []
  if good then
    for i in List.range 16 do
      let bits ← startOf (if i % 2 = 0 || second.isEmpty then first else second)
      reads := s!"{bits} {entryOf first bits} {entryOf second bits}" :: reads
  let bytes := fun (l : List Nat) => hex (l.map Nat.toUInt8)
  return s!"{bytes literals} {bytes distances} {if good then 1 else 0} {reads.length} \
    {" ".intercalate reads}"

/-- Prints some cases. -/
def printAll (count : Nat) (one : StateM UInt64 String) : IO Unit := do
  IO.println count
  let mut seed : UInt64 := 20261224
  for _ in List.range count do
    let (line, next) := one.run seed
    IO.println line
    seed := next

/-- Prints the cases for the core that is named. -/
def main : List String → IO UInt32
  | ["stored"] => do printAll 4000 one; return 0
  | ["crc32"] => do printAll 2000 checksums; return 0
  | ["codes"] => do printAll 300 codeCase; return 0
  | _ => do IO.eprintln "name a core: stored, crc32 or codes"; return 1
