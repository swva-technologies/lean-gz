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
  | _ => do IO.eprintln "name a core: stored or crc32"; return 1
