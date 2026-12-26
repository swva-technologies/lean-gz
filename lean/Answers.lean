-- SPDX-License-Identifier: MIT
import LeanGzAudit.Specifications

/-!
# The specification's answers

Reads one question on each line of its input and prints one answer for each. A question is
`inflate`, `gunzip` or `crc32`, a capacity, and the input in hexadecimal, or `-` for none. An
answer is `ok`, the input used, and the bytes in hexadecimal; or `refused` and why; or a
checksum. `scripts/compare_zlib.py` asks the questions.
-/

open LeanGz

/-- The bytes that a line of hexadecimal digits names, or `none` if it is not one. -/
def ofHex (s : String) : Option (List UInt8) :=
  if s = "-" then some [] else go s.toList
where
  /-- The value of a digit. -/
  digit (c : Char) : Option Nat := "0123456789abcdef".toList.idxOf? c
  /-- The bytes that some digits name. -/
  go : List Char → Option (List UInt8)
    | [] => some []
    | a :: b :: rest => do return UInt8.ofNat (16 * (← digit a) + (← digit b)) :: (← go rest)
    | _ => none

/-- Bytes in hexadecimal. -/
def toHex (bytes : Array UInt8) : String :=
  let digit n := "0123456789abcdef".toList.getD n '0'
  if bytes.isEmpty then "-"
  else bytes.foldl (fun s b => (s.push (digit (b.toNat / 16))).push (digit (b.toNat % 16))) ""

/-- How a result is printed. -/
def printed (r : Result) : String := match r.ending with
  | .ok used => s!"ok {used} {toHex r.bytes}"
  | .error why => s!"refused {(repr why).pretty.splitOn "." |>.getLastD ""}"

/-- The answer to one question. -/
def answer (line : String) : Option String := do
  let [what, capacity, hex] := (line.trimAscii.toString.splitOn " ") | none
  let input ← ofHex hex
  let capacity ← capacity.toNat?
  match what with
  | "inflate" => return printed (inflate capacity input)
  | "gunzip" => return printed (gunzip capacity input)
  | "crc32" => return s!"{(crc32 input).toNat}"
  | _ => none

/-- Answers every line, and stops at one it cannot read. -/
partial def main : IO UInt32 := do
  let line ← (← IO.getStdin).getLine
  if line.isEmpty then return 0
  match answer line with
  | none => IO.eprintln "not a question"; return 1
  | some a => IO.println a; main
