-- SPDX-License-Identifier: MIT
import LeanGzAudit.Specifications

/-!
Prints what the specification answers for inputs made from a fixed seed, for the core that its
argument names. The first word is how many cases follow. Bytes are in hexadecimal and
numbers in decimal.

* `inflate`, for `src/replay.rs`: DEFLATE streams of every kind of block, and corrupted ones. A case is
  the input, the capacity, the bytes that come out, how many calls there are, and for each its
  limit and its answer.
* `gzip`, for `src/replay.rs` too: the same for gzip members with every optional field of the header,
  and corrupted ones.
* `mutated`, with `inflate` or `gzip` and the name of a file: the same for the streams or members that
  it holds, one on each line, after pseudorandom changes. `scripts/inputs.py` makes them of real files.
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

/-- The bits of a number, lowest first. -/
def numberBits (n value : Nat) : Bits := (List.range n).map value.testBit

/-- Whole bytes of some bits, with zeros after the last. -/
partial def packed (bits : Bits) : List UInt8 :=
  if bits.isEmpty then [] else UInt8.ofNat (numberOf (bits.take 8)) :: packed (bits.drop 8)

/-- A length or a distance as the place of its symbol in a table, and its extra bits. It is one
that `place` allows. -/
def tableItem (table : List (Nat × Nat)) (place : Nat) : StateM UInt64 (Nat × Bits) := do
  let (_, width) := table.getD place (0, 0)
  return (place, numberBits width (← below (2 ^ width)))

/-- The symbols that have a word, among some. -/
def worded (lengths : List Nat) (first count : Nat) : List Nat :=
  ((List.range count).map (first + ·)).filter (lengths.getD · 0 ≠ 0)

/-- The symbols of a block that these codes can write, up to its end. `out` bytes come before it.
Now and then a distance is too great, or a symbol has no meaning. -/
def symbols (literals distances : List Nat) (count out : Nat) : StateM UInt64 (Bits × Nat) := do
  let bytes := worded literals 0 256
  let matches_ := worded literals 257 (← pick [29, 29, 29, 31])
  let far := worded distances 0 (← pick [30, 30, 30, 32])
  let mut out := out
  let mut bits := []
  for _ in List.range count do
    let near := far.filter fun s => (distanceTable.getD s (0, 0)).1 ≤ out
    let near ← if (← below 100) = 0 then pure far else pure near
    if !matches_.isEmpty && !near.isEmpty && (bytes.isEmpty || (← below 3) ≠ 0) then
      -- Short matches and near ones come up more often.
      let symbol ← pick [matches_.getD 0 0, ← pick matches_, ← pick matches_]
      let (_, extra) ← tableItem lengthTable (symbol - 257)
      let distance ← pick [near.getD 0 0, ← pick near, ← pick near, ← pick near]
      let (_, extra') ← tableItem distanceTable distance
      let extra' := if (distanceTable.getD distance (0, 0)).1 + numberOf extra' ≤ out ||
        (← below 50) = 0 then extra' else extra'.map fun _ => false
      bits := bits ++ wordOf literals symbol ++ extra ++ wordOf distances distance ++ extra'
      out := out + (lengthTable.getD (symbol - 257) (0, 0)).1 + numberOf extra
    else if !bytes.isEmpty then
      bits := bits ++ wordOf literals (← pick bytes)
      out := out + 1
  return (bits ++ wordOf literals 256, out)

/-- The code lengths of a dynamic block as they are sent: as they are, or with repeats. -/
partial def sentLengths (code : List Nat) (all : List Nat) (k : Nat) : StateM UInt64 Bits := do
  let some length := all[k]? | return []
  let run := ((all.drop k).takeWhile (· = length)).length
  let has := fun s => code.getD s 0 ≠ 0
  let previous := k ≠ 0 && all.getD (k - 1) 0 = length
  let choose ← below 8
  if length = 0 && 11 ≤ run && has 18 && choose ≠ 0 then
    let times := min run 138
    return wordOf code 18 ++ numberBits 7 (times - 11) ++ (← sentLengths code all (k + times))
  else if length = 0 && 3 ≤ run && has 17 && choose ≠ 0 then
    let times := min run 10
    return wordOf code 17 ++ numberBits 3 (times - 3) ++ (← sentLengths code all (k + times))
  else if previous && 3 ≤ run && has 16 && choose ≠ 0 then
    let times := min run 6
    return wordOf code 16 ++ numberBits 2 (times - 3) ++ (← sentLengths code all (k + times))
  else return wordOf code length ++ (← sentLengths code all (k + 1))

/-- A dynamic block after its three header bits. `out` bytes come before it. -/
def dynamicBlock (out : Nat) : StateM UInt64 (Bits × Nat) := do
  let size := 257 + (← below 30)
  let count ← pick [2, 3, 2 + (← below 40), 2 + (← below 255), 256]
  let literals ← codeLengths 15 size count 256
  let size' := 1 + (← below 32)
  let distances ← match ← below 6 with
    | 0 => pure (.replicate size' 0)
    | 1 => pure ((List.replicate size' 0).set (← below size') 1)
    | _ => codeLengths 15 size' (min size' (2 + (← below 31))) 0
  let literals ← if (← below 30) = 0 then spoiled literals else pure literals
  let all := literals ++ distances
  -- A complete code for the lengths in use, and for the repeats: all words of 4 or 5 bits.
  let code := (List.range 19).map fun s => if s < 13 then 4 else 5
  let sent := (List.range 19).map fun k => code.getD (lengthOrder.getD k 0) 0
  let header := numberBits 5 (size - 257) ++ numberBits 5 (size' - 1) ++ numberBits 4 15 ++
    sent.flatMap (numberBits 3)
  let (body, out) ← symbols literals distances (← below 40) out
  return (header ++ (← sentLengths code all 0) ++ body, out)

/-- A stream of blocks of every kind. The bits that mean nothing are pseudorandom. -/
def stream : StateM UInt64 (List UInt8) := do
  let count := 1 + (← below 4)
  let kinds ← pick [0, 1, 2, 3, 3, 3, 3]
  let mut bits : Bits := []
  let mut out := 0
  for i in List.range count do
    let last := decide (i + 1 = count)
    let kind ← if kinds = 3 then below 3 else pure kinds
    let start := bits ++ last :: numberBits 2 kind
    match kind with
    | 0 =>
      let size ← pick [0, 1, 7, 8, 9, ← below 40, ← below 40, ← below 300]
      let skip := (8 - start.length % 8) % 8
      bits := start ++ numberBits skip (← below 256) ++ bitsOf (storedBlock last (← bytes size)).tail
      out := out + size
    | 1 =>
      let literals := List.replicate 144 8 ++ .replicate 112 9 ++ .replicate 24 7 ++ .replicate 8 8
      let (body, next) ← symbols literals (.replicate 32 5) (← below 40) out
      bits := start ++ body
      out := next
    | _ =>
      let (body, next) ← dynamicBlock out
      bits := start ++ body
      out := next
  let skip := (8 - bits.length % 8) % 8
  return packed (bits ++ numberBits skip (← below 256)) ++ (← bytes (← pick [0, 0, 1, ← below 20]))

/-- An input: as it was made, or cut short, or with a few bits changed. -/
def input : StateM UInt64 (List UInt8) := do
  let whole ← stream
  let change := fun (at_ : Nat) (l : List UInt8) => do
    return l.set at_ ((l.getD at_ 0) ^^^ (1 <<< UInt8.ofNat (← below 8)))
  match ← below 8 with
  | 0 | 1 | 2 | 3 => return whole
  | 4 => return whole.take (← below (whole.length + 1))
  | 5 => change (← below whole.length) whole
  | 6 => change (← below (min 12 whole.length)) whole
  | _ => bytes (← below 40)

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
  | .refused .badCodeLengths => "2 codes"
  | .refused .badSymbol => "2 symbol"
  | .refused .distanceTooFar => "2 distance"
  | .refused .badHeader => "2 header"
  | .refused .wrongChecksum => "2 checksum"
  | .refused .wrongLength => "2 size"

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

/-- One case for a decoder. -/
def one (decode : Nat → List UInt8 → Result) (input : StateM UInt64 (List UInt8)) :
    StateM UInt64 String := do
  let input ← input
  let free := (decode 4096 input).bytes.size
  let capacity ← match ← below 4 with
    | 0 => below (free + 1)
    | 1 => pure free
    | _ => return ← finish decode input (free + (← below 20))
  finish decode input capacity
where
  /-- The case, once its capacity is known. -/
  finish (decode : Nat → List UInt8 → Result) (input : List UInt8) (capacity : Nat) :
      StateM UInt64 String := do
    let r := decode capacity input
    let calls ← calls r (← below 3) 100 0
    return s!"{hex input} {capacity} {hex r.bytes.toList} {calls.length} {" ".intercalate calls}"

/-- A text of the header: some bytes that are not zero, and the zero that ends it. -/
def headerText : StateM UInt64 (List UInt8) := do
  let size ← pick [0, 1, ← below 20]
  return (← bytes size).map (fun b => if b = 0 then 1 else b) ++ [0]

/-- The header of a gzip member, with some of its optional fields. Its time, its other remarks and the
flag for text are pseudorandom, since they mean nothing here. -/
def gzipHeader : StateM UInt64 (List UInt8) := do
  let flags ← below 32
  let mut header := [0x1f, 0x8b, 8, flags.toUInt8] ++ (← bytes 6)
  if flags.testBit 2 then
    let size ← pick [0, 1, ← below 20, ← below 400]
    header := header ++ numberBytes 2 size ++ (← bytes size)
  if flags.testBit 3 then header := header ++ (← headerText)
  if flags.testBit 4 then header := header ++ (← headerText)
  if flags.testBit 1 then header := header ++ numberBytes 2 (crc32 header).toNat
  return header
where
  /-- The lowest bytes of a number, lowest first. -/
  numberBytes (count value : Nat) : List UInt8 :=
    (List.range count).map fun i => UInt8.ofNat (value / 256 ^ i)

/-- A gzip member: whole, with bytes after it, or with one thing wrong in some part of it. -/
def member : StateM UInt64 (List UInt8) := do
  let header ← gzipHeader
  let body ← stream
  let plain := inflate 4096 body
  let body := match plain.ending with
    | .ok used => body.take used
    | .error _ => body
  let numbers := gzipHeader.numberBytes 4 (crc32 plain.bytes.toList).toNat ++
    gzipHeader.numberBytes 4 plain.bytes.size
  let flip := fun (l : List UInt8) (at_ : Nat) => do
    return l.set at_ ((l.getD at_ 0) ^^^ (1 <<< UInt8.ofNat (← below 8)))
  let whole := header ++ body ++ numbers
  match ← below 14 with
  | 0 => flip whole (← below 4)
  | 1 | 2 => flip whole (← below header.length)
  | 3 => return header ++ body ++ (← flip numbers (← below 4))
  | 4 => return header ++ body ++ (← flip numbers (4 + (← below 4)))
  | 5 => return whole.take (← below header.length)
  | 6 => return whole.take (whole.length - 1 - (← below 10))
  | 7 => return whole.take (← below whole.length)
  | 8 => flip whole (← below whole.length)
  | _ => return whole ++ (← bytes (← pick [0, 0, 1, ← below 20]))

/-- An input with one thing wrong: a bit, a byte, bytes that are missing or come twice, or its end. -/
def mutation (input : List UInt8) : StateM UInt64 (List UInt8) := do
  let at_ ← below (input.length + 1)
  let size ← pick [1, 1, 2, 4, ← below 64]
  match ← below 8 with
  | 0 | 1 | 2 => return input.set at_ ((input.getD at_ 0) ^^^ (1 <<< UInt8.ofNat (← below 8)))
  | 3 => return input.set at_ (← below 256).toUInt8
  | 4 => return input.take at_ ++ input.drop (at_ + size)
  | 5 => return input.take (at_ + size) ++ input.drop at_
  | 6 => return input.take at_
  | _ =>
    -- In the first bytes, where the code lengths are.
    let at_ := at_ % 80
    return input.set at_ ((input.getD at_ 0) ^^^ (1 <<< UInt8.ofNat (← below 8)))

/-- One case for a decoder from a stream of a real file: as it is, or with up to three things wrong. -/
def mutated (decode : Nat → List UInt8 → Result) (streams : Array (List UInt8)) :
    StateM UInt64 String := do
  let mut input := streams.getD (← below streams.size) []
  for _ in List.range (← below 4) do
    input ← mutation input
  one.finish decode input ((decode 8000 input).bytes.size - (← pick [0, 0, 0, 0, 0, 1, ← below 300]))

/-- The bytes that hexadecimal digits name. -/
def unhex : List Char → List UInt8
  | a :: b :: rest =>
    let digit c := ("0123456789abcdef".toList.idxOf? c).getD 0
    UInt8.ofNat (16 * digit a + digit b) :: unhex rest
  | _ => []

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
  | ["inflate"] => do printAll 3000 (one inflate input); return 0
  | ["gzip"] => do printAll 3000 (one gunzip member); return 0
  | ["mutated", core, name] => do
    let decode ← match core with
      | "inflate" => pure inflate
      | "gzip" => pure gunzip
      | _ => IO.eprintln "changed files are for inflate or gzip"; return 1
    let streams := (← IO.FS.lines name).map fun line => unhex line.toList
    printAll 2000 (mutated decode streams)
    return 0
  | ["crc32"] => do printAll 2000 checksums; return 0
  | _ => do IO.eprintln "name a core: inflate, gzip or crc32, or mutated, a core and a file"; return 1
