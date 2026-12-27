-- SPDX-License-Identifier: MIT
import LeanGz.Codes.Spec
import LeanGz.Copy.Spec

/-!
# DEFLATE

RFC 1951, section 3.2. `inflate` says, for every input and every capacity, which bytes
come out and how decoding ends. `docs/FORMAT.md` lists the choices the RFC leaves open.
-/

namespace LeanGz

/-! ## The codes of a block -/

/-- The two codes of a compressed block. -/
structure Codes where
  /-- For literals, the end of the block, and lengths. -/
  literals : Code
  /-- For distances. -/
  distances : Code

/-- The fixed codes (section 3.2.6). -/
noncomputable def fixedCodes : Codes where
  literals := codeOf (.replicate 144 8 ++ .replicate 112 9 ++ .replicate 24 7 ++ .replicate 8 8)
  distances := codeOf (.replicate 32 5)

/-- The order in which the lengths of the code length code are sent. -/
noncomputable def lengthOrder : List Nat := [16, 17, 18, 0, 8, 7, 9, 6, 10, 5, 11, 4, 12, 3, 13, 2, 14, 1, 15]

/-- Reads `n` numbers of three bits. -/
noncomputable def takeThrees : Nat → Bits → Except Refusal (List Nat × Bits)
  | 0, bits => .ok ([], bits)
  | n + 1, bits => do
    let (first, bits) ← takeNumber 3 bits
    let (others, bits) ← takeThrees n bits
    return (first :: others, bits)

/-- Reads the rest of `total` code lengths, after those in `done`. A repeat may run from
the first alphabet into the second, but not past the end. -/
noncomputable def readLengths (code : Code) (total : Nat) (done : List Nat) (bits : Bits) :
    Except Refusal (List Nat × Bits) :=
  if done.length = total then .ok (done, bits)
  else match _h : code.read bits with
    | .error why => .error why
    | .ok (symbol, rest) =>
      if symbol < 16 then readLengths code total (done ++ [symbol]) rest
      else
        let (width, least) :=
          if symbol = 16 then (2, 3) else if symbol = 17 then (3, 3) else (7, 11)
        match _h' : takeNumber width rest with
        | .error why => .error why
        | .ok (extra, rest') =>
          match if symbol = 16 then done.getLast? else some 0 with
          | none => .error .badCodeLengths
          | some length =>
            if total < done.length + least + extra then .error .badCodeLengths
            else readLengths code total (done ++ .replicate (least + extra) length) rest'
termination_by bits.length
decreasing_by
  · exact Code.read_shorter _h
  · have := Code.read_shorter _h; have := takeNumber_shorter _h'; omega

/-- How many lengths a dynamic block sends: for literals and lengths, for distances, and
for the length code. More than 286 of the first is refused. -/
noncomputable def readCounts (bits : Bits) : Except Refusal ((Nat × Nat × Nat) × Bits) := do
  let (literals, bits) ← takeNumber 5 bits
  let (distances, bits) ← takeNumber 5 bits
  let (lengths, bits) ← takeNumber 4 bits
  if literals + 257 ≤ 286 then .ok ((literals + 257, distances + 1, lengths + 4), bits)
  else .error .badCodeLengths

/-- The code in which the lengths of the other two are written, from the first `n` of its
own lengths in the order they are sent. It must be complete. -/
noncomputable def readLengthCode (n : Nat) (bits : Bits) : Except Refusal (Code × Bits) := do
  let (sent, bits) ← takeThrees n bits
  let lengths := (List.range 19).map fun s => sent.getD (lengthOrder.idxOf s) 0
  if Complete lengths then .ok (codeOf lengths, bits) else .error .badCodeLengths

/-- The codes that some lengths give, if they are acceptable: there is a word for the end
of the block, the first code is complete, and the second is complete or one of the two
exceptions. -/
noncomputable def codesOf (literals distances : List Nat) : Except Refusal Codes :=
  if literals.getD 256 0 ≠ 0 ∧ Complete literals ∧
      (Complete distances ∨ FewDistances distances) then
    .ok ⟨codeOf literals, codeOf distances⟩
  else .error .badCodeLengths

/-- Reads the codes of a dynamic block (section 3.2.7). -/
noncomputable def readCodes (bits : Bits) : Except Refusal (Codes × Bits) := do
  let ((literals, distances, lengths), bits) ← readCounts bits
  let (lengthCode, bits) ← readLengthCode lengths bits
  let (all, bits) ← readLengths lengthCode (literals + distances) [] bits
  let codes ← codesOf (all.take literals) (all.drop literals)
  return (codes, bits)

theorem takeThrees_shorter {n : Nat} {l : List Nat} {bits rest : Bits}
    (h : takeThrees n bits = .ok (l, rest)) : rest.length ≤ bits.length := by
  induction n generalizing l bits with
  | zero => cases h; exact Nat.le_refl _
  | succ n ih =>
    simp only [takeThrees, bind, Except.bind] at h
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

theorem readLengths_shorter {code : Code} {total : Nat} {done l : List Nat} {bits rest : Bits}
    (h : readLengths code total done bits = .ok (l, rest)) : rest.length ≤ bits.length := by
  fun_induction readLengths code total done bits with
  | case1 => cases h; exact Nat.le_refl _
  | case3 done bits _ symbol rest' hr _ ih =>
    have := ih h; have := Code.read_shorter hr; omega
  | case7 =>
    rename_i hr _ _ _ _ _ _ hn _ _ _ ih
    have := ih h; have := Code.read_shorter hr; have := takeNumber_shorter hn; omega
  | _ => cases h

theorem readCounts_shorter {n : Nat × Nat × Nat} {bits rest : Bits}
    (h : readCounts bits = .ok (n, rest)) : rest.length ≤ bits.length := by
  simp only [readCounts, bind, Except.bind] at h
  split at h
  · cases h
  · next u hu =>
    split at h
    · cases h
    · next v hv =>
      split at h
      · cases h
      · next w hw =>
        split at h
        · cases h
          have := takeNumber_shorter (rest := u.2) hu
          have := takeNumber_shorter (rest := v.2) hv
          have := takeNumber_shorter (rest := w.2) hw
          omega
        · cases h

theorem readLengthCode_shorter {n : Nat} {code : Code} {bits rest : Bits}
    (h : readLengthCode n bits = .ok (code, rest)) : rest.length ≤ bits.length := by
  simp only [readLengthCode, bind, Except.bind] at h
  split at h
  · cases h
  · next u hu => split at h <;> cases h; exact takeThrees_shorter (rest := u.2) hu

theorem readCodes_shorter {codes : Codes} {bits rest : Bits}
    (h : readCodes bits = .ok (codes, rest)) : rest.length ≤ bits.length := by
  simp only [readCodes, bind, Except.bind] at h
  split at h
  · cases h
  · next u hu =>
    split at h
    · cases h
    · next v hv =>
      split at h
      · cases h
      · next w hw =>
        split at h
        · cases h
        · cases h
          have := readCounts_shorter (rest := u.2) hu
          have := readLengthCode_shorter (rest := v.2) hv
          have := readLengths_shorter (rest := w.2) hw
          omega

/-! ## Symbols and matches -/

/-- For each symbol from 257 to 285, the shortest length and how many extra bits. -/
noncomputable def lengthTable : List (Nat × Nat) :=
  [(3, 0), (4, 0), (5, 0), (6, 0), (7, 0), (8, 0), (9, 0), (10, 0), (11, 1), (13, 1), (15, 1),
   (17, 1), (19, 2), (23, 2), (27, 2), (31, 2), (35, 3), (43, 3), (51, 3), (59, 3), (67, 4),
   (83, 4), (99, 4), (115, 4), (131, 5), (163, 5), (195, 5), (227, 5), (258, 0)]

/-- For each symbol from 0 to 29, the shortest distance and how many extra bits. -/
noncomputable def distanceTable : List (Nat × Nat) :=
  [(1, 0), (2, 0), (3, 0), (4, 0), (5, 1), (7, 1), (9, 2), (13, 2), (17, 3), (25, 3), (33, 4),
   (49, 4), (65, 5), (97, 5), (129, 6), (193, 6), (257, 7), (385, 7), (513, 8), (769, 8),
   (1025, 9), (1537, 9), (2049, 10), (3073, 10), (4097, 11), (6145, 11), (8193, 12),
   (12289, 12), (16385, 13), (24577, 13)]

/-- The number that entry `i` of a table stands for, with its extra bits. -/
noncomputable def readEntry (table : List (Nat × Nat)) (i : Nat) (bits : Bits) : Except Refusal (Nat × Bits) :=
  match table[i]? with
  | none => .error .badSymbol
  | some (least, width) => do
    let (extra, bits) ← takeNumber width bits
    return (least + extra, bits)

/-- The length that a symbol from 257 on stands for, with its extra bits. -/
noncomputable def readLength (symbol : Nat) (bits : Bits) : Except Refusal (Nat × Bits) :=
  readEntry lengthTable (symbol - 257) bits

/-- What a compressed block is made of. -/
inductive Item where
  /-- One byte. -/
  | literal (byte : UInt8)
  /-- `length` bytes, each a copy of the one `distance` before it. -/
  | copy (length distance : Nat)
  /-- The end of the block. -/
  | finish
  deriving DecidableEq, Repr

/-- Reads the rest of a match, after the symbol of its length. -/
noncomputable def readCopy (distances : Code) (symbol : Nat) (bits : Bits) : Except Refusal (Item × Bits) := do
  let (length, bits) ← readLength symbol bits
  let (symbol, bits) ← distances.read bits
  let (distance, bits) ← readEntry distanceTable symbol bits
  return (.copy length distance, bits)

/-- Reads one item. -/
noncomputable def readItem (codes : Codes) (bits : Bits) : Except Refusal (Item × Bits) :=
  match codes.literals.read bits with
  | .error why => .error why
  | .ok (symbol, bits) =>
    if symbol < 256 then .ok (.literal (UInt8.ofNat symbol), bits)
    else if symbol = 256 then .ok (.finish, bits)
    else readCopy codes.distances symbol bits

theorem readEntry_shorter {table : List (Nat × Nat)} {i n : Nat} {bits rest : Bits}
    (h : readEntry table i bits = .ok (n, rest)) : rest.length ≤ bits.length := by
  unfold readEntry at h
  split at h
  · cases h
  · simp only [bind, Except.bind] at h
    split at h
    · cases h
    · next v hv => cases h; have := takeNumber_shorter (rest := v.2) hv; omega

theorem readCopy_shorter {code : Code} {symbol : Nat} {item : Item} {bits rest : Bits}
    (h : readCopy code symbol bits = .ok (item, rest)) : rest.length ≤ bits.length := by
  simp only [readCopy, bind, Except.bind] at h
  split at h
  · cases h
  · next u hu =>
    split at h
    · cases h
    · next v hv =>
      split at h
      · cases h
      · next w hw =>
        cases h
        have := readEntry_shorter (rest := u.2) hu
        have := Code.read_shorter (rest := v.2) hv
        have := readEntry_shorter (rest := w.2) hw
        omega

theorem readItem_shorter {codes : Codes} {item : Item} {bits rest : Bits}
    (h : readItem codes bits = .ok (item, rest)) : rest.length < bits.length := by
  unfold readItem at h
  split at h
  · cases h
  · next hr =>
    have := Code.read_shorter hr
    split at h
    · cases h; assumption
    · split at h
      · cases h; assumption
      · have := readCopy_shorter h; omega

/-! ## Blocks

Each function takes the bytes so far and returns them with those it adds, whether or not
it is refused. A match, or a stored block, that does not fit adds nothing. -/

/-- The items of a compressed block, up to its end. -/
noncomputable def readItems (codes : Codes) (capacity : Nat) (bits : Bits) (out : Array UInt8) :
    Array UInt8 × Except Refusal Bits :=
  match _h : readItem codes bits with
  | .error why => (out, .error why)
  | .ok (.finish, rest) => (out, .ok rest)
  | .ok (.literal byte, rest) =>
    if capacity < out.size + 1 then (out, .error .outputFull)
    else readItems codes capacity rest (out.push byte)
  | .ok (.copy length distance, rest) =>
    if out.size < distance then (out, .error .distanceTooFar)
    else if capacity < out.size + length then (out, .error .outputFull)
    else readItems codes capacity rest (copyMatch out distance length)
termination_by bits.length
decreasing_by all_goals exact readItem_shorter _h

/-- What a stored block holds, after its three header bits (section 3.2.4). -/
noncomputable def takeStored (bits : Bits) : Except Refusal (List UInt8 × Bits) := do
  let (length, bits) ← takeNumber 16 (align bits)
  let (complement, bits) ← takeNumber 16 bits
  if length + complement ≠ 0xffff then throw .badStoredLength
  takeBytes length bits

/-- One block of a type, after its three header bits. -/
noncomputable def readBlock (type capacity : Nat) (bits : Bits) (out : Array UInt8) :
    Array UInt8 × Except Refusal Bits :=
  match type with
  | 0 => match takeStored bits with
    | .error why => (out, .error why)
    | .ok (bytes, bits) =>
      if capacity < out.size + bytes.length then (out, .error .outputFull)
      else (out ++ bytes.toArray, .ok bits)
  | 1 => readItems fixedCodes capacity bits out
  | 2 => match readCodes bits with
    | .error why => (out, .error why)
    | .ok (codes, bits) => readItems codes capacity bits out
  | _ => (out, .error .badBlockType)

theorem readItems_shorter {codes : Codes} {capacity : Nat} {bits rest : Bits}
    {out out' : Array UInt8} (h : readItems codes capacity bits out = (out', .ok rest)) :
    rest.length ≤ bits.length := by
  fun_induction readItems codes capacity bits out with
  | case1 => cases h
  | case2 bits out rest' hr => cases h; exact Nat.le_of_lt (readItem_shorter hr)
  | case3 | case5 | case6 => cases h
  | case4 bits out byte rest' hr _ ih | case7 bits out length distance rest' hr _ _ ih =>
    have := ih h; have := readItem_shorter hr; omega

theorem takeStored_shorter {bytes : List UInt8} {bits rest : Bits}
    (h : takeStored bits = .ok (bytes, rest)) : rest.length ≤ bits.length := by
  simp only [takeStored, bind, Except.bind] at h
  split at h
  · cases h
  · next u hu =>
    split at h
    · cases h
    · next v hv =>
      split at h
      · cases h
      · have := takeNumber_shorter (rest := u.2) hu
        have := takeNumber_shorter (rest := v.2) hv
        have := takeBytes_shorter h
        have := align_length bits
        omega

theorem readBlock_shorter {type capacity : Nat} {bits rest : Bits} {out out' : Array UInt8}
    (h : readBlock type capacity bits out = (out', .ok rest)) : rest.length ≤ bits.length := by
  unfold readBlock at h
  split at h
  · split at h
    · cases h
    · next hs => split at h <;> cases h; exact takeStored_shorter hs
  · exact readItems_shorter h
  · split at h
    · cases h
    · next hc => exact Nat.le_trans (readItems_shorter h) (readCodes_shorter hc)
  · cases h

/-- Blocks, up to and including the one marked as the last. -/
noncomputable def readBlocks (capacity : Nat) (bits : Bits) (out : Array UInt8) :
    Array UInt8 × Except Refusal Bits :=
  match _h : takeNumber 3 bits with
  | .error why => (out, .error why)
  | .ok (header, rest) =>
    match _h' : readBlock (header / 2) capacity rest out with
    | (out, .error why) => (out, .error why)
    | (out, .ok rest') =>
      if header % 2 = 1 then (out, .ok rest') else readBlocks capacity rest' out
termination_by bits.length
decreasing_by have := takeNumber_shorter _h; have := readBlock_shorter _h'; omega

/-- **What a DEFLATE stream means.** `input` starts with the stream, and may go on after it.
At most `capacity` bytes come out. The input used is a whole number of bytes: what is left
of the last one is ignored, as zlib does. -/
noncomputable def inflate (capacity : Nat) (input : List UInt8) : Result :=
  let (bytes, ending) := readBlocks capacity (bitsOf input) #[]
  ⟨bytes, ending.map fun rest => input.length - rest.length / 8⟩

/-! ## What is promised -/

/-- The most work the inflate core may do. `planning/PLAN.md` derives the numbers from the
design of the tables. -/
noncomputable def Inflate.budget : Budget := ⟨1024, 4, 8192⟩

/-- **B. Inflate.** What the core for one DEFLATE stream promises. -/
def Inflate.Promise (d : Decoder) : Prop := d.Keeps inflate Inflate.budget

end LeanGz
