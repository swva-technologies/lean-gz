-- SPDX-License-Identifier: MIT
import LeanGz.Spec.Encode

/-!
# What the encoder makes decodes to what it was given
-/

namespace LeanGz

/-! ## Bits and bytes -/

theorem length_bitsOfByte (b : UInt8) : (bitsOfByte b).length = 8 := by simp [bitsOfByte]

theorem bitsOf_cons (b : UInt8) (l : List UInt8) : bitsOf (b :: l) = bitsOfByte b ++ bitsOf l := rfl

theorem bitsOf_append (l l' : List UInt8) : bitsOf (l ++ l') = bitsOf l ++ bitsOf l' := by
  simp [bitsOf]

theorem length_bitsOf (l : List UInt8) : (bitsOf l).length = 8 * l.length := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    rw [bitsOf_cons, List.length_append, length_bitsOfByte, ih, List.length_cons]
    omega

theorem numberOf_append (a b : Bits) :
    numberOf (a ++ b) = numberOf a + 2 ^ a.length * numberOf b := by
  induction a with
  | nil => simp [numberOf]
  | cons x a ih =>
    simp only [List.cons_append, numberOf, ih, List.length_cons, Nat.pow_succ, Nat.mul_add]
    rw [Nat.mul_comm (2 ^ a.length) 2, Nat.mul_assoc]; omega

set_option maxRecDepth 4000 in
theorem numberOf_bitsOfByte (b : UInt8) : numberOf (bitsOfByte b) = b.toNat := by
  have all : ∀ n : Fin 256, numberOf ((List.range 8).map n.val.testBit) = n.val := by decide
  exact all ⟨b.toNat, b.toNat_lt⟩

theorem numberOf_bitsOf (l : List UInt8) : numberOf (bitsOf l) = littleEndian l := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    rw [bitsOf_cons, numberOf_append, numberOf_bitsOfByte, length_bitsOfByte, ih]; rfl

theorem takeNumber_append {n : Nat} (a rest : Bits) (h : a.length = n) :
    takeNumber n (a ++ rest) = .ok (numberOf a, rest) := by
  subst h; simp [takeNumber]

theorem takeBytes_bitsOf (l : List UInt8) (rest : Bits) :
    takeBytes l.length (bitsOf l ++ rest) = .ok (l, rest) := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    simp only [List.length_cons, takeBytes, bitsOf_cons, List.append_assoc, bind, Except.bind,
      takeNumber_append _ _ (length_bitsOfByte b), ih, numberOf_bitsOfByte, pure, Except.pure,
      UInt8.ofNat_toNat]

theorem length_littleBytes (n value : Nat) : (littleBytes n value).length = n := by
  induction n generalizing value with
  | zero => rfl
  | succ n ih => simp [littleBytes, ih]

theorem littleEndian_littleBytes (n value : Nat) :
    littleEndian (littleBytes n value) = value % 256 ^ n := by
  induction n generalizing value with
  | zero => simp [littleBytes, littleEndian, Nat.mod_one]
  | succ n ih =>
    have e : 256 ^ (n + 1) = 256 * 256 ^ n := Nat.pow_succ'
    simp only [littleBytes, littleEndian, ih, UInt8.toNat_ofNat', e]
    exact Nat.mod_mul.symm

/-! ## Stored blocks -/

/-- Reading back one stored block, with `rest` whole bytes after it. -/
theorem takeStored_block (first : Bits) (bytes rest : List UInt8) (hf : first.length < 8)
    (h : bytes.length ≤ 0xffff) :
    takeStored (first ++ bitsOf (littleBytes 2 bytes.length ++
      littleBytes 2 (0xffff - bytes.length) ++ bytes ++ rest)) = .ok (bytes, bitsOf rest) := by
  have aligned : ∀ l : List UInt8, align (first ++ bitsOf l) = bitsOf l := by
    intro l
    have : (first ++ bitsOf l).length % 8 = first.length := by
      rw [List.length_append, length_bitsOf]; omega
    rw [align, this, List.drop_left]
  have two : ∀ v, (bitsOf (littleBytes 2 v)).length = 16 := by
    intro v; rw [length_bitsOf, length_littleBytes]
  have value : ∀ v, v ≤ 0xffff → numberOf (bitsOf (littleBytes 2 v)) = v := by
    intro v hv; rw [numberOf_bitsOf, littleEndian_littleBytes]; exact Nat.mod_eq_of_lt (by omega)
  have sum : bytes.length + (0xffff - bytes.length) = 0xffff := by omega
  unfold takeStored
  rw [aligned]
  simp only [bitsOf_append, List.append_assoc, bind, Except.bind, pure, Except.pure,
    takeNumber_append _ _ (two _), value _ h, value _ (Nat.sub_le _ _), sum, ne_eq, not_true,
    if_false, takeBytes_bitsOf]

/-- One stored block at the front of the input. -/
theorem readBlocks_stored (capacity : Nat) (last : Bool) (bytes rest : List UInt8)
    (out : Array UInt8) (h : bytes.length ≤ 0xffff) (hc : out.size + bytes.length ≤ capacity) :
    readBlocks capacity (bitsOf (storedBlock last bytes ++ rest)) out =
      if last then (out ++ bytes.toArray, .ok (bitsOf rest))
      else readBlocks capacity (bitsOf rest) (out ++ bytes.toArray) := by
  have head : bitsOfByte (UInt8.ofNat last.toNat) =
      [last, false, false] ++ [false, false, false, false, false] := by
    cases last <;> decide
  have number : takeNumber 3 (bitsOf (storedBlock last bytes ++ rest)) =
      .ok (last.toNat, [false, false, false, false, false] ++ bitsOf (littleBytes 2 bytes.length ++
        littleBytes 2 (0xffff - bytes.length) ++ bytes ++ rest)) := by
    rw [storedBlock, List.cons_append, bitsOf_cons, head, List.append_assoc,
      takeNumber_append (n := 3) _ _ rfl]
    cases last <;> rfl
  have block : readBlock (last.toNat / 2) capacity ([false, false, false, false, false] ++
      bitsOf (littleBytes 2 bytes.length ++ littleBytes 2 (0xffff - bytes.length) ++ bytes ++
        rest)) out = (out ++ bytes.toArray, .ok (bitsOf rest)) := by
    have : last.toNat / 2 = 0 := by cases last <;> rfl
    rw [this, readBlock, takeStored_block _ _ _ (by decide) h]
    exact if_neg (by omega)
  rw [readBlocks]
  split
  · next e => rw [number] at e; cases e
  · next e =>
    rw [number] at e; cases e
    split
    · next e => rw [block] at e; cases e
    · next e => rw [block] at e; cases e; cases last <;> rfl

theorem readBlocks_deflateStored (capacity : Nat) (bytes rest : List UInt8) (out : Array UInt8)
    (hc : out.size + bytes.length ≤ capacity) :
    readBlocks capacity (bitsOf (deflateStored bytes ++ rest)) out =
      (out ++ bytes.toArray, .ok (bitsOf rest)) := by
  fun_induction deflateStored bytes generalizing out with
  | case1 bytes h => rw [readBlocks_stored _ _ _ _ _ h hc]; rfl
  | case2 bytes h ih =>
    have ht : (bytes.take 0xffff).length = 0xffff := by rw [List.length_take]; omega
    rw [List.append_assoc, readBlocks_stored _ _ _ _ _ (by omega) (by omega)]
    simp only [Bool.false_eq_true, if_false]
    rw [ih _ (by simp only [Array.size_append, List.size_toArray, ht, List.length_drop]; omega),
      Array.append_assoc, List.append_toArray (bytes.take _), List.take_append_drop]

/-- Inflate undoes `deflateStored`. -/
theorem inflate_deflateStored (bytes rest : List UInt8) (capacity : Nat)
    (h : bytes.length ≤ capacity) :
    inflate capacity (deflateStored bytes ++ rest) =
      ⟨bytes.toArray, .ok (deflateStored bytes).length⟩ := by
  simp only [inflate, readBlocks_deflateStored capacity bytes rest #[] (by simpa using h),
    Array.empty_append, Except.map, length_bitsOf, List.length_append]
  congr 2; omega

/-! ## A gzip member -/

/-- `gunzip` undoes `gzipStored`. -/
theorem gunzip_gzipStored (bytes rest : List UInt8) (capacity : Nat)
    (h : bytes.length ≤ capacity) :
    gunzip capacity (gzipStored bytes ++ rest) =
      ⟨bytes.toArray, .ok (gzipStored bytes).length⟩ := by
  generalize hc : littleBytes 4 (crc32 bytes).toNat = checksum
  generalize hl : littleBytes 4 bytes.length = length
  have lc : checksum.length = 4 := by rw [← hc, length_littleBytes]
  have ll : length.length = 4 := by rw [← hl, length_littleBytes]
  have input : gzipStored bytes ++ rest = [0x1f, 0x8b, 8, 0, 0, 0, 0, 0, 0, 255] ++
      (deflateStored bytes ++ (checksum ++ (length ++ rest))) := by
    simp only [gzipStored, hc, hl, List.append_assoc]
  have header : headerLength (gzipStored bytes ++ rest) = .ok 10 := by
    rw [input]
    generalize deflateStored bytes ++ (checksum ++ (length ++ rest)) = l
    simp [headerLength, skipExtra, skipText, skipChecksum, bind, Except.bind, pure, Except.pure]
  have trailer : checkTrailer bytes (checksum ++ (length ++ rest)) = .ok () := by
    have h4 : ((checksum ++ (length ++ rest)).drop 4).take 4 = length := by
      rw [← lc, List.drop_left, lc, ← ll, List.take_left]
    have h0 : (checksum ++ (length ++ rest)).take 4 = checksum := by rw [← lc, List.take_left]
    rw [checkTrailer, if_neg (by simp only [List.length_append]; omega), h4, h0,
      if_neg, if_neg]
    · rw [← hl, littleEndian_littleBytes]; exact fun e => e rfl
    · rw [← hc, littleEndian_littleBytes]
      exact fun e => e (Nat.mod_eq_of_lt (crc32 bytes).toNat_lt)
  have total : (gzipStored bytes).length = 10 + (deflateStored bytes).length + 8 := by
    simp only [gzipStored, hc, hl, List.length_append, lc, ll, List.length_cons, List.length_nil]
  have skip : ∀ n l, ([0x1f, 0x8b, 8, 0, 0, 0, 0, 0, 0, 255] ++ l : List UInt8).drop (10 + n) =
      l.drop n := by
    intro n l; rw [← List.drop_drop]; rfl
  have body : (gzipStored bytes ++ rest).drop 10 =
      deflateStored bytes ++ (checksum ++ (length ++ rest)) := by rw [input]; exact skip 0 _
  have tail : (gzipStored bytes ++ rest).drop (10 + (deflateStored bytes).length) =
      checksum ++ (length ++ rest) := by rw [input, skip, List.drop_left]
  rw [gunzip, header]
  simp only [body, inflate_deflateStored _ _ _ h, bind, Except.bind, tail, trailer, pure,
    Except.pure, total]

end LeanGz
