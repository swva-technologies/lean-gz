-- SPDX-License-Identifier: MIT
import LeanGz.Core.Crc32
import LeanGz.Core.Inflate

/-!
# The gzip decoder

It decodes one gzip member, in one call or in many that each write a bounded number of bytes.

The first call fills the checksum's tables and reads the header. Every call then lends its memory twice.
The DEFLATE decoder gets the input after the header, the output region and the front of the work area, and
decodes up to the call's limit. The CRC-32 core gets the bytes that came out, as its input, and its
tables. After the stream's last byte the trailer is checked.

So a call goes over its new bytes a second time, for their checksum. A caller that sets a limit has them
checked while they are still in the processor's cache.
-/

namespace LeanGz.Core.Gzip

variable {n c : UInt64}

/-! ## The work area

| Words | Hold |
|---|---|
| 0 to 3119 | the work area of the DEFLATE decoder |
| 3120 to 4143 | the tables of the CRC-32 core |
| 4144 | the answer: 0 is done, 1 is more, and from 2 on the refusals. `going` while there is none |
| 4145 | how many bytes of the input are used, at the end |
| 4146 | how many bytes of the output are written |
| 4147 | the first byte after what is read of the header, and in the end after all of it |
| 4148 | the CRC-32 of the bytes that are written |
-/

/-- How many words a call works in. -/
abbrev size : UInt64 := 4152
/-- Where the checksum's tables begin. -/
abbrev tablesBase : UInt64 := 3120
/-- The answer. -/
abbrev statusAt : UInt64 := 4144
/-- The bytes of input used. -/
abbrev usedAt : UInt64 := 4145
/-- The bytes of output written. -/
abbrev writtenAt : UInt64 := 4146
/-- The place in the header, and then its length. -/
abbrev startAt : UInt64 := 4147
/-- The checksum so far. -/
abbrev crcAt : UInt64 := 4148

/-- Keeps an answer, or that there is none yet. -/
@[inline] def answer (m : Mem n c size) (status : UInt64) : Mem n c size :=
  m.setWork statusAt status (by decide)

theorem rest_toNat {i : UInt64} (h : i ≤ n) : i.toNat + (n - i).toNat = n.toNat := by
  have h : i.toNat ≤ n.toNat := h
  rw [UInt64.toNat_sub_of_le n i h]; omega

theorem two_left {i : UInt64} (h : i ≤ n) (h2 : ¬ n - i < 2) : i.toNat + 2 ≤ n.toNat := by
  have e := rest_toNat h
  have h2 : ¬ (n - i).toNat < 2 := h2
  omega

theorem next_toNat {i : UInt64} (h : i.toNat + 2 ≤ n.toNat) : (i + 1).toNat = i.toNat + 1 :=
  toNat_add_of_le (z := n) (by simp only [UInt64.reduceToNat]; omega)

/-! ## The header -/

/-- Loads the two bytes of the input from `i` as a number and goes on with it. -/
@[inline] def withPair {α : Type} (t : @& Input n) (i : UInt64) (m : Mem n c size)
    (h : i.toNat + 2 ≤ n.toNat) (next : UInt64 → Mem n c size → α) : α :=
  m.withByte t i (by omega) fun low m =>
  m.withByte t (i + 1) (by rw [next_toNat h]; omega) fun high m =>
  next (low + (high <<< 8)) m

/-- Goes on at the place in the header, if there is no answer yet. -/
@[inline] def withPlace (m : Mem n c size)
    (next : (i : UInt64) → i ≤ n → Mem n c size → Mem n c size) : Mem n c size :=
  m.withWork statusAt (by decide) fun status m =>
  if status ≠ Inflate.going then m
  else
    m.withWork startAt (by decide) fun i m =>
    if h : i ≤ n then next i h m else answer m 2

/-- Skips the extra field: two bytes of length, then that many. -/
@[noinline] def skipExtra (t : @& Input n) (m : Mem n c size) : Mem n c size :=
  withPlace m fun i h m =>
  if h2 : n - i < 2 then answer m 2
  else
    withPair t i m (two_left h h2) fun length m =>
    if n - i - 2 < length then answer m 2
    else m.setWork startAt (i + 2 + length) (by decide)

/-- Skips a field that ends with a zero byte. -/
@[noinline] def skipText (t : @& Input n) (m : Mem n c size) : Mem n c size :=
  withPlace m fun i h m =>
  loop (fun left i _ _ _ => i.toNat + left.toNat = n.toNat) (n - i) i 0 0 0 m (rest_toNat h)
    (fun left i _ _ _ m h0 h =>
      have e := toNat_pred h0
      m.withByte t i (by omega) fun byte m =>
      if byte = 0 then .stop (m.setWork startAt (i + 1) (by decide))
      else .again (i + 1) 0 0 0 m (by
        rw [toNat_add_of_le (z := n) (by simp only [UInt64.reduceToNat]; omega)]
        simp only [UInt64.reduceToNat]; omega))
    fun _ _ _ _ m _ => answer m 2

/-- Checks the header's own checksum, and skips it. -/
@[noinline] def skipChecksum (t : @& Input n) (m : Mem n c size) : Mem n c size :=
  withPlace m fun i h m =>
  if h2 : n - i < 2 then answer m 2
  else
    m.askInput t 0 i tablesBase 1024 (by simp only [UInt64.reduceToNat]; have := two_left h h2; omega)
      (by decide) (fun t m => Crc32.goOn 0 t m) fun crc m =>
    withPair t i m (two_left h h2) fun sent m =>
    if sent = crc &&& 0xffff then m.setWork startAt (i + 2) (by decide) else answer m 3

/-- Reads the header. It leaves the place after it, or a refusal. -/
@[noinline] def header (t : @& Input n) (m : Mem n c size) : Mem n c size :=
  if h : n < 10 then answer m 2
  else
    m.withWord t 0 (by
      have h : 10 ≤ n.toNat := Nat.le_of_not_lt h
      simp only [UInt64.reduceToNat]; omega) fun first m =>
    let flags := (first >>> 24) &&& 255
    if first &&& 0xffffff ≠ 0x088b1f then answer m 3
    else if 32 ≤ flags then answer m 3
    else
      let m := (answer m Inflate.going).setWork startAt 10 (by decide)
      let m := if flags &&& 4 = 0 then m else skipExtra t m
      let m := if flags &&& 8 = 0 then m else skipText t m
      let m := if flags &&& 16 = 0 then m else skipText t m
      if flags &&& 2 = 0 then m else skipChecksum t m

/-! ## The stream and the trailer -/

/-- Checks the eight bytes from `i` on, after the last block: the CRC-32, and the length modulo
2^32. -/
@[inline] def trailer (t : @& Input n) (i crc written : UInt64) (m : Mem n c size) (h : i ≤ n) :
    Mem n c size :=
  if h8 : n - i < 8 then answer m 2
  else
    m.withWord t i (by
      have e := rest_toNat h
      have h8 : ¬ (n - i).toNat < 8 := h8
      omega) fun sent m =>
    if sent &&& 0xffffffff ≠ crc then answer m 10
    else if sent >>> 32 ≠ written &&& 0xffffffff then answer m 11
    else answer (m.setWork usedAt (i + 8) (by decide)) 0

/-- Adds the bytes from `old` to before `written` to the checksum. Then the answer is that there is more,
if `status` is 1, or it is the trailer's. The stream begins at byte `start` of the input. -/
@[inline] def summed (t : @& Input n) (out : @& Output c) (start status old written : UInt64)
    (m : Mem n c size) (h : start ≤ n) (ho : old ≤ written ∧ written ≤ c) : Mem n c size :=
  m.withWork crcAt (by decide) fun crc m =>
  m.askOutput out old (written - old) tablesBase 1024
    (by rw [rest_toNat ho.1]; exact ho.2) (by decide) (fun t m => Crc32.goOn crc t m) fun crc m =>
  let m := (m.setWork crcAt crc (by decide)).setWork writtenAt written (by decide)
  if status = 1 then answer m 1
  else
    m.withWork Inflate.usedAt (by decide) fun used m =>
    if hu : used ≤ n - start then
      trailer t (start + used) crc written m (by
        have e := rest_toNat h
        have hu : used.toNat ≤ (n - start).toNat := hu
        show (start + used).toNat ≤ n.toNat
        rw [toNat_add_of_le (z := n) (by omega)]; omega)
    else answer m 2

/-- After the DEFLATE decoder: its refusal, or the checksum of the new bytes and what follows. -/
@[noinline] def checked (t : @& Input n) (out : @& Output c) (start : UInt64) (m : Mem n c size)
    (h : start ≤ n) : Mem n c size :=
  m.withWork Inflate.statusAt (by decide) fun status m =>
  if 1 < status then answer m status
  else
    m.withWork writtenAt (by decide) fun old m =>
    m.withWork Inflate.writtenAt (by decide) fun written m =>
    if ho : old ≤ written ∧ written ≤ c then summed t out start status old written m h ho
    else answer m 2

/-- Runs the DEFLATE decoder on the input from byte `start`, and goes on with what it leaves. -/
@[inline] def stream (first limit : UInt64) (t : @& Input n) (out : @& Output c) (start : UInt64)
    (m : Mem n c size) (h : start ≤ n) : Mem n c size :=
  checked t out start (m.lendInput t start (n - start) c 0 Codes.size
    (Nat.le_of_eq (rest_toNat h)) (Nat.le_refl _) (by decide)
    fun t m => Inflate.decode first limit t out m) h

/-- Goes on with the DEFLATE stream, after the header. -/
@[noinline] def body (first limit : UInt64) (t : @& Input n) (out : @& Output c) (m : Mem n c size) :
    Mem n c size :=
  withPlace m fun start h m => stream first limit t out start m h

/-! ## A call -/

/-- Gets the work area ready for an input. -/
@[inline] def prepare (t : @& Input n) (m : Mem n c size) : Mem n c size :=
  ((m.lendInput t 0 0 0 tablesBase 1024 (Nat.zero_le _) (Nat.zero_le _) (by decide)
    fun _ m => Crc32.prepare m).setWork writtenAt 0 (by decide)).setWork crcAt 0 (by decide)

/-- One call. `first` is not 0 for the first call for an input. A later one goes on from what
the work area holds. It checks that, so that no work area can lead it outside its memory. -/
@[export lean_gz_gunzip] def call (n c first limit : UInt64) (t : Input n) (out : Output c)
    (m : Mem n c size) : Mem n c size :=
  Mem.after t out (if first ≠ 0 then body 1 limit t out (header t (prepare t m))
    else body 0 limit t out (answer m Inflate.going))

end LeanGz.Core.Gzip
