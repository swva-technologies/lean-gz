-- SPDX-License-Identifier: MIT
import LeanGz.Codes.Impl
import LeanGz.Copy.Impl

/-!
# The DEFLATE decoder

It decodes one DEFLATE stream, in one call or in many that each write a bounded number of bytes.

**The bits.** `buf` holds the next `count` bits of the input, the first one lowest. `i` is the first
byte that is not in it. Above those bits `buf` may hold some of the ones that follow, or zeros. Taking
in eight more bytes sets them to what they are already.

**A round of the outer loop** (`round`) finishes what is left of a block and reads the header of the
next one. Between its steps the state is in the work area, so a call that goes on starts like any
other round.

**A round of the inner loop** (`item`) decodes one literal or match. It holds the state in the loop's
four words. A literal or match that does not fit under the call's limit is where the call stops.
-/

namespace LeanGz.Core.Inflate

open LeanGz.Core.Codes (size)

variable {n c : UInt64} {α : Type}

/-! ## The work area

The tables and the code lengths come first (`Codes`). Then:

| Words | Hold |
|---|---|
| 3040 to 3068 | for each symbol from 257 on, 16 times the shortest length, plus the number of extra bits |
| 3072 to 3101 | the same for the distances |
| 3104 | the answer: 0 is done, 1 is more, and from 2 on the refusals. `going` while there is none |
| 3105 | how many bytes of the input are used, at the end |
| 3106 | how many bytes of the output are written |
| 3107 to 3109 | `i`, `buf` and `count` |
| 3110 | what is left of the block: 0 is nothing, 1 is symbols, 2 is stored bytes |
| 3111 | how many bytes are left of a match, or of a stored block |
| 3112 | the distance of that match |
| 3113 | whether the block is the last one |
| 3114 | whether the tables are those of the fixed codes |
| 3115 | the last eight bytes of the input, the first one lowest |
-/

/-- Where the lengths of matches begin. -/
abbrev lengthsBase : UInt64 := 3040

/-- Where the distances begin. -/
abbrev distancesBase : UInt64 := 3072

/-- The answer. -/
abbrev statusAt : UInt64 := 3104

/-- The bytes of input used. -/
abbrev usedAt : UInt64 := 3105

/-- The bytes of output written. -/
abbrev writtenAt : UInt64 := 3106

/-- The first byte of input that is not in the buffer. -/
abbrev inputAt : UInt64 := 3107

/-- The buffer. -/
abbrev bufferAt : UInt64 := 3108

/-- How many bits it holds. -/
abbrev countAt : UInt64 := 3109

/-- What is left of the block. -/
abbrev modeAt : UInt64 := 3110

/-- How many bytes are left of a match or a stored block. -/
abbrev leftAt : UInt64 := 3111

/-- The distance of the match. -/
abbrev distanceAt : UInt64 := 3112

/-- Whether the block is the last one. -/
abbrev lastAt : UInt64 := 3113

/-- Whether the tables are those of the fixed codes. -/
abbrev fixedAt : UInt64 := 3114

/-- The end of the input. -/
abbrev tailAt : UInt64 := 3115

/-- What the answer's word holds while there is no answer. -/
abbrev going : UInt64 := 12

theorem place_toNat {base k : UInt64} {b : Nat} (hk : k.toNat < b) (h : base.toNat + b ≤ 3120) :
    (base + k).toNat = base.toNat + k.toNat :=
  toNat_add_of_le (z := size) (by have e : size.toNat = 3120 := rfl; omega)

theorem place_lt {base k : UInt64} {b : Nat} (hk : k.toNat < b) (h : base.toNat + b ≤ 3120) :
    (base + k).toNat < size.toNat := by
  rw [place_toNat hk h]; exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk _) h

/-- Ends a call with an answer other than `more` or `done`, or says that there is none yet. -/
@[inline] def answer (m : Mem n c size) (status : UInt64) : Mem n c size :=
  m.setWork statusAt status (by decide)

/-- Keeps the place in the input. -/
@[inline] def keepBits (m : Mem n c size) (i buf count : UInt64) : Mem n c size :=
  ((m.setWork inputAt i (by decide)).setWork bufferAt buf (by decide)).setWork countAt count
    (by decide)

/-- Goes on with the place in the input. -/
@[inline] def withBits (m : Mem n c size) (next : (i buf count : UInt64) → Mem n c size → α) : α :=
  m.withWork inputAt (by decide) fun i m =>
  m.withWork bufferAt (by decide) fun buf m =>
  m.withWork countAt (by decide) fun count m => next i buf count m

/-- Keeps the place in both, and what is left of the block. -/
@[inline] def keep (m : Mem n c size) (i buf count o mode left distance : UInt64) : Mem n c size :=
  ((((keepBits m i buf count).setWork writtenAt o (by decide)).setWork modeAt mode
    (by decide)).setWork leftAt left (by decide)).setWork distanceAt distance (by decide)

/-! ## Bits -/

/-- The lowest `k` bits of a word, for `k` below 64. -/
@[inline] def lowest (x k : UInt64) : UInt64 := x &&& (((1 : UInt64) <<< k) - 1)

/-- Up to here, eight bytes of input are there. -/
@[inline] def safe (n : UInt64) : UInt64 := if n < 7 then 0 else n - 7

theorem safe_le {i : UInt64} (h : i < safe n) : i.toNat + 8 ≤ n.toNat := by
  have h : i.toNat < (safe n).toNat := h
  unfold safe at h
  split at h
  · exact absurd h (Nat.not_lt_zero _)
  · next h7 =>
    have h7 : 7 ≤ n.toNat := Nat.le_of_not_lt h7
    rw [sub_toNat (y := 7) h7, show (7 : UInt64).toNat = 7 from rfl] at h
    omega

/-- Takes in as many whole bytes as fit, where eight are there. The buffer then has 56 bits or more. -/
@[inline] def refillWord (t : @& Input n) (i buf count : UInt64) (m : Mem n c size)
    (h : i.toNat + 8 ≤ n.toNat) (next : (i buf count : UInt64) → Mem n c size → α) : α :=
  m.withWord t i h fun w m =>
  next (i + ((63 - count) >>> 3)) (buf ||| (w <<< count)) (count ||| 56) m

/-- The same where fewer than eight are there. The buffer then has 56 bits or more, or all that are
left. -/
@[inline] def refillEnd (i buf count : UInt64) (m : Mem n c size)
    (next : (i buf count : UInt64) → Mem n c size → α) : α :=
  m.withWork tailAt (by decide) fun tail m =>
  let left := n - i
  let w : UInt64 := if left = 0 then 0 else tail >>> ((8 - left) <<< 3)
  let room := (63 - count) >>> 3
  let taken := if left < room then left else room
  next (i + taken) (buf ||| (w <<< count)) (count + (taken <<< 3)) m

/-- Fills the buffer in either place. -/
@[inline] def refill (t : @& Input n) (i buf count : UInt64) (m : Mem n c size)
    (next : (i buf count : UInt64) → Mem n c size → α) : α :=
  if h : i < safe n then refillWord t i buf count m (safe_le h) next
  else refillEnd i buf count m next

/-- Whether bits are missing. Where the buffer was filled with eight bytes there are always
`enough`, and nothing is asked. -/
@[inline] def lacks (enough : Bool) (count need : UInt64) : Bool :=
  match enough with
  | true => false
  | false => decide (count < need)

/-! ## Symbols and matches -/

/-- Reads the rest of a match, after the word of its length: `symbol` is that length's, less 257.
Goes on with the length, the distance and the bits after them, or with a refusal. -/
@[inline] def readMatch (enough : Bool) (symbol buf count : UInt64) (m : Mem n c size)
    (fail : UInt64 → Mem n c size → α)
    (next : (length distance buf count : UInt64) → Mem n c size → α) : α :=
  if hs : symbol < 29 then
    m.withWork (lengthsBase + symbol)
      (place_lt (b := 29) hs (by decide)) fun base m =>
    let extra := base &&& 15
    if lacks enough count extra then fail 2 m
    else
      let length := (base >>> 4) + lowest buf extra
      let buf := buf >>> extra
      let count := count - extra
      Codes.read 255 buf m Codes.distances (by decide) fun entry m =>
      if entry = 0 then fail 7 m
      else
        let bits := entry &&& 15
        if lacks enough count bits then fail 2 m
        else
          let symbol := entry >>> 4
          let buf := buf >>> bits
          let count := count - bits
          if hs : symbol < 30 then
            m.withWork (distancesBase + symbol)
              (place_lt (b := 30) hs (by decide)) fun base m =>
            let extra := base &&& 15
            if lacks enough count extra then fail 2 m
            else next length ((base >>> 4) + lowest buf extra) (buf >>> extra) (count - extra) m
          else fail 7 m
  else fail 7 m

/-- What the loop over symbols knows. -/
@[reducible] def Under (stop : UInt64) : Known := fun _ _ _ _ o => o.toNat ≤ stop.toNat

/-- Decodes one literal or match, from a buffer that was just filled. -/
@[inline] def item {left stop : UInt64} (enough : Bool) (out : @& Output c) (i buf count o : UInt64)
    (m : Mem n c size) (hc : stop.toNat ≤ c.toNat) (h : o.toNat ≤ stop.toNat) :
    Round n c size (Under stop) (Mem n c size) left :=
  Codes.read 2047 buf m Codes.literals (by decide) fun entry m =>
  if entry = 0 then .stop (answer m 7)
  else
    let bits := entry &&& 15
    if lacks enough count bits then .stop (answer m 2)
    else if entry < 4096 then
      if h : o < stop then
        have h : o.toNat < stop.toNat := h
        .again i (buf >>> bits) (count - bits) (o + 1) (m.putByte out o (entry >>> 4) (by omega)) (by
          rw [Under, toNat_add_of_le (z := stop) (by simp only [UInt64.reduceToNat]; omega)]
          simp only [UInt64.reduceToNat]; omega)
      else if stop < c then .stop (answer (keep m i buf count o 1 0 0) 1)
      else .stop (answer m 9)
    else
      let symbol := entry >>> 4
      if symbol = 256 then .stop (keep m i (buf >>> bits) (count - bits) o 0 0 0)
      else
        readMatch enough (symbol - 257) (buf >>> bits) (count - bits) m
          (fun why m => .stop (answer m why))
          fun length distance buf count m =>
        if hd : 1 ≤ distance ∧ distance ≤ o then
          have es := sub_toNat h
          if hl : length ≤ stop - o then
            have hl : length.toNat ≤ (stop - o).toNat := hl
            .again i buf count (o + length) (copyBack out o distance length m hd (by omega)) (by
              rw [Under, toNat_add_of_le (z := stop) (by omega)]; omega)
          else if c - o < length then .stop (answer m 9)
          else .stop (answer (keep (copyBack out o distance (stop - o) m hd (by omega))
            i buf count stop 1 (length - (stop - o)) distance) 1)
        else .stop (answer m 8)

/-- Decodes symbols up to the end of the block, or to the call's limit. -/
@[noinline] def symbols (t : @& Input n) (out : @& Output c) (stop i buf count o : UInt64)
    (m : Mem n c size) (hc : stop.toNat ≤ c.toNat) (h : o.toNat ≤ stop.toNat) : Mem n c size :=
  let last := safe n
  loop (Under stop) (stop - o + 1) i buf count o m h (fun _ i buf count o m _ h =>
    if hi : i < last then
      refillWord t i buf count m (safe_le hi) fun i buf count m => item true out i buf count o m hc h
    else
      refillEnd i buf count m fun i buf count m => item false out i buf count o m hc h)
    fun _ _ _ _ m _ => m

/-- Goes on in a compressed block: copies what is left of a match, then decodes. -/
@[inline] def goOnCompressed (t : @& Input n) (out : @& Output c) (stop : UInt64)
    (m : Mem n c size) (hc : stop.toNat ≤ c.toNat) : Mem n c size :=
  withBits m fun i buf count m =>
  m.withWork writtenAt (by decide) fun o m =>
  m.withWork leftAt (by decide) fun left m =>
  m.withWork distanceAt (by decide) fun distance m =>
  if h : o ≤ stop then
    have h : o.toNat ≤ stop.toNat := h
    have es := sub_toNat h
    if left = 0 then symbols t out stop i buf count o m hc h
    else if hd : 1 ≤ distance ∧ distance ≤ o then
      if hl : left ≤ stop - o then
        have hl : left.toNat ≤ (stop - o).toNat := hl
        symbols t out stop i buf count (o + left) (copyBack out o distance left m hd (by omega)) hc
          (by rw [toNat_add_of_le (z := stop) (by omega)]; omega)
      else answer (keep (copyBack out o distance (stop - o) m hd (by omega))
        i buf count stop 1 (left - (stop - o)) distance) 1
    else answer m 2
  else answer m 2

/-! ## Stored blocks -/

/-- Goes on in a stored block. The buffer is empty. -/
@[noinline] def goOnStored (t : @& Input n) (out : @& Output c) (stop : UInt64)
    (m : Mem n c size) (hc : stop.toNat ≤ c.toNat) : Mem n c size :=
  m.withWork inputAt (by decide) fun i m =>
  m.withWork writtenAt (by decide) fun o m =>
  m.withWork leftAt (by decide) fun left m =>
  if h : i ≤ n ∧ left ≤ n - i ∧ o ≤ stop then
    have h1 : i.toNat ≤ n.toNat := h.1
    have h2 : left.toNat ≤ (n - i).toNat := h.2.1
    have h3 : o.toNat ≤ stop.toNat := h.2.2
    have en := sub_toNat h1
    have es := sub_toNat h3
    if hl : left ≤ stop - o then
      have hl : left.toNat ≤ (stop - o).toNat := hl
      keep (copyInput t out left i o m (by constructor <;> omega)) (i + left) 0 0 (o + left) 0 0 0
    else
      have hl : (stop - o).toNat < left.toNat := Nat.lt_of_not_le hl
      answer (keep (copyInput t out (stop - o) i o m (by constructor <;> omega))
        (i + (stop - o)) 0 0 stop 2 (left - (stop - o)) 0) 1
  else answer m 2

/-- Reads the lengths of a stored block, after its three header bits. -/
@[inline] def headerStored (i buf count o : UInt64) (m : Mem n c size) : Mem n c size :=
  let skip := count &&& 7
  let buf := buf >>> skip
  let count := count - skip
  if count < 32 then answer m 2
  else
    let length := buf &&& 0xffff
    if length + ((buf >>> 16) &&& 0xffff) ≠ 0xffff then answer m 5
    else
      -- The first byte after the lengths.
      let i := i - ((count - 32) >>> 3)
      if n - i < length then answer m 2
      else if c - o < length then answer m 9
      else keep m i 0 0 o 2 length 0

/-! ## Compressed blocks -/

/-- The length of the fixed codes' word for each symbol: 288 for literals, then 32 for distances. -/
@[inline] def fixedLength (k : UInt64) : UInt64 :=
  if k < 144 then 8 else if k < 256 then 9 else if k < 280 then 7 else if k < 288 then 8 else 5

/-- Stores something in the `count` words from `first`. -/
@[inline] def store (first count : UInt64) (value : UInt64 → UInt64) (m : Mem n c size)
    (h : first.toNat + count.toNat ≤ size.toNat) : Mem n c size :=
  loop (Codes.Upto count.toNat) count 0 0 0 0 m (by simp [Codes.Upto])
    (fun left k _ _ _ m h0 hi =>
      have e := toNat_pred h0
      .again (k + 1) 0 0 0 (m.setWork (first + k) (value k) (by
        simp only [Codes.Upto] at hi
        rw [toNat_add_of_le (z := size) (by omega)]; omega)) (hi.next count.toNat_lt h0))
    fun _ _ _ _ m _ => m

/-- Ends a header: symbols follow, if the codes are good. -/
@[inline] def started (good fixed : UInt64) (m : Mem n c size) : Mem n c size :=
  if good = 0 then answer m 6
  else (((m.setWork modeAt 1 (by decide)).setWork leftAt 0 (by decide)).setWork distanceAt 0
    (by decide)).setWork fixedAt fixed (by decide)

/-- Has the tables of the fixed codes. They stay from one block to the next. -/
@[noinline] def headerFixed (m : Mem n c size) : Mem n c size :=
  m.withWork fixedAt (by decide) fun fixed m =>
  if fixed = 1 then started 1 1 m
  else
    Codes.buildBlock 288 32 (store Codes.lengthsAt 320 fixedLength m (by decide)) fun good m =>
    started good 1 m

/-- The symbol whose length is sent in place `k`, from 0 to 18. -/
@[inline] def orderOf (k : UInt64) : UInt64 :=
  if k < 12 then ((0x22caa324e804a30 : UInt64) >>> (5 * k)) &&& 31
  else ((0x3c2e1346c : UInt64) >>> (5 * (k - 12))) &&& 31

theorem orderOf_lt (k : UInt64) : (orderOf k).toNat < 32 := by
  unfold orderOf
  split <;>
  · rw [UInt64.toNat_and]
    exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)

/-- Reads the lengths of the code for code lengths: `count` numbers of three bits. Goes on at the
place in the input after them, which it keeps in the work area. -/
@[noinline] def readThrees (t : @& Input n) (wanted i buf count : UInt64) (m : Mem n c size) :
    Mem n c size :=
  loop (fun _ _ _ _ _ => True) wanted i buf count 0 m trivial
    (fun _ i buf count k m _ _ =>
      refill t i buf count m fun i buf count m =>
      if count < 3 then .stop (answer m 2)
      else
        have h := orderOf_lt k
        .again i (buf >>> 3) (count - 3) (k + 1)
          (m.setWork (Codes.lengthsAt + orderOf k) (buf &&& 7)
            (place_lt h (by decide))) trivial)
    fun i buf count _ m _ => keepBits m i buf count

/-- What a repeat stands for: how many extra bits it has, and the least it repeats. -/
@[inline] def repeatWidth (symbol : UInt64) : UInt64 :=
  if symbol = 16 then 2 else if symbol = 17 then 3 else 7

/-- The least that a repeat stands for. -/
@[inline] def repeatLeast (symbol : UInt64) : UInt64 := if symbol = 18 then 11 else 3

/-- What a round of the loop over code lengths knows: `k` of them are there. -/
@[reducible] def Within (total : UInt64) : Known := fun _ _ _ _ k => k.toNat ≤ total.toNat

/-- Repeats a length `times` times from place `k` on: the one before it for symbol 16, and otherwise
0. -/
@[inline] def putRepeat {left total : UInt64} (symbol times i buf count k : UInt64) (m : Mem n c size)
    (ht : total.toNat ≤ 320) (hk : k.toNat < total.toNat) :
    Round n c size (Within total) (Mem n c size) left :=
  have et := sub_toNat (Nat.le_of_lt hk)
  if hl : total - k < times then .stop (answer m 6)
  else
    have hl : times.toNat ≤ (total - k).toNat := Nat.le_of_not_lt hl
    have esize : size.toNat = 3120 := rfl
    have e720 : (2720 : UInt64).toNat = 2720 := rfl
    have ek : (Codes.lengthsAt + k).toNat = 2720 + k.toNat :=
      place_toNat (b := 320) (by omega) (by decide)
    have room : (Codes.lengthsAt + k).toNat + times.toNat ≤ size.toNat := by omega
    have good : (k + times).toNat ≤ total.toNat := by
      rw [toNat_add_of_le (z := total) (by omega)]; omega
    if h16 : symbol = 16 ∧ k ≠ 0 then
      have h1 : 1 ≤ k.toNat := Nat.one_le_iff_ne_zero.mpr fun e => h16.2 (UInt64.toNat_inj.mp e)
      m.withWork (Codes.lengthsAt + k - 1) (by
        rw [sub_toNat (by simp only [UInt64.reduceToNat]; omega)]
        simp only [UInt64.reduceToNat]; omega) fun last m =>
      .again i buf count (k + times) (store (Codes.lengthsAt + k) times (fun _ => last) m room) good
    else
      .again i buf count (k + times) (store (Codes.lengthsAt + k) times (fun _ => 0) m room) good

/-- What a symbol of the length code stands for: a length, or a repeat with its extra bits. -/
@[inline] def putLength {left total : UInt64} (symbol i buf count k : UInt64) (m : Mem n c size)
    (ht : total.toNat ≤ 320) (hk : k.toNat < total.toNat) :
    Round n c size (Within total) (Mem n c size) left :=
  if symbol < 16 then
    .again i buf count (k + 1) (m.setWork (Codes.lengthsAt + k) symbol
      (place_lt (b := 320) (Nat.lt_of_lt_of_le hk ht) (by decide))) (by
        rw [Within, toNat_add_of_le (z := total) (by simp only [UInt64.reduceToNat]; omega)]
        simp only [UInt64.reduceToNat]; omega)
  else
    let width := repeatWidth symbol
    if count < width then .stop (answer m 2)
    else if symbol = 16 ∧ k = 0 then .stop (answer m 6)
    else putRepeat symbol (repeatLeast symbol + lowest buf width) i (buf >>> width) (count - width) k m
      ht hk

/-- Reads one code length or one repeat, from a buffer that was just filled. `k` lengths are there. -/
@[inline] def lengthsItem {left total : UInt64} (i buf count k : UInt64) (m : Mem n c size)
    (ht : total.toNat ≤ 320) : Round n c size (Within total) (Mem n c size) left :=
  if hk : total ≤ k then .stop (keepBits m i buf count)
  else
    Codes.read 127 buf m Codes.lengths (by decide) fun entry m =>
    if entry = 0 then .stop (answer m 7)
    else if count < entry &&& 15 then .stop (answer m 2)
    else putLength (entry >>> 4) i (buf >>> (entry &&& 15)) (count - (entry &&& 15)) k m ht
      (Nat.lt_of_not_le hk)

/-- Reads `total` code lengths. -/
@[noinline] def readLengths (t : @& Input n) (total : UInt64) (m : Mem n c size)
    (ht : total.toNat ≤ 320) : Mem n c size :=
  withBits m fun i buf count m =>
  loop (Within total) (total + 1) i buf count 0 m (Nat.zero_le _)
    (fun _ i buf count k m _ _ =>
      refill t i buf count m fun i buf count m => lengthsItem i buf count k m ht)
    fun _ _ _ _ m _ => m

/-- Goes on if there is no answer yet. -/
@[inline] def unlessAnswered (m : Mem n c size) (next : Mem n c size → Mem n c size) : Mem n c size :=
  m.withWork statusAt (by decide) fun status m => if status = going then next m else m

/-- Reads the codes of a dynamic block and builds their tables, after its three header bits. -/
@[noinline] def headerDynamic (t : @& Input n) (i buf count : UInt64) (m : Mem n c size) :
    Mem n c size :=
  if count < 14 then answer m 2
  else
    let literals := (buf &&& 31) + 257
    let distances := ((buf >>> 5) &&& 31) + 1
    let lengths := ((buf >>> 10) &&& 15) + 4
    if h : 286 < literals then answer m 6
    else
      have h : literals.toNat ≤ 286 := Nat.le_of_not_lt h
      have h' : distances.toNat ≤ 32 := by
        have : ((buf >>> 5) &&& 31).toNat ≤ 31 := by
          rw [UInt64.toNat_and]; exact Nat.and_le_right
        rw [toNat_add_of_le (z := 32) (by simp only [UInt64.reduceToNat]; omega)]
        simp only [UInt64.reduceToNat]; omega
      let m := store Codes.lengthsAt 19 (fun _ => 0) m (by decide)
      unlessAnswered (readThrees t lengths i (buf >>> 14) (count - 14) m) fun m =>
      Codes.buildLengths m fun good m =>
      if good = 0 then answer m 6
      else
        unlessAnswered (readLengths t (literals + distances) m (by
          rw [toNat_add_of_le (z := 320) (by simp only [UInt64.reduceToNat]; omega)]; omega)) fun m =>
        Codes.buildBlock literals distances m fun good m => started good 0 m

/-- Reads the header of the next block. -/
@[noinline] def header (t : @& Input n) (m : Mem n c size) : Mem n c size :=
  withBits m fun i buf count m =>
  m.withWork writtenAt (by decide) fun o m =>
  refill t i buf count m fun i buf count m =>
  if count < 3 then answer m 2
  else
    let m := m.setWork lastAt (buf &&& 1) (by decide)
    let type := (buf >>> 1) &&& 3
    let buf := buf >>> 3
    let count := count - 3
    if type = 0 then headerStored i buf count o m
    else if type = 1 then headerFixed (keepBits m i buf count)
    else if type = 2 then
      refill t i buf count m fun i buf count m => headerDynamic t i buf count m
    else answer m 4

/-! ## A call -/

/-- Says that the stream is at its end. What is left of the last byte is ignored. -/
@[inline] def finished (m : Mem n c size) : Mem n c size :=
  withBits m fun i _ count m =>
  (m.setWork usedAt (i - (count >>> 3)) (by decide)).setWork statusAt 0 (by decide)

/-- After a block: the header of the next one, if there was no answer and it was not the last. -/
@[inline] def nextBlock {rounds : UInt64} (t : @& Input n) (m : Mem n c size) :
    Round n c size (fun _ _ _ _ _ => True) (Mem n c size) rounds :=
  m.withWork statusAt (by decide) fun status m =>
  if status ≠ going then .stop m
  else
    m.withWork lastAt (by decide) fun last m =>
    if last ≠ 0 then .stop (finished m)
    else
      (header t m).withWork statusAt (by decide) fun status m =>
      if status ≠ going then .stop m else .again 0 0 0 0 m trivial

/-- One round: what is left of a block, then the header of the next one. -/
@[inline] def round {rounds stop : UInt64} (t : @& Input n) (out : @& Output c) (m : Mem n c size)
    (hc : stop.toNat ≤ c.toNat) :
    Round n c size (fun _ _ _ _ _ => True) (Mem n c size) rounds :=
  m.withWork modeAt (by decide) fun mode m =>
  nextBlock t (if mode = 0 then m else if mode = 1 then goOnCompressed t out stop m hc
    else goOnStored t out stop m hc)

/-- Decodes until the output holds `stop` bytes and another one is due, or to the end. -/
@[noinline] def run (t : @& Input n) (out : @& Output c) (stop : UInt64) (m : Mem n c size)
    (hc : stop.toNat ≤ c.toNat) : Mem n c size :=
  loop (fun _ _ _ _ _ => True) 0xffffffffffffffff 0 0 0 0 (answer m going) trivial
    (fun _ _ _ _ _ m _ _ => round t out m hc) fun _ _ _ _ m _ => m

/-- What the table of lengths holds in place `k`. -/
@[inline] def lengthEntry (k : UInt64) : UInt64 :=
  if k < 8 then (k + 3) <<< 4
  else if k < 28 then
    let extra := (k >>> 2) - 1
    ((((4 + (k &&& 3)) <<< extra) + 3) <<< 4) ||| extra
  else 4128

/-- What the table of distances holds in place `k`. -/
@[inline] def distanceEntry (k : UInt64) : UInt64 :=
  if k < 4 then (k + 1) <<< 4
  else
    let extra := (k >>> 1) - 1
    ((((2 + (k &&& 1)) <<< extra) + 1) <<< 4) ||| extra

/-- Keeps the last `last` bytes of the input as a word, the first one lowest and zeros below them. -/
@[inline] def keepTail (t : @& Input n) (last : UInt64) (m : Mem n c size)
    (hl : last.toNat ≤ n.toNat) : Mem n c size :=
  loop (fun left i _ _ _ => i.toNat + left.toNat = n.toNat) last (n - last) 0 0 0 m
    (by have := sub_toNat hl; show (n - last).toNat + last.toNat = n.toNat; omega)
    (fun left i tail _ _ m h0 h =>
      have e := toNat_pred h0
      m.withByte t i (by omega) fun byte m =>
      .again (i + 1) ((tail >>> 8) ||| (byte <<< 56)) 0 0 m (by
        rw [toNat_add_of_le (z := n) (by simp only [UInt64.reduceToNat]; omega)]
        simp only [UInt64.reduceToNat]; omega))
    fun _ tail _ _ m _ => m.setWork tailAt tail (by decide)

/-- Gets the work area ready for an input. -/
@[noinline] def prepare (t : @& Input n) (m : Mem n c size) : Mem n c size :=
  let m := keepTail t (if n < 8 then n else 8) m (by
    split
    · exact Nat.le_refl _
    · next h => exact Nat.le_of_not_lt h)
  let m := store lengthsBase 29 lengthEntry m (by decide)
  let m := store distancesBase 30 distanceEntry m (by decide)
  ((keep m 0 0 0 0 0 0 0).setWork lastAt 0 (by decide)).setWork fixedAt 0 (by decide)

/-- A call stops inside the output, whatever its limit. -/
theorem stop_le {limit o : UInt64} (h : o ≤ c) :
    (o + if limit < c - o then limit else c - o).toNat ≤ c.toNat := by
  have h : o.toNat ≤ c.toNat := h
  have ec := sub_toNat h
  by_cases hl : limit < c - o
  · have hl' : limit.toNat < (c - o).toNat := hl
    rw [ite_eq_left hl, toNat_add_of_le (z := c) (by omega)]; omega
  · rw [ite_eq_right hl, toNat_add_of_le (z := c) (by omega)]; omega

/-- One call, for an exported one or for another core. `first` is not 0 for the first call for an
input. A later one goes on from what the work area holds. It checks that, so that no work area can
lead it outside its memory. -/
@[noinline] def decode (first limit : UInt64) (t : @& Input n) (out : @& Output c)
    (m : Mem n c size) : Mem n c size :=
  let m := if first ≠ 0 then prepare t m else m
  m.withWork writtenAt (by decide) fun o m =>
  if h : o ≤ c then run t out (o + if limit < c - o then limit else c - o) m (stop_le h)
  else answer m 2

/-- One call. -/
@[export lean_gz_inflate] def call (n c first limit : UInt64) (t : Input n) (out : Output c)
    (m : Mem n c size) : Mem n c size :=
  Mem.after t out (decode first limit t out m)

end LeanGz.Core.Inflate
