-- SPDX-License-Identifier: MIT
import LeanGz.Refinement.Header
import LeanGz.Refinement.Inflate

/-!
# The gzip decoder does what its specification says

`gunzip_keeps` at the end: the core that runs keeps every promise of `Gzip.Promise`. What the DEFLATE
decoder and the CRC-32 core do is taken from their own theorems, `decode_does` and `goOn_ends`.
-/

namespace LeanGz

/-! ## The specification -/

/-- What an answer says of the result that it was given for. -/
def Result.Says (r : Result) (limit : Nat) : Answer → Prop
  | .done consumed written => r.bytes.size ≤ limit ∧ written = r.bytes.size ∧ r.ending = .ok consumed
  | .more written => written = limit ∧ limit < r.bytes.size
  | .refused why => r.bytes.size ≤ limit ∧ r.ending = .error why

theorem Result.says {r : Result} {limit : Nat} {answer : Answer} (h : answer = r.upTo limit) :
    r.Says limit answer := by
  unfold Result.upTo at h
  split at h
  · subst h; exact ⟨rfl, by assumption⟩
  · split at h <;> subst h
    · exact ⟨by omega, rfl, by assumption⟩
    · exact ⟨by omega, by assumption⟩

/-- An accepted stream is inside the input. -/
theorem inflate_used {capacity : Nat} {input : List UInt8} {used : Nat}
    (h : (inflate capacity input).ending = .ok used) : used ≤ input.length := by
  unfold inflate at h
  generalize readBlocks capacity (bitsOf input) #[] = d at h
  obtain ⟨out, ending⟩ := d
  cases ending with
  | error why => cases h
  | ok rest => cases h; exact Nat.sub_le _ _

theorem littleEndian_split (l : List UInt8) (k : Nat) :
    littleEndian l = littleEndian (l.take k) + 256 ^ k * littleEndian (l.drop k) := by
  induction k generalizing l with
  | zero => simp [littleEndian]
  | succ k ih =>
    cases l with
    | nil => simp [littleEndian]
    | cons b l =>
      rw [List.take_succ_cons, List.drop_succ_cons, littleEndian, littleEndian, ih l, Nat.pow_succ',
        Nat.mul_add, Nat.mul_assoc, Nat.add_assoc]

namespace Core.Gzip

open Codes (Step)
open Inflate (refusalOf going)

variable {n c : UInt64}

/-- What memory holds between two calls. -/
def state : State := fun input capacity used written memory =>
  ∃ start used', headerLength input = .ok start ∧ start ≤ input.length ∧ used = start + used' ∧
    (memory.work 4147).toNat = start ∧ (memory.work 4146).toNat = written ∧
    memory.work 4148 =
      (crc32 ((inflate capacity (input.drop start)).bytes.toList.take written)).toUInt64 ∧
    Crc32.Filled (fun j => memory.work (3120 + j)) 256 ∧
    Inflate.state (input.drop start) capacity used' written memory

/-- What the caller reads in the work area after a call. -/
def answerOf (work : Nat → UInt64) : Answer :=
  if work 4144 = 0 then .done (work 4145).toNat (work 4146).toNat
  else if work 4144 = 1 then .more (work 4146).toNat
  else .refused ((refusalOf (work 4144)).getD .truncated)

theorem answerOf_refused {work : Nat → UInt64} {why : Refusal} (h : refusalOf (work 4144) = some why) :
    answerOf work = .refused why := by
  rw [answerOf, if_neg (fun e => by rw [e] at h; cases h), if_neg (fun e => by rw [e] at h; cases h), h]
  rfl

/-- What a first call has after `prepare`. -/
theorem prepare_ends (t : Input n) (before : Memory) :
    let m := prepare t (given n c size before)
    m.now.output = before.output ∧ m.rounds = 256 ∧ Backed 0 0 m.log ∧
      m.now.work 4146 = 0 ∧ m.now.work 4148 = 0 ∧
      Crc32.Filled (fun j => m.now.work (3120 + j)) 256 := by
  dsimp only
  unfold prepare
  rw [Mem.lendInput_eq]
  obtain ⟨filled, hr, hb⟩ := Crc32.prepare_ends
    (given 0 0 1024 ((given n c size before).seen tablesBase))
  generalize Crc32.prepare (given 0 0 1024 ((given n c size before).seen tablesBase)) = r
    at filled hr hb ⊢
  have s := (Mem.returned_step (given n c size before) (0 : UInt64).toNat (base := 3120) r
    (.inl ⟨rfl, Nat.zero_le _⟩) (Nat.zero_le _) (by decide))
  refine ⟨s.output, ?_, ((s.backed _ _ (.nil 0)).other _ (by simp)).other _ (by simp), rfl, rfl, fun j b hj hb' => ?_⟩
  · refine s.rounds.trans ?_
    rw [hr]; show 0 + (0 + 256) = 256; decide
  · dsimp only
    have far : ∀ k, 4146 ≤ k → ¬ 3120 + (256 * j + b) = k := by omega
    rw [Mem.work_setWork, if_neg (far _ (by decide)), Mem.work_setWork, if_neg (far _ (by decide))]
    exact (Mem.work_returned _ _ _ r _ _ _ hb rfl _).trans (filled j b hj hb')

/-! ## The same call

No step changes what a call remembers of the memory that it was given. -/

section
variable {b : Memory} {m : Mem n c size}

theorem withPlace_before (hm : m.before = b)
    {next : (i : UInt64) → i ≤ n → Mem n c size → Mem n c size}
    (h : ∀ i hi m, m.before = b → (next i hi m).before = b) : (withPlace m next).before = b := by
  unfold withPlace
  simp only [Mem.withWork_eq]
  split
  · exact hm
  · split
    · exact h _ _ _ hm
    · exact hm

theorem answer_before (m : Mem n c size) (status : UInt64) : (answer m status).before = m.before :=
  rfl

theorem trailer_before (hm : m.before = b) (t : Input n) (i crc written : UInt64) (h) :
    (trailer t i crc written m h).before = b := by
  unfold trailer
  split
  · exact hm
  · unfold Mem.withWord
    dsimp only
    split
    · exact hm
    · split <;> exact hm

theorem summed_before (hm : m.before = b) (t : Input n) (out : Output c)
    (start status old written : UInt64) (h ho) :
    (summed t out start status old written m h ho).before = b := by
  unfold summed
  simp only [Mem.withWork_eq]
  rw [Mem.askOutput_eq]
  dsimp only
  generalize Crc32.goOn _ _ _ = r
  split
  · exact hm
  · split
    · exact (trailer_before rfl ..).trans hm
    · exact hm

theorem body_before (hm : m.before = b) (first limit : UInt64) (t : Input n) (out : Output c) :
    (body first limit t out m).before = b := by
  unfold body
  refine withPlace_before hm fun start h m hm => ?_
  unfold stream checked
  rw [Mem.lendInput_eq]
  generalize Inflate.decode _ _ _ _ _ = r
  simp only [Mem.withWork_eq]
  split
  · exact hm
  · split
    · exact (summed_before rfl ..).trans hm
    · exact hm

theorem call_before (n c first limit : UInt64) (t : Input n) (out : Output c) (m : Mem n c size)
    (memory : Memory) (h : m = given n c size memory) :
    (call n c first limit t out m).before = m.before := by
  subst h
  unfold call Mem.after
  split
  · refine body_before ?_ ..
    obtain ⟨_, _, _, _, _, filled⟩ := prepare_ends (c := c) t memory
    obtain ⟨_, s, _⟩ := header_ends t filled
    exact s.before
  · exact body_before rfl ..

end

/-! ## After the DEFLATE decoder -/

/-- What is known before the last stores of a call. `w` bytes are out. -/
structure Closing (t : Input n) (used written w limit used' : Nat) (before : Memory)
    (m : Mem n c size) : Prop where
  /-- It went forward. -/
  forward : used ≤ used' ∧ used' ≤ t.bytes.length
  /-- The bytes that came out. -/
  output : (∀ p, p < w → m.now.output p = (gunzip c.toNat t.bytes).bytes.getD p 0) ∧
    ∀ p, w ≤ p → m.now.output p = before.output p
  /-- How many. -/
  words : (m.now.work 4146).toNat = w
  /-- The work. -/
  rounds : m.rounds ≤ 1024 * (used' - used) + 4 * min limit (c.toNat - written) + 8192
  /-- What was read back. -/
  backed : Backed written w m.log

/-- The words of the answer. -/
def Told (j : Nat) : Prop := j = 4144 ∨ j = 4145

theorem Closing.close {t : Input n} {used written w limit used' : Nat} {before : Memory}
    {m m' : Mem n c size} (h : Closing t used written w limit used' before m) (s : Step m m' 0 Told)
    (answer : answerOf m'.now.work = (gunzip c.toNat t.bytes).upTo (written + limit))
    (goes_on : (answerOf m'.now.work).isMore = true →
      state t.bytes c.toNat used' (written + limit) m'.now) :
    OneCall (gunzip c.toNat t.bytes) state Gzip.budget 4152 t.bytes c.toNat used written limit before
      ⟨answerOf m'.now.work, m'.now, m'.log.reverse, m'.rounds⟩ used' := by
  have hw : ∀ x, (answerOf m'.now.work).written = some x → w = x := fun x hx => by
    have e := (congrArg UInt64.toNat (s.same 4146 (by unfold Told; omega))).trans h.words
    unfold answerOf at hx
    split at hx
    · cases hx; exact e.symm
    · split at hx <;> cases hx
      exact e.symm
  refine ⟨h.forward, answer, fun x hx => ?_, goes_on, ?_, fun a ha => ?_, w, ?_, hw⟩
  · have := hw x hx
    subst this
    show (∀ p, p < w → m'.now.output p = _) ∧ ∀ p, w ≤ p → m'.now.output p = _
    rw [s.output]; exact h.output
  · show m'.rounds ≤ _
    rw [s.rounds]; exact h.rounds
  · exact t.sized ▸ m'.inside a (List.mem_reverse.mp ha)
  · show Backed written w m'.log.reverse.reverse
    rw [List.reverse_reverse]; exact s.backed _ _ h.backed

/-- The answer is a refusal. -/
theorem Closing.refuse {t : Input n} {used written w limit used' : Nat} {before : Memory}
    {m : Mem n c size} (h : Closing t used written w limit used' before m) {m' : Mem n c size}
    (s : Step m m' 0 Told) {status : UInt64} {why : Refusal} (hs : refusalOf status = some why)
    (hsize : (gunzip c.toNat t.bytes).bytes.size ≤ written + limit)
    (hend : (gunzip c.toNat t.bytes).ending = .error why) :
    OneCall (gunzip c.toNat t.bytes) state Gzip.budget 4152 t.bytes c.toNat used written limit before
      ⟨answerOf (answer m' status).now.work, (answer m' status).now, (answer m' status).log.reverse,
        (answer m' status).rounds⟩ used' := by
  have e : answerOf (answer m' status).now.work = .refused why := answerOf_refused hs
  refine h.close (s.set _ _ _ (.inl rfl)) ?_ fun hm => ?_
  · rw [e, Result.upTo, if_neg (by omega), hend]
  · rw [e] at hm; cases hm

/-- **The trailer.** All bytes are out. -/
theorem trailer_ends {t : Input n} {used written w limit used' : Nat} {before : Memory}
    {m : Mem n c size} (h : Closing t used written w limit used' before m) {i crc written' : UInt64}
    {start stream : Nat} (hi : i ≤ n) (place : i.toNat = start + stream)
    (head : headerLength t.bytes = .ok start)
    (hend : (inflate c.toNat (t.bytes.drop start)).ending = .ok stream)
    (hsize : (inflate c.toNat (t.bytes.drop start)).bytes.size ≤ written + limit)
    (hw : w = (inflate c.toNat (t.bytes.drop start)).bytes.size) (hw' : written'.toNat = w)
    (hcrc : crc = (crc32 (inflate c.toNat (t.bytes.drop start)).bytes.toList).toUInt64) :
    OneCall (gunzip c.toNat t.bytes) state Gzip.budget 4152 t.bytes c.toNat used written limit before
      ⟨answerOf (trailer t i crc written' m hi).now.work, (trailer t i crc written' m hi).now,
        (trailer t i crc written' m hi).log.reverse, (trailer t i crc written' m hi).rounds⟩ used' := by
  have hl := t.sized
  have hi' : i.toNat ≤ n.toNat := hi
  have spec : gunzip c.toNat t.bytes = ⟨(inflate c.toNat (t.bytes.drop start)).bytes, do
      checkTrailer (inflate c.toNat (t.bytes.drop start)).bytes.toList (t.bytes.drop i.toNat)
      return i.toNat + 8⟩ := by
    rw [gunzip, head]
    simp only [hend, place]
    rfl
  generalize inflate c.toNat (t.bytes.drop start) = body at *
  have hbytes : (gunzip c.toNat t.bytes).bytes = body.bytes := by rw [spec]
  have hsize' : (gunzip c.toNat t.bytes).bytes.size ≤ written + limit := by rw [hbytes]; exact hsize
  have refused : ∀ {why}, checkTrailer body.bytes.toList (t.bytes.drop i.toNat) = .error why →
      (gunzip c.toNat t.bytes).ending = .error why := fun e => by rw [spec, e]; rfl
  unfold trailer
  by_cases h8 : n - i < 8
  · have h8' := (few hi).mp h8
    simp only [UInt64.reduceToNat] at h8'
    rw [dif_pos h8]
    exact h.refuse .refl (why := .truncated) rfl hsize' (refused (by
      rw [checkTrailer, if_pos (by rw [List.length_drop]; omega)]))
  have h8' := mt (few hi).mpr h8
  simp only [UInt64.reduceToNat] at h8'
  rw [dif_neg h8]
  unfold Mem.withWord
  dsimp only
  have s1 : Step m (m.noteInput i 8 (by simp only [UInt64.reduceToNat]; omega)) 0 Told :=
    Step.refl.input _ _ _
  generalize hf : Mem.inputWord _ t i _ = sent
  have hsent : sent.toNat = littleEndian ((t.bytes.drop i.toNat).take 8) := by
    rw [← hf]
    exact UInt64.toNat_ofNat_of_lt' (Nat.lt_of_lt_of_le (littleEndian_lt _) (Nat.le_trans
      (Nat.pow_le_pow_right (by decide) (by rw [List.length_take]; exact Nat.min_le_left _ _))
      (by decide)))
  generalize m.noteInput i 8 _ = m1 at s1 ⊢
  have long : ¬ (t.bytes.drop i.toNat).length < 8 := by rw [List.length_drop]; omega
  generalize t.bytes.drop i.toNat = rest at hsent long refused spec
  have both := littleEndian_split (rest.take 8) 4
  rw [List.take_take, List.drop_take, ← hsent] at both
  have l1 := littleEndian_lt (rest.take 4)
  have l2 := littleEndian_lt ((rest.drop 4).take 4)
  have p1 : 256 ^ (rest.take 4).length ≤ 256 ^ 4 :=
    Nat.pow_le_pow_right (by decide) (by rw [List.length_take]; omega)
  simp only [Nat.reduceSub, Nat.reducePow, show min 4 8 = 4 from rfl] at both p1
  have low : ∀ x : UInt64, (x &&& 0xffffffff).toNat = x.toNat % 2 ^ 32 := fun x => by
    rw [UInt64.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod _ 32
  have high : (sent >>> 32).toNat = sent.toNat / 2 ^ 32 := by
    rw [UInt64.toNat_shiftRight]; exact Nat.shiftRight_eq_div_pow _ 32
  have ecrc : crc.toNat = (crc32 body.bytes.toList).toNat := by rw [hcrc]; rfl
  have h1 : sent &&& 0xffffffff = crc ↔
      littleEndian (rest.take 4) = (crc32 body.bytes.toList).toNat := by
    rw [← UInt64.toNat_inj, low, ecrc]; omega
  have h2 : sent >>> 32 = written' &&& 0xffffffff ↔
      littleEndian ((rest.drop 4).take 4) = body.bytes.toList.length % 2 ^ 32 := by
    rw [← UInt64.toNat_inj, low, high, hw', hw, Array.length_toList]; omega
  by_cases hc : sent &&& 0xffffffff = crc
  case neg =>
    rw [if_pos hc]
    exact h.refuse s1 (why := .wrongChecksum) rfl hsize' (refused (by
      rw [checkTrailer, if_neg long, if_pos (fun h => hc (h1.mpr h))]))
  rw [if_neg (fun h => h hc)]
  by_cases hz : sent >>> 32 = written' &&& 0xffffffff
  case neg =>
    rw [if_pos hz]
    exact h.refuse s1 (why := .wrongLength) rfl hsize' (refused (by
      rw [checkTrailer, if_neg long, if_neg (fun h => h (h1.mp hc)), if_pos (fun h => hz (h2.mpr h))]))
  rw [if_neg (fun h => h hz)]
  have e8 : (i + 8).toNat = i.toNat + 8 := toNat_add_of_le (z := n) (by
    simp only [UInt64.reduceToNat]; omega)
  have ew : (m1.now.work 4146).toNat = w :=
    (congrArg UInt64.toNat (s1.same 4146 (by unfold Told; omega))).trans h.words
  have ans : answerOf (answer (m1.setWork usedAt (i + 8) (by decide)) 0).now.work =
      .done (i.toNat + 8) w := by
    rw [← e8, ← ew]; rfl
  refine h.close ((s1.set _ _ _ (.inr rfl)).set _ _ _ (.inl rfl)) ?_ fun hm => ?_
  · rw [ans, Result.upTo, if_neg (by omega), spec]
    rw [checkTrailer, if_neg long, if_neg (fun h => h (h1.mp hc)), if_neg (fun h => h (h2.mp hz)), hw]
    rfl
  · rw [ans] at hm; cases hm

/-! ## One call -/

/-- What is known once the DEFLATE decoder gave back the memory. It used `stream` bytes after the header,
and `m` holds what it left. -/
structure Decoded (t : Input n) (start used' written limit : Nat) (before : Memory)
    (m : Mem n c size) : Prop where
  /-- Its answer. -/
  answer : Inflate.answerOf m.now.work =
    (inflate c.toNat (t.bytes.drop start)).upTo (written + limit)
  /-- It is a known one. -/
  known : m.now.work 3104 = 0 ∨ m.now.work 3104 = 1 ∨ ∃ why, refusalOf (m.now.work 3104) = some why
  /-- The output. -/
  output : ∀ w, (Inflate.answerOf m.now.work).written = some w →
    (∀ p, p < w → m.now.output p = (inflate c.toNat (t.bytes.drop start)).bytes.getD p 0) ∧
      ∀ p, w ≤ p → m.now.output p = before.output p
  /-- The next call can go on. -/
  goes_on : (Inflate.answerOf m.now.work).isMore = true →
    Inflate.state (t.bytes.drop start) c.toNat used' (written + limit) m.now
  /-- What was read back. -/
  backed : ∃ total, Backed written total m.log ∧
    ∀ w, (Inflate.answerOf m.now.work).written = some w → total = w

/-- What the work area holds beside the DEFLATE decoder's part. -/
structure Beside (t : Input n) (start written : Nat) (m : Mem n c size) : Prop where
  /-- The header's length. -/
  place : (m.now.work 4147).toNat = start
  /-- The bytes that were out before the call. -/
  count : (m.now.work 4146).toNat = written
  /-- Their checksum. -/
  crc : m.now.work 4148 =
    (crc32 ((inflate c.toNat (t.bytes.drop start)).bytes.toList.take written)).toUInt64
  /-- The tables. -/
  filled : Crc32.Filled (fun j => m.now.work (3120 + j)) 256

theorem gunzip_eq {input : List UInt8} {capacity start : Nat} (head : headerLength input = .ok start) :
    (gunzip capacity input).bytes = (inflate capacity (input.drop start)).bytes ∧
      ∀ why, (inflate capacity (input.drop start)).ending = .error why →
        (gunzip capacity input).ending = .error why := by
  rw [gunzip, head]
  exact ⟨rfl, fun why h => by simp only [h]; rfl⟩

/-- The new bytes, as the CRC-32 core gets them. -/
theorem new_bytes {bytes : Array UInt8} {output : Nat → UInt8} {old w : Nat} (ho : old ≤ w)
    (hw : w ≤ bytes.size) (h : ∀ p, p < w → output p = bytes.getD p 0) :
    bytes.toList.take old ++ (List.range (w - old)).map (fun k => output (old + k)) =
      bytes.toList.take w := by
  have hl : bytes.toList.length = bytes.size := Array.length_toList
  refine List.ext_getElem (by simp; omega) fun p h1 h2 => ?_
  have hp : p < w := by rw [List.length_take] at h2; omega
  have e : bytes.toList[p]'(by omega) = output p := by
    rw [h p hp]; simp [Array.getD, show p < bytes.size by omega]
  rw [List.getElem_take, e]
  by_cases hlt : p < old
  · rw [List.getElem_append_left (by rw [List.length_take]; omega), List.getElem_take, e]
  · rw [List.getElem_append_right (by rw [List.length_take]; omega)]
    simp only [List.getElem_map, List.getElem_range, List.length_take, hl]
    congr 1; omega

/-- The step from the DEFLATE decoder's answer to this one's, where it did not refuse. `m0` is what it
left, and `m` the same after some loads. -/
theorem summed_ends {t : Input n} (output : Output c) {start used used' written limit : Nat}
    {before : Memory} {m0 m : Mem n c size} {first wide old status : UInt64} (hfirst : first ≤ n)
    (place : first.toNat = start) (head : headerLength t.bytes = .ok start)
    (forward : used ≤ start + used' ∧ start + used' ≤ t.bytes.length)
    (decoded : Decoded t start used' written limit before m0) (beside : Beside t start written m0)
    (least : written ≤ (inflate c.toNat (t.bytes.drop start)).bytes.size)
    (rounds : m0.rounds ≤ 1024 * (start + used' - used) + 2 * min limit (c.toNat - written) + 6400)
    (s0 : Step m0 m 0 (fun _ => False)) (n0 : m.now = m0.now) (hw : m0.now.work 3106 = wide)
    (hold : old.toNat = written) (hstatus : m0.now.work 3104 = status) (h1 : ¬ 1 < status)
    (ho : old ≤ wide ∧ wide ≤ c) :
    let m' := summed t output first status old wide m hfirst ho
    OneCall (gunzip c.toNat t.bytes) state Gzip.budget 4152 t.bytes c.toNat used written limit before
      ⟨answerOf m'.now.work, m'.now, m'.log.reverse, m'.rounds⟩ (start + used') := by
  have hl := t.sized
  have gbytes := (gunzip_eq (capacity := c.toNat) head).1
  obtain ⟨total, backed, full⟩ := decoded.backed
  have hans := Result.says decoded.answer
  have hcap := inflate_size c.toNat (t.bytes.drop start)
  have h1' : ¬ 1 < status.toNat := h1
  -- Bytes came out, `wide` in all.
  have hsome : (Inflate.answerOf m0.now.work).written = some wide.toNat := by
    unfold Inflate.answerOf
    rw [hw, hstatus]
    by_cases h0 : status = 0
    · rw [if_pos h0]; rfl
    · rw [if_neg h0, if_pos (UInt64.toNat_inj.mp (by
        have : status.toNat ≠ 0 := fun h => h0 (UInt64.toNat_inj.mp h)
        simp only [UInt64.reduceToNat]; omega))]; rfl
  have hwide : wide.toNat = min (written + limit) (inflate c.toNat (t.bytes.drop start)).bytes.size :=
    Result.written_upTo (decoded.answer ▸ hsome)
  obtain ⟨out1, out2⟩ := decoded.output _ hsome
  cases full _ hsome
  have hsub : (wide - old).toNat = wide.toNat - written := by
    rw [UInt64.toNat_sub_of_le _ _ ho.1, hold]
  dsimp only
  unfold summed
  simp only [Mem.withWork_eq]
  rw [show (Inflate.usedAt : UInt64).toNat = 3105 from rfl, show (crcAt : UInt64).toNat = 4148 from rfl]
  have s1 : Step m0 (m.noteWork crcAt (by decide)) 0 (fun _ => False) := s0.note _ _
  have n1 : (m.noteWork crcAt (by decide)).now = m0.now := n0
  rw [n0]
  generalize m.noteWork crcAt _ = m1 at s1 n1 ⊢
  rw [Mem.askOutput_eq]
  dsimp only
  have filled : Crc32.Filled (m1.seen tablesBase).work 256 := fun j b hj hb => by
    show m1.now.work _ = _; rw [n1]; exact beside.filled j b hj hb
  rw [beside.crc]
  have value := goOn_value (m1.outputFrom (old) (wide - old))
    ((inflate c.toNat (t.bytes.drop start)).bytes.toList.take written)
    (given _ 0 1024 (m1.seen tablesBase)) filled
  obtain ⟨⟨k, hk, same, hr, _⟩, _⟩ := Crc32.goOn_ends
    (m1.outputFrom (old) (wide - old))
    (crc32 ((inflate c.toNat (t.bytes.drop start)).bytes.toList.take written))
    (given _ 0 1024 (m1.seen tablesBase))
  rw [show (m1.outputFrom (old) (wide - old)).bytes =
      (List.range (wide.toNat - written)).map (fun k => m0.now.output (written + k)) by
    show (List.range (wide - old).toNat).map (fun k => m1.now.output (old.toNat + k)) = _
    rw [hsub, hold, n1],
    new_bytes (by omega) (by omega) out1] at value
  generalize Crc32.goOn _ (m1.outputFrom (old) (wide - old))
    (given _ 0 1024 (m1.seen tablesBase)) = r at value same hr ⊢
  rw [value]
  have hrange : (old).toNat + (wide - old).toNat ≤ c.toNat := by
    rw [hsub, hold]; have : wide.toNat ≤ c.toNat := ho.2; omega
  have r2 : (m1.returned .output (old).toNat (tablesBase : UInt64).toNat r.mem
      (.inr ⟨rfl, hrange⟩) (Nat.zero_le _) (by decide)).rounds = m0.rounds + k := by
    rw [Mem.rounds_returned, hr, s1.rounds]; show m0.rounds + 0 + (0 + k) = _; omega
  have b2 : Backed written wide.toNat (m1.returned .output (old).toNat
      (tablesBase : UInt64).toNat r.mem (.inr ⟨rfl, hrange⟩) (Nat.zero_le _) (by decide)).log :=
    (s1.backed _ _ backed).read (.inr ⟨rfl, by rw [hsub, hold]; omega⟩) r.mem.inside
  have o2 : (m1.returned .output (old).toNat (tablesBase : UInt64).toNat r.mem
      (.inr ⟨rfl, hrange⟩) (Nat.zero_le _) (by decide)).now.output = m0.now.output :=
    (Mem.output_returned_none _ _ _ _ _ _ _ rfl).trans (congrArg _ n1)
  have w2 : ∀ j, (m1.returned .output (old).toNat (tablesBase : UInt64).toNat r.mem
      (.inr ⟨rfl, hrange⟩) (Nat.zero_le _) (by decide)).now.work j = m0.now.work j := fun j =>
    (Mem.work_returned_same _ _ _ _ _ _ same j).trans (congrArg (·.work j) n1)
  generalize m1.returned .output (old).toNat (tablesBase : UInt64).toNat r.mem _ _ _ = m2
    at r2 b2 o2 w2 ⊢
  rw [hsub] at hk
  -- The checksum and the number of bytes are stored.
  have s3 : Step m2 ((m2.setWork crcAt (crc32 ((inflate c.toNat (t.bytes.drop start)).bytes.toList.take
      wide.toNat)).toUInt64 (by decide)).setWork writtenAt wide (by decide)) 0
      (fun j => j = 4146 ∨ j = 4148) := (Step.refl.set _ _ _ (.inr rfl)).set _ _ _ (.inl rfl)
  have c3 : ((m2.setWork crcAt (crc32 ((inflate c.toNat (t.bytes.drop start)).bytes.toList.take
      wide.toNat)).toUInt64 (by decide)).setWork writtenAt wide (by decide)).now.work 4148 =
      (crc32 ((inflate c.toNat (t.bytes.drop start)).bytes.toList.take wide.toNat)).toUInt64 := rfl
  have w3 : ((m2.setWork crcAt (crc32 ((inflate c.toNat (t.bytes.drop start)).bytes.toList.take
      wide.toNat)).toUInt64 (by decide)).setWork writtenAt wide (by decide)).now.work 4146 = wide := rfl
  generalize (m2.setWork crcAt _ _).setWork writtenAt wide _ = m3 at s3 c3 w3 ⊢
  have same3 : ∀ j, j ≠ 4146 → j ≠ 4148 → m3.now.work j = m0.now.work j := fun j h1 h2 =>
    (s3.same j (by omega)).trans (w2 j)
  have closing : Closing t used written wide.toNat limit (start + used') before m3 := by
    refine ⟨forward, ?_, by rw [w3], ?_, s3.backed _ _ b2⟩
    · rw [s3.output, o2, gbytes]; exact ⟨out1, out2⟩
    · rw [s3.rounds, r2]; omega
  by_cases hs : status = 1
  · -- There is more.
    rw [if_pos hs]
    have ea : Inflate.answerOf m0.now.work = .more wide.toNat := by
      rw [Inflate.answerOf, hstatus, if_neg (by rw [hs]; decide), if_pos hs, hw]
    have e : answerOf (answer m3 1).now.work = .more wide.toNat := by
      rw [← w3]; rfl
    rw [ea] at hans
    obtain ⟨h3, h4⟩ := hans
    refine closing.close (Step.refl.set _ _ _ (.inl rfl)) ?_ fun _ => ?_
    · rw [e, Result.upTo, gbytes, if_pos h4, h3]
    · have s4 : Step m3 (answer m3 1) 0 (· = 4144) := Step.refl.set _ _ _ rfl
      have same4 : ∀ j, j ≠ 4144 → j ≠ 4146 → j ≠ 4148 → (answer m3 1).now.work j = m0.now.work j :=
        fun j h1 h2 h3 => (s4.same j h1).trans (same3 j h2 h3)
      refine ⟨start, used', head, by omega, rfl, ?_, ?_, ?_, fun j b hj hb => ?_, ?_⟩
      · rw [same4 _ (by omega) (by omega) (by omega)]; exact beside.place
      · rw [s4.same _ (by omega), w3]; exact h3
      · rw [s4.same _ (by omega), c3, h3]
      · exact (same4 _ (by omega) (by omega) (by omega)).trans (beside.filled j b hj hb)
      · refine Inflate.state_congr (decoded.goes_on (by rw [ea]; rfl)) (fun p _ => ?_) fun j hj =>
          same4 j (by omega) (by omega) (by omega)
        rw [s4.output, s3.output, o2]
  · -- The stream is at its end.
    have h0 : status = 0 := UInt64.toNat_inj.mp (by
      have : (status).toNat ≠ 1 := fun h => hs (UInt64.toNat_inj.mp h)
      simp only [UInt64.reduceToNat]; omega)
    rw [if_neg hs]
    have ea : Inflate.answerOf m0.now.work = .done (m0.now.work 3105).toNat wide.toNat := by
      rw [Inflate.answerOf, hstatus, if_pos h0, hw]
    rw [ea] at hans
    obtain ⟨h2, h3, h4⟩ := hans
    have used_le := inflate_used h4
    rw [List.length_drop, hl] at used_le
    rw [same3 3105 (by omega) (by omega)]
    have e0 := rest_toNat hfirst
    have hu : m0.now.work 3105 ≤ n - first := by
      show (m0.now.work 3105).toNat ≤ (n - first).toNat; omega
    rw [dif_pos hu]
    have s4 : Step m3 (m3.noteWork Inflate.usedAt (by decide)) 0 (fun _ => False) := Step.refl.note _ _
    have closing : Closing t used written wide.toNat limit (start + used') before
        (m3.noteWork Inflate.usedAt (by decide)) :=
      ⟨closing.forward, closing.output, closing.words, closing.rounds, s4.backed _ _ closing.backed⟩
    refine trailer_ends closing _ ?_ head h4 h2 h3 rfl ?_
    · rw [toNat_add_of_le (z := n) (by omega), place]
    · rw [h3, List.take_of_length_le (Nat.le_of_eq Array.length_toList)]

theorem checked_ends {t : Input n} (output : Output c) {start used used' written limit : Nat}
    {before : Memory} {m : Mem n c size} {first : UInt64} (hfirst : first ≤ n)
    (place : first.toNat = start) (head : headerLength t.bytes = .ok start)
    (forward : used ≤ start + used' ∧ start + used' ≤ t.bytes.length)
    (decoded : Decoded t start used' written limit before m) (beside : Beside t start written m)
    (least : written ≤ (inflate c.toNat (t.bytes.drop start)).bytes.size)
    (rounds : m.rounds ≤ 1024 * (start + used' - used) + 2 * min limit (c.toNat - written) + 6400) :
    let m' := checked t output first m hfirst
    OneCall (gunzip c.toNat t.bytes) state Gzip.budget 4152 t.bytes c.toNat used written limit before
      ⟨answerOf m'.now.work, m'.now, m'.log.reverse, m'.rounds⟩ (start + used') := by
  have hl := t.sized
  obtain ⟨gbytes, gend⟩ := gunzip_eq (capacity := c.toNat) head
  obtain ⟨total, backed, full⟩ := decoded.backed
  have hans := Result.says decoded.answer
  have hcap := inflate_size c.toNat (t.bytes.drop start)
  dsimp only
  unfold checked
  simp only [Mem.withWork_eq, Mem.now_noteWork]
  rw [show (Inflate.statusAt : UInt64).toNat = 3104 from rfl,
    show (Inflate.writtenAt : UInt64).toNat = 3106 from rfl,
    show (writtenAt : UInt64).toNat = 4146 from rfl]
  by_cases h1 : 1 < m.now.work 3104
  · -- It refused, and so does gzip.
    rw [if_pos h1]
    have h1' : 1 < (m.now.work 3104).toNat := h1
    obtain ⟨why, hwhy⟩ := (decoded.known.resolve_left fun h => by rw [h] at h1'; cases h1').resolve_left
      fun h => by rw [h] at h1'; exact absurd h1' (by decide)
    have ea : Inflate.answerOf m.now.work = .refused why := by
      rw [Inflate.answerOf, if_neg (fun e => by rw [e] at hwhy; cases hwhy),
        if_neg (fun e => by rw [e] at hwhy; cases hwhy), hwhy]; rfl
    rw [ea] at hans
    have hans : (inflate c.toNat (t.bytes.drop start)).bytes.size ≤ written + limit ∧ _ := hans
    have e : answerOf (answer (m.noteWork Inflate.statusAt (by decide)) (m.now.work 3104)).now.work =
      .refused why := answerOf_refused hwhy
    have s : Step m (answer (m.noteWork Inflate.statusAt (by decide)) (m.now.work 3104)) 0 Told :=
      (Step.refl.note _ _).set _ _ _ (.inl rfl)
    refine ⟨forward, ?_, fun w hw => ?_, fun hm => ?_, ?_, fun a ha => ?_, total, ?_, fun w hw => ?_⟩
    · show answerOf _ = _
      rw [e, Result.upTo, gbytes, if_neg (by omega), gend _ hans.2]
    · rw [show (Outcome.answer _) = _ from e] at hw; cases hw
    · rw [show (Outcome.answer _) = _ from e] at hm; cases hm
    · show Mem.rounds _ ≤ _
      rw [s.rounds]; simp only [Gzip.budget]; omega
    · exact hl ▸ Mem.inside _ a (List.mem_reverse.mp ha)
    · show Backed _ _ (List.reverse (List.reverse _))
      rw [List.reverse_reverse]; exact s.backed _ _ backed
    · rw [show (Outcome.answer _) = _ from e] at hw; cases hw
  rw [if_neg h1]
  have h1' : ¬ 1 < (m.now.work 3104).toNat := h1
  have ho : m.now.work 4146 ≤ m.now.work 3106 ∧ m.now.work 3106 ≤ c := by
    have hsome : (Inflate.answerOf m.now.work).written = some (m.now.work 3106).toNat := by
      unfold Inflate.answerOf
      by_cases h0 : m.now.work 3104 = 0
      · rw [if_pos h0]; rfl
      · rw [if_neg h0, if_pos (UInt64.toNat_inj.mp (by
          have : (m.now.work 3104).toNat ≠ 0 := fun h => h0 (UInt64.toNat_inj.mp h)
          simp only [UInt64.reduceToNat]; omega))]; rfl
    have hwide : (m.now.work 3106).toNat =
        min (written + limit) (inflate c.toNat (t.bytes.drop start)).bytes.size :=
      Result.written_upTo (decoded.answer ▸ hsome)
    constructor
    · show (m.now.work 4146).toNat ≤ (m.now.work 3106).toNat; rw [beside.count, hwide]; omega
    · show (m.now.work 3106).toNat ≤ c.toNat; rw [hwide]; omega
  rw [dif_pos ho]
  exact summed_ends output hfirst place head forward decoded beside least rounds
    (((Step.refl.note _ _).note _ _).note _ _) rfl rfl beside.count rfl h1 ho

/-- The same for the place that the work area names. `m` is as below, and `m1` the same after some
loads. -/
theorem stream_ends (t : Input n) (hs : n.toNat < 2 ^ 63) (hs' : c.toNat < 2 ^ 63) (output : Output c)
    (first : Bool) (limit : UInt64) {start used used' written : Nat} {before : Memory}
    {m m1 : Mem n c size} (head : headerLength t.bytes = .ok start)
    (inside : start ≤ t.bytes.length) (forward : used ≤ start + used')
    (beside : Beside t start written m)
    (starts : Starts Inflate.state first (t.bytes.drop start) c.toNat used' written (m.seen 0))
    (same : m.now.output = before.output) (backed : Backed written written m.log)
    (rounds : m.rounds ≤ 1024 * (start + used' - used) + 300) (s1 : Step m m1 0 (fun _ => False))
    (n1 : m1.now = m.now) {place : UInt64} (hplace : place.toNat = start) (hfirst : place ≤ n) :
    let m' := stream (if first then 1 else 0) limit t output place m1 hfirst
    ∃ used'', OneCall (gunzip c.toNat t.bytes) state Gzip.budget 4152 t.bytes c.toNat used written
      limit.toNat before ⟨answerOf m'.now.work, m'.now, m'.log.reverse, m'.rounds⟩ used'' := by
  have hl := t.sized
  have e0 := rest_toNat hfirst
  dsimp only
  unfold stream
  rw [Mem.lendInput_eq]
  have hbytes : (Mem.inputFrom t place (n - place) (Nat.le_of_eq e0)).bytes = t.bytes.drop start := by
    show (t.bytes.drop place.toNat).take (n - place).toNat = _
    rw [hplace]; exact List.take_of_length_le (by rw [List.length_drop]; omega)
  have hseen : m1.seen 0 = m.seen 0 := by unfold Mem.seen; rw [n1]
  have hbefore := Inflate.decode_before (if first then 1 else 0) limit
    (Mem.inputFrom t place (n - place) (Nat.le_of_eq e0)) output (given _ c Codes.size (m1.seen 0))
  obtain ⟨_, ⟨used2, one⟩, known⟩ := Inflate.decode_does (used := used') (written := written)
    (before := m1.seen 0) (Mem.inputFrom t place (n - place) (Nat.le_of_eq e0)) (by omega) hs' output
    first limit (by rw [hbytes, hseen]; exact starts)
  rw [hbytes] at one
  generalize Inflate.decode (if first then 1 else 0) limit (Mem.inputFrom t place (n - place) _) output
    (given _ c Codes.size (m1.seen 0)) = r at hbefore one known ⊢
  replace hbefore : r.before = m1.seen 0 := hbefore
  have least : written ≤ (inflate c.toNat (t.bytes.drop start)).bytes.size := by
    cases first with
    | true => rw [starts.2]; exact Nat.zero_le _
    | false => exact Inflate.state_written starts
  have o2 : (m1.returned .input place.toNat (0 : UInt64).toNat r (.inl ⟨rfl, Nat.le_of_eq e0⟩)
      (Nat.le_refl _) (by decide)).now.output = r.now.output :=
    Mem.output_returned _ _ _ _ _ _ _ hbefore
  have w2 : ∀ j, (m1.returned .input place.toNat (0 : UInt64).toNat r (.inl ⟨rfl, Nat.le_of_eq e0⟩)
      (Nat.le_refl _) (by decide)).now.work j = r.now.work j := fun j => by
    have h := Mem.work_returned m1 .input place.toNat r (.inl ⟨rfl, Nat.le_of_eq e0⟩)
      (Nat.le_refl _) (by decide) hbefore rfl j
    rwa [show (0 : UInt64).toNat + j = j from Nat.zero_add j] at h
  have x2 : ∀ j, 3120 ≤ j → (m1.returned .input place.toNat (0 : UInt64).toNat r
      (.inl ⟨rfl, Nat.le_of_eq e0⟩) (Nat.le_refl _) (by decide)).now.work j = m.now.work j := fun j hj =>
    (Mem.work_returned_other _ _ _ _ _ _ _ (.inr (by
      show 0 + 3120 ≤ j; omega))).trans (congrArg (·.work j) n1)
  have r2 : (m1.returned .input place.toNat (0 : UInt64).toNat r (.inl ⟨rfl, Nat.le_of_eq e0⟩)
      (Nat.le_refl _) (by decide)).rounds = m.rounds + r.rounds := by
    rw [Mem.rounds_returned, s1.rounds]; rfl
  obtain ⟨total, b, full⟩ := one.backed
  have b2 : Backed written total (m1.returned .input place.toNat (0 : UInt64).toNat r
      (.inl ⟨rfl, Nat.le_of_eq e0⟩) (Nat.le_refl _) (by decide)).log :=
    (s1.backed _ _ backed).append ((List.reverse_reverse r.log ▸ b).placed _ _)
  generalize m1.returned .input place.toNat (0 : UInt64).toNat r _ _ _ = m2 at o2 w2 x2 r2 b2 ⊢
  have ework : m2.now.work = r.now.work := funext w2
  have enow : m2.now = r.now := by
    cases h : m2.now; cases h' : r.now
    rw [h, h'] at o2 ework; cases o2; cases ework; rfl
  have ⟨f1, f2⟩ := one.forward
  rw [List.length_drop] at f2
  have paid := one.rounds
  simp only [Inflate.spent] at paid
  refine ⟨start + used2, checked_ends (limit := limit.toNat) output hfirst hplace head
    ⟨by omega, by omega⟩ ⟨?_, ?_, ?_, ?_, total, b2, ?_⟩ ⟨?_, ?_, ?_, fun j b hj hb => ?_⟩ least ?_⟩
  · rw [enow]; exact one.answer
  · rw [enow]; exact known
  · rw [enow]
    intro w hw
    have h := one.output w hw
    refine ⟨h.1, fun p hp => (h.2 p hp).trans ?_⟩
    show (m1.seen 0).output p = _
    rw [hseen]; exact congrFun same p
  · rw [enow]; exact one.goes_on
  · rw [enow]; exact full
  · rw [x2 _ (by omega)]; exact beside.place
  · rw [x2 _ (by omega)]; exact beside.count
  · rw [x2 _ (by omega)]; exact beside.crc
  · exact (x2 _ (by omega)).trans (beside.filled j b hj hb)
  · omega

/-- **The stream and the trailer.** `m` is what the first call has after the header, or a later one at its
start. -/
theorem body_ends (t : Input n) (hs : n.toNat < 2 ^ 63) (hs' : c.toNat < 2 ^ 63) (output : Output c)
    (first : Bool) (limit : UInt64) {start used used' written : Nat} {before : Memory}
    {m : Mem n c size} (head : headerLength t.bytes = .ok start)
    (inside : start ≤ t.bytes.length) (forward : used ≤ start + used')
    (status : m.now.work 4144 = going) (beside : Beside t start written m)
    (starts : Starts Inflate.state first (t.bytes.drop start) c.toNat used' written (m.seen 0))
    (same : m.now.output = before.output) (backed : Backed written written m.log)
    (rounds : m.rounds ≤ 1024 * (start + used' - used) + 300) :
    let m' := body (if first then 1 else 0) limit t output m
    ∃ used'', OneCall (gunzip c.toNat t.bytes) state Gzip.budget 4152 t.bytes c.toNat used written
      limit.toNat before ⟨answerOf m'.now.work, m'.now, m'.log.reverse, m'.rounds⟩ used'' := by
  have hl := t.sized
  dsimp only
  unfold body withPlace
  simp only [Mem.withWork_eq, Mem.now_noteWork]
  have hplace := beside.place
  have hfirst : m.now.work 4147 ≤ n := by
    show (m.now.work 4147).toNat ≤ n.toNat; rw [hplace]; omega
  rw [show (statusAt : UInt64).toNat = 4144 from rfl, show (startAt : UInt64).toNat = 4147 from rfl,
    if_neg (fun h => h status), dif_pos hfirst]
  exact stream_ends t hs hs' output first limit head inside forward beside starts same backed rounds
    ((Step.refl.note _ _).note _ _) rfl hplace hfirst

/-- **One call.** -/
theorem call_does (t : Input n) (hs : n.toNat < 2 ^ 63) (hs' : c.toNat < 2 ^ 63) (output : Output c)
    (first : Bool) (limit : UInt64) {used written : Nat} {before : Memory}
    (h : Starts state first t.bytes c.toNat used written before) :
    let m := call n c (if first then 1 else 0) limit t output (given n c size before)
    ∃ used', OneCall (gunzip c.toNat t.bytes) state Gzip.budget 4152 t.bytes c.toNat used written
      limit.toNat before ⟨answerOf m.now.work, m.now, m.log.reverse, m.rounds⟩ used' := by
  have hl := t.sized
  dsimp only
  unfold call Mem.after
  cases first with
  | false =>
    rw [if_neg (by decide)]
    obtain ⟨start, used', head, inside, rfl, h1, h2, h3, h4, h5⟩ := h
    exact body_ends t hs hs' output false limit (used := start + used') head inside (Nat.le_refl _)
      (m := answer (given n c size before) going) rfl ⟨h1, h2, h3, fun j b hj hb => (if_neg (show ¬ _ = 4144 by omega)).trans (h4 j b hj hb)⟩
      (Inflate.state_congr h5 (fun _ _ => rfl) fun j _ => by
        show (if (0 : UInt64).toNat + j = 4144 then _ else before.work ((0 : UInt64).toNat + j)) = _
        rw [show (0 : UInt64).toNat + j = j from Nat.zero_add j, if_neg (by omega)])
      rfl ((Backed.nil written).other _ (by simp)) (by show 0 ≤ _; omega)
  | true =>
    rw [if_pos (by decide)]
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨o1, r1, b1, w1, w2, filled⟩ := prepare_ends (c := c) t before
    generalize prepare t (given n c size before) = m1 at o1 r1 b1 w1 w2 filled ⊢
    obtain ⟨k, s, h⟩ := header_ends t filled
    generalize header t m1 = m2 at s h ⊢
    have hr := s.rounds
    have b2 := s.backed _ _ b1
    cases head : headerLength t.bytes with
    | ok start =>
      rw [head] at h
      obtain ⟨h1, h2, h3, h4⟩ := h
      refine body_ends t hs hs' output true limit (used := 0) (used' := 0) (start := start) head
        (by omega) (Nat.zero_le _) h1 ⟨h2, ?_, ?_, fun j b hj hb => ?_⟩ ⟨rfl, rfl⟩ (s.output.trans o1)
        b2 (by omega)
      · rw [s.same _ (by unfold Changed; omega), w1]; rfl
      · rw [s.same _ (by unfold Changed; omega), w2, List.take_zero]; decide
      · exact (s.same _ (by unfold Changed; omega)).trans (filled j b hj hb)
    | error why =>
      rw [head] at h
      obtain ⟨h1, h2⟩ := h
      have spec : gunzip c.toNat t.bytes = ⟨#[], .error why⟩ := by rw [gunzip, head]
      have e : body 1 limit t output m2 = m2.noteWork statusAt (by decide) := by
        unfold body withPlace
        rw [Mem.withWork_eq]
        exact if_pos fun e => by
          rw [show m2.now.work 4144 = going from e] at h1; cases h1
      rw [e]
      have ans : answerOf (m2.noteWork statusAt (by decide)).now.work = .refused why :=
        answerOf_refused h1
      refine ⟨t.bytes.length, ⟨Nat.zero_le _, Nat.le_refl _⟩, ?_, fun w hw => ?_, fun hm => ?_, ?_,
        fun a ha => ?_, 0, ?_, fun w hw => ?_⟩
      · show answerOf _ = _
        rw [ans, spec]; rfl
      · rw [show (Outcome.answer _) = _ from ans] at hw; cases hw
      · rw [show (Outcome.answer _) = _ from ans] at hm; cases hm
      · show m2.rounds ≤ _
        simp only [Gzip.budget]; omega
      · exact hl ▸ Mem.inside _ a (List.mem_reverse.mp ha)
      · show Backed _ _ (List.reverse (List.reverse _))
        rw [List.reverse_reverse]; exact b2.other _ (by simp)
      · rw [show (Outcome.answer _) = _ from ans] at hw; cases hw

end Core.Gzip

open Core Core.Gzip

/-- The core that runs, as its caller sees it. The sizes that no caller can hand over are the
only thing it does not pass on. -/
def gunzipDecoder : Decoder where
  workWords := 4152
  call first input capacity limit before :=
    if h : input.length < 2 ^ 63 ∧ capacity < 2 ^ 63 then
      let m := Core.Gzip.call (.ofNat input.length) (.ofNat capacity) (if first then 1 else 0)
        (.ofNat limit) ⟨input, (UInt64.toNat_ofNat_of_lt' (Nat.lt_trans h.1 (by decide))).symm⟩ ⟨#[]⟩
        (given _ _ _ before)
      ⟨answerOf m.now.work, m.now, m.log.reverse, m.rounds⟩
    else ⟨.refused .truncated, before, [], 0⟩

theorem gunzipDecoder_eachCall : EachCall gunzipDecoder gunzip Gzip.budget state := by
  intro first input capacity limit used written before hf hs
  have en : (UInt64.ofNat input.length).toNat = input.length :=
    UInt64.toNat_ofNat_of_lt' (Nat.lt_trans hf.1 (by decide))
  have ec : (UInt64.ofNat capacity).toNat = capacity :=
    UInt64.toNat_ofNat_of_lt' (Nat.lt_trans hf.2.1 (by decide))
  have el : (UInt64.ofNat limit).toNat = limit :=
    UInt64.toNat_ofNat_of_lt' (hf.2.2 limit (.head _))
  simp only [gunzipDecoder, dif_pos (And.intro hf.1 hf.2.1)]
  have := call_does (c := .ofNat capacity) (written := written) ⟨input, en.symm⟩
    (by rw [en]; exact hf.1) (by rw [ec]; exact hf.2.1) ⟨#[]⟩ first (.ofNat limit)
    (by rw [ec]; exact hs)
  rw [ec, el] at this
  exact this

/-- **The core that runs keeps every promise.** -/
theorem gunzip_keeps : Gzip.Promise gunzipDecoder := by
  refine keeps_of_eachCall gunzip_size gunzipDecoder_eachCall ?_
  intro first input capacity limit before hf
  simp only [gunzipDecoder, dif_pos (And.intro hf.1 hf.2.1)]
  have h := (Core.Gzip.call (.ofNat input.length) (.ofNat capacity) (if first then 1 else 0)
    (.ofNat limit) ⟨input, (UInt64.toNat_ofNat_of_lt' (Nat.lt_trans hf.1 (by decide))).symm⟩ ⟨#[]⟩
    (given _ _ _ before)).honest
  rw [call_before _ _ _ _ _ _ _ _ rfl] at h
  exact ⟨fun p hp => (h.1 p hp).imp fun _ ⟨a, b⟩ => ⟨List.mem_reverse.mpr a, b⟩,
    fun i hi => (h.2 i hi).imp fun _ ⟨a, b⟩ => ⟨List.mem_reverse.mpr a, b⟩⟩

end LeanGz
