-- SPDX-License-Identifier: MIT
import LeanGz.Core.Gzip
import LeanGz.Refinement.Crc32
import LeanGz.Refinement.Lending
import LeanGz.Refinement.Matches

/-!
# The gzip header

`header_ends`: the core reads the header as `headerLength` does, and its work is paid for by the bytes
that it reads.
-/

namespace LeanGz.Core.Gzip

open Codes (Step)
open Inflate (refusalOf going)

variable {n c : UInt64}

/-- The words that reading the header changes. -/
def Changed (j : Nat) : Prop := j = 4144 ∨ j = 4147

/-- What a step of the header leaves, where `e` is what the specification says of the steps so far. A byte
of input pays for `f` rounds. -/
def Place (m0 m : Mem n c size) (f : Nat) (e : Except Refusal Nat) : Prop :=
  ∃ k, Step m0 m k Changed ∧ match e with
    | .ok i => m.now.work 4144 = going ∧ (m.now.work 4147).toNat = i ∧ i ≤ n.toNat ∧ k ≤ f * i
    | .error why => refusalOf (m.now.work 4144) = some why ∧ k ≤ f * n.toNat

variable {m0 m : Mem n c size} {k f : Nat}

theorem refuse (h : Step m0 m k Changed) (hk : k ≤ f * n.toNat) {status : UInt64} {why : Refusal}
    (hw : refusalOf status = some why) : Place m0 (answer m status) f (.error why) :=
  ⟨k, h.set _ _ _ (.inl rfl), hw, hk⟩

theorem advance (h : Step m0 m k Changed) (going : m.now.work 4144 = going) {i : UInt64} {j : Nat}
    (e : i.toNat = j) (hi : j ≤ n.toNat) (hk : k ≤ f * j) :
    Place m0 (m.setWork startAt i (by decide)) f (.ok j) :=
  ⟨k, h.set _ _ _ (.inr rfl), going, e, hi, hk⟩

/-- Going on from the place that a step left. -/
theorem withPlace_ends {e : Except Refusal Nat} (h : Place m0 m f e) {f' : Nat} (hf : f ≤ f')
    {next : (i : UInt64) → i ≤ n → Mem n c size → Mem n c size} {g : Nat → Except Refusal Nat}
    (step : ∀ i hi m' k, Step m0 m' k Changed → m'.now.work 4144 = going → k ≤ f * i.toNat →
      Place m0 (next i hi m') f' (g i.toNat)) :
    Place m0 (withPlace m next) f' (e >>= g) := by
  obtain ⟨k, hs, h⟩ := h
  unfold withPlace
  simp only [Mem.withWork_eq, Mem.now_noteWork]
  rw [show (statusAt : UInt64).toNat = 4144 from rfl, show (startAt : UInt64).toNat = 4147 from rfl]
  cases e with
  | error why =>
    rw [if_pos (fun e => by rw [e] at h; cases h.1)]
    exact ⟨k, hs.note _ _, h.1, Nat.le_trans h.2 (Nat.mul_le_mul_right _ hf)⟩
  | ok i =>
    obtain ⟨h1, h2, h3, h4⟩ := h
    subst h2
    rw [if_neg (fun h => h h1), dif_pos (show m.now.work 4147 ≤ n from h3)]
    exact step _ _ _ k ((hs.note _ _).note _ _) h1 h4

/-- Two bytes. -/
theorem withPair_ends {α : Type} (t : Input n) (i : UInt64) (m : Mem n c size) (h) (next : UInt64 → Mem n c size → α) :
    ∃ v m', withPair t i m h next = next v m' ∧
      v.toNat = littleEndian ((t.bytes.drop i.toNat).take 2) ∧ m'.now = m.now ∧
      ∀ m0 k (s : Nat → Prop), Step m0 m k s → Step m0 m' k s := by
  refine ⟨_, _, rfl, ?_, rfl, fun _ _ _ hs => (hs.input _ _ _).input _ _ _⟩
  have hl := t.sized
  show ((t.bytes.getD i.toNat 0).toUInt64 + ((t.bytes.getD (i + 1).toNat 0).toUInt64 <<< 8)).toNat = _
  rw [next_toNat h, List.drop_eq_getElem_cons (by omega), List.drop_eq_getElem_cons (by omega)]
  simp only [List.take_succ_cons, List.take_zero, littleEndian]
  rw [← List.getElem_eq_getD (h := by omega), ← List.getElem_eq_getD (h := by omega)]
  have h1 := t.bytes[i.toNat].toNat_lt
  have h2 := t.bytes[i.toNat + 1].toNat_lt
  rw [UInt64.toNat_add, UInt64.toNat_shiftLeft, Nat.shiftLeft_eq]
  simp only [UInt8.toNat_toUInt64, UInt64.reduceToNat, Nat.reduceMod, Nat.reducePow]
  omega

theorem few {i x : UInt64} (hi : i ≤ n) : (n - i < x) ↔ n.toNat < i.toNat + x.toNat := by
  have := rest_toNat hi
  show (n - i).toNat < x.toNat ↔ _
  omega

theorem skipExtra_ends (t : Input n) {e : Except Refusal Nat}
    (h : Place m0 m 1 e) :
    Place m0 (skipExtra t m) 1 (e >>= LeanGz.skipExtra true t.bytes) := by
  have hl := t.sized
  refine withPlace_ends h (Nat.le_refl _) fun i hi m' k s hg hk => ?_
  have hi' : i.toNat ≤ n.toNat := hi
  rw [LeanGz.skipExtra, if_pos rfl]
  dsimp only
  by_cases h2 : n - i < 2
  · have h2' := (few hi).mp h2
    simp only [UInt64.reduceToNat] at h2'
    rw [dif_pos h2, if_pos (.inl (by omega))]
    exact refuse s (by omega) rfl
  · have h2' := two_left hi h2
    rw [dif_neg h2]
    obtain ⟨v, m2, e2, hv, hn, hstep⟩ := withPair_ends t i m' (two_left hi h2) fun length m =>
      if n - i - 2 < length then answer m 2 else m.setWork startAt (i + 2 + length) (by decide)
    rw [e2]
    have s := hstep _ _ _ s
    have hv' : v.toNat < 65536 := by
      rw [hv]; exact Nat.lt_of_lt_of_le (littleEndian_lt _) (Nat.le_trans
        (Nat.pow_le_pow_right (by decide) (by rw [List.length_take]; exact Nat.min_le_left _ _))
        (by decide))
    have e0 := rest_toNat hi
    have e1 : (n - i - 2).toNat = n.toNat - i.toNat - 2 := by
      rw [UInt64.toNat_sub_of_le _ _ (show (2 : UInt64).toNat ≤ (n - i).toNat by
        simp only [UInt64.reduceToNat]; omega)]
      simp only [UInt64.reduceToNat]; omega
    rw [← hv]
    by_cases h3 : n - i - 2 < v
    · have h3' : (n - i - 2).toNat < v.toNat := h3
      rw [if_pos h3, if_pos (.inr (by omega))]
      exact refuse s (by omega) rfl
    · have h3' : ¬ (n - i - 2).toNat < v.toNat := h3
      rw [if_neg h3, if_neg (by omega)]
      refine advance s ((congrArg (·.work 4144) hn).trans hg) ?_ (by omega) (by omega)
      have a : (i + 2).toNat = i.toNat + 2 := toNat_add_of_le (z := n) h2'
      rw [toNat_add_of_le (z := n) (by omega), a]

theorem skipText_ends (t : Input n) {e : Except Refusal Nat} (h : Place m0 m 1 e) :
    Place m0 (skipText t m) 1 (e >>= LeanGz.skipText true t.bytes) := by
  have hl := t.sized
  refine withPlace_ends h (Nat.le_refl _) fun i hi m' k s hg hk => ?_
  have hi' : i.toNat ≤ n.toNat := hi
  refine loop_rule (fun left j _ _ _ m => j.toNat + left.toNat = n.toNat ∧ i.toNat ≤ j.toNat ∧
      Step m0 m (k + (j.toNat - i.toNat)) Changed ∧ m.now.work 4144 = going ∧
      LeanGz.skipText true t.bytes i.toNat = LeanGz.skipText true t.bytes j.toNat)
    (fun m => Place m0 m 1 (LeanGz.skipText true t.bytes i.toNat)) ?_ ?_ (rest_toNat hi)
    ⟨rest_toNat hi, Nat.le_refl _, s.cast (by omega), hg, rfl⟩
  · rintro left j _ _ _ m h0 _ ⟨h1, h2, hs, hg, hj⟩
    have e := toNat_pred h0
    have e1 : (j + 1).toNat = j.toNat + 1 :=
      toNat_add_of_le (z := n) (by simp only [UInt64.reduceToNat]; omega)
    have hlt : j.toNat < t.bytes.length := by omega
    have byte : (t.bytes.getD j.toNat 0).toUInt64 = 0 ↔ t.bytes[j.toNat] = 0 := by
      rw [← List.getElem_eq_getD (h := hlt)]
      constructor
      · intro h
        have := congrArg UInt64.toNat h
        exact UInt8.toNat_inj.mp this
      · intro h; rw [h]; rfl
    have s1 := (hs.tick.input j 1 (by simp only [UInt64.reduceToNat]; omega)).cast
      (show _ = k + (j.toNat + 1 - i.toNat) by omega)
    rw [LeanGz.skipText, LeanGz.skipText, if_pos rfl, if_pos rfl, List.drop_eq_getElem_cons hlt,
      List.idxOf?_cons] at hj
    unfold Mem.withByte
    dsimp only
    rw [show (Mem.inputByte _ t j _) = (t.bytes.getD j.toNat 0).toUInt64 from rfl]
    by_cases hb : t.bytes[j.toNat] = 0
    · rw [if_pos (byte.mpr hb)]
      rw [if_pos (by simpa using hb)] at hj
      dsimp only
      rw [show LeanGz.skipText true t.bytes i.toNat = .ok (j.toNat + 1) from hj]
      exact advance s1 hg e1 (by omega) (by omega)
    · rw [if_neg (fun h => hb (byte.mp h))]
      rw [if_neg (by simpa using hb)] at hj
      refine ⟨by omega, by omega, s1.cast (by omega), hg, ?_⟩
      rw [e1]
      refine (show LeanGz.skipText true t.bytes i.toNat = _ from hj).trans ?_
      rw [LeanGz.skipText, if_pos rfl]
      cases (t.bytes.drop (j.toNat + 1)).idxOf? 0 with
      | none => rfl
      | some x => simp only [Option.map_some]; congr 1; omega
  · rintro j _ _ _ m _ ⟨h1, h2, hs, hg, hj⟩
    simp only [UInt64.toNat_zero, Nat.add_zero] at h1
    rw [hj, LeanGz.skipText, if_pos rfl, List.drop_eq_nil_of_le (by omega)]
    exact refuse hs (by omega) rfl

/-- What the CRC-32 core answers for some bytes. -/
theorem goOn_value {size : UInt64} (t : Input size) (done : List UInt8) (m : Mem size 0 1024)
    (filled : Crc32.Filled m.now.work 256) :
    (Crc32.goOn (crc32 done).toUInt64 t m).value = (crc32 (done ++ t.bytes)).toUInt64 := by
  rw [(Crc32.goOn_ends t (crc32 done) m).2 filled]
  simp only [crc32, UInt32.not_not, List.foldl_append]

theorem skipChecksum_ends (t : Input n) {e : Except Refusal Nat}
    (filled : Crc32.Filled (fun j => m0.now.work (3120 + j)) 256) (h : Place m0 m 1 e) :
    Place m0 (skipChecksum t m) 2 (e >>= LeanGz.skipChecksum true t.bytes) := by
  have hl := t.sized
  refine withPlace_ends h (by decide) fun i hi m' k s hg hk => ?_
  have hi' : i.toNat ≤ n.toNat := hi
  rw [LeanGz.skipChecksum, if_pos rfl]
  by_cases h2 : n - i < 2
  · have h2' := (few hi).mp h2
    simp only [UInt64.reduceToNat] at h2'
    rw [dif_pos h2, if_pos (by omega)]
    exact refuse s (by omega) rfl
  · have h2' := two_left hi h2
    rw [dif_neg h2, if_neg (by omega), Mem.askInput_eq]
    dsimp only
    have filled' : Crc32.Filled (m'.seen tablesBase).work 256 := fun j b hj hb =>
      (s.same _ (by
        rw [show (tablesBase : UInt64).toNat = 3120 from rfl]; unfold Changed; omega)).trans
        (filled j b hj hb)
    have value := goOn_value (Mem.inputFrom t 0 i (by simp only [UInt64.reduceToNat]; omega)) []
      (given i 0 1024 (m'.seen tablesBase)) filled'
    obtain ⟨⟨k', hk', same, rounds, _⟩, _⟩ := Crc32.goOn_ends
      (Mem.inputFrom t 0 i (by simp only [UInt64.reduceToNat]; omega)) (crc32 [])
      (given i 0 1024 (m'.seen tablesBase))
    rw [show (crc32 []).toUInt64 = 0 from by decide] at value same rounds
    generalize Crc32.goOn 0 (Mem.inputFrom t 0 i _) (given i 0 1024 (m'.seen tablesBase)) = r
      at value same rounds ⊢
    have s2 := (s.trans (Mem.returned_asked m' (0 : UInt64).toNat r.mem (.inl ⟨rfl, by
      simp only [UInt64.reduceToNat]; omega⟩) (Nat.zero_le _) (by decide) same Changed)).cast
      (show _ = k + k' by rw [rounds]; show k + (0 + k') = _; omega)
    have hg2 : (m'.returned .input (0 : UInt64).toNat (tablesBase : UInt64).toNat r.mem (.inl ⟨rfl, by
      simp only [UInt64.reduceToNat]; omega⟩) (Nat.zero_le _) (by decide)).now.work 4144 = going :=
      (Mem.work_returned_other _ _ _ _ _ _ _ (.inr (by decide))).trans hg
    generalize m'.returned .input (0 : UInt64).toNat (tablesBase : UInt64).toNat r.mem _ _ _ = m2 at s2 hg2 ⊢
    obtain ⟨v, m3, e3, hv, hn, hstep⟩ := withPair_ends t i m2 (two_left hi h2) fun sent m =>
      if sent = r.value &&& 0xffff then m.setWork startAt (i + 2) (by decide) else answer m 3
    rw [e3]
    have s3 := hstep _ _ _ s2
    have hc : (r.value &&& 0xffff).toNat = (crc32 (t.bytes.take i.toNat)).toNat % 2 ^ 16 := by
      rw [value, UInt64.toNat_and]
      refine (Nat.and_two_pow_sub_one_eq_mod _ 16).trans ?_
      rfl
    rw [← hv, ← hc]
    by_cases h3 : v = r.value &&& 0xffff
    · rw [if_pos h3, if_pos (congrArg _ h3)]
      exact advance s3 ((congrArg (·.work 4144) hn).trans hg2) (toNat_add_of_le (z := n) h2') h2'
        (by omega)
    · rw [if_neg h3, if_neg fun h => h3 (UInt64.toNat_inj.mp h)]
      exact refuse s3 (by omega) rfl

/-! ## All of it -/

/-- The first eight bytes, as the core and as the specification look at them. -/
theorem first_bytes {first : UInt64} {bytes : List UInt8} (hl : 10 ≤ bytes.length)
    (h : first.toNat = littleEndian (bytes.take 8)) :
    (first &&& 0xffffff = 0x088b1f ↔ bytes.take 3 = [0x1f, 0x8b, 8]) ∧
      ((first >>> 24) &&& 255).toNat = (bytes.getD 3 0).toNat := by
  match bytes, hl with
  | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest, _ =>
  simp only [List.take_succ_cons, List.take_zero, littleEndian, List.getD_cons_succ,
    List.getD_cons_zero] at h ⊢
  have h0 := b0.toNat_lt
  have h1 := b1.toNat_lt
  have h2 := b2.toNat_lt
  have h3 := b3.toNat_lt
  have low : (first &&& 0xffffff).toNat = first.toNat % 2 ^ 24 := by
    rw [UInt64.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod _ 24
  have high : ((first >>> 24) &&& 255).toNat = first.toNat / 2 ^ 24 % 2 ^ 8 := by
    rw [UInt64.toNat_and, UInt64.toNat_shiftRight, ← Nat.shiftRight_eq_div_pow]
    exact Nat.and_two_pow_sub_one_eq_mod _ 8
  refine ⟨⟨fun e => ?_, fun e => ?_⟩, by rw [high, h]; omega⟩
  · rw [e] at low
    simp only [UInt64.reduceToNat] at low
    have e0 : b0 = 0x1f := UInt8.toNat_inj.mp (by simp only [UInt8.reduceToNat]; omega)
    have e1 : b1 = 0x8b := UInt8.toNat_inj.mp (by simp only [UInt8.reduceToNat]; omega)
    have e2 : b2 = 8 := UInt8.toNat_inj.mp (by simp only [UInt8.reduceToNat]; omega)
    rw [e0, e1, e2]
  · simp only [List.cons.injEq, and_true] at e
    obtain ⟨rfl, rfl, rfl⟩ := e
    refine UInt64.toNat_inj.mp ?_
    rw [low, h]
    simp only [UInt8.reduceToNat, UInt64.reduceToNat]
    omega

/-- A flag. -/
theorem flag {x : UInt64} (h : x.toNat < 32) :
    (x &&& 2 = 0 ↔ x.toNat.testBit 1 = false) ∧ (x &&& 4 = 0 ↔ x.toNat.testBit 2 = false) ∧
      (x &&& 8 = 0 ↔ x.toNat.testBit 3 = false) ∧ (x &&& 16 = 0 ↔ x.toNat.testBit 4 = false) := by
  have : ∀ k : Fin 32, let x := UInt64.ofNat k.val
      (x &&& 2 = 0 ↔ x.toNat.testBit 1 = false) ∧ (x &&& 4 = 0 ↔ x.toNat.testBit 2 = false) ∧
        (x &&& 8 = 0 ↔ x.toNat.testBit 3 = false) ∧ (x &&& 16 = 0 ↔ x.toNat.testBit 4 = false) := by
    decide
  have := this ⟨x.toNat, h⟩
  simpa only [UInt64.ofNat_toNat] using this

/-- A field that may be there. -/
theorem maybe {e : Except Refusal Nat} {f f' : Nat} (hf : f ≤ f') (h : Place m0 m f e) {there : Prop}
    [Decidable there] {present : Bool} (hp : there ↔ present = false) {g : Bool → Nat → Except Refusal Nat}
    (absent : ∀ i, g false i = .ok i) {skip : Mem n c size → Mem n c size}
    (skipped : Place m0 (skip m) f' (e >>= g true)) :
    Place m0 (if there then m else skip m) f' (e >>= g present) := by
  by_cases h' : there
  · rw [if_pos h', hp.mp h']
    obtain ⟨k, hs, h⟩ := h
    cases e with
    | error why => exact ⟨k, hs, h.1, Nat.le_trans h.2 (Nat.mul_le_mul_right _ hf)⟩
    | ok i =>
      show Place m0 m f' (g false i)
      rw [absent]
      exact ⟨k, hs, h.1, h.2.1, h.2.2.1, Nat.le_trans h.2.2.2 (Nat.mul_le_mul_right _ hf)⟩
  · rw [if_neg h']
    cases present with
    | false => exact absurd (hp.mpr rfl) h'
    | true => exact skipped

/-- The specification, one field after another. -/
theorem headerLength_eq {input : List UInt8} (h1 : ¬ input.length < 10)
    (h2 : ¬ (input.take 3 ≠ [0x1f, 0x8b, 8] ∨ 32 ≤ (input.getD 3 0).toNat)) :
    let flags := (input.getD 3 0).toNat
    headerLength input = ((((Except.ok 10 >>= LeanGz.skipExtra (flags.testBit 2) input) >>=
      LeanGz.skipText (flags.testBit 3) input) >>= LeanGz.skipText (flags.testBit 4) input) >>=
        LeanGz.skipChecksum (flags.testBit 1) input) := by
  have assoc : ∀ (e : Except Refusal Nat) (f g : Nat → Except Refusal Nat),
      e >>= f >>= g = e >>= fun x => f x >>= g := fun e f g => by cases e <;> rfl
  simp only [assoc]
  unfold headerLength
  rw [if_neg h1]
  simp only [if_neg h2]
  rfl

/-- **The header.** -/
theorem header_ends (t : Input n)
    (filled : Crc32.Filled (fun j => m0.now.work (3120 + j)) 256) :
    Place m0 (header t m0) 2 (headerLength t.bytes) := by
  have hl := t.sized
  unfold header
  by_cases h10 : n < 10
  · have h10' : n.toNat < 10 := h10
    rw [dif_pos h10, headerLength, if_pos (by omega)]
    exact refuse .refl (Nat.zero_le _) rfl
  have h10' : ¬ n.toNat < 10 := h10
  rw [dif_neg h10]
  unfold Mem.withWord
  dsimp only
  have s1 : Step m0 (m0.noteInput 0 8 (by simp only [UInt64.reduceToNat]; omega)) 0 Changed :=
    Step.refl.input _ _ _
  generalize hf : Mem.inputWord _ t 0 _ = first
  have hfirst : first.toNat = littleEndian (t.bytes.take 8) := by
    rw [← hf]
    exact UInt64.toNat_ofNat_of_lt' (Nat.lt_of_lt_of_le (littleEndian_lt _) (Nat.le_trans
      (Nat.pow_le_pow_right (by decide) (by rw [List.length_take]; exact Nat.min_le_left _ _))
      (by decide)))
  generalize m0.noteInput 0 8 _ = m at s1 ⊢
  obtain ⟨magic, hflags⟩ := first_bytes (by omega) hfirst
  generalize (first >>> 24) &&& 255 = flags at hflags ⊢
  by_cases hm : first &&& 0xffffff = 0x088b1f
  case neg =>
    rw [if_pos hm, headerLength, if_neg (by omega)]
    rw [if_pos (.inl fun h => hm (magic.mpr h))]
    exact refuse s1 (Nat.zero_le _) rfl
  rw [if_neg (fun h => h hm)]
  by_cases h32 : 32 ≤ flags
  · have h32' : 32 ≤ flags.toNat := h32
    rw [if_pos h32, headerLength, if_neg (by omega)]
    rw [if_pos (.inr (by rw [← hflags]; exact h32'))]
    exact refuse s1 (Nat.zero_le _) rfl
  have h32' : ¬ 32 ≤ flags.toNat := h32
  rw [if_neg h32, headerLength_eq (by omega) (by
    rw [← hflags]; exact fun h => h.elim (fun h => h (magic.mp hm)) h32')]
  rw [← hflags]
  obtain ⟨b1, b2, b3, b4⟩ := flag (x := flags) (by omega)
  have p0 : Place m0 ((answer m going).setWork startAt 10 (by decide)) 1 (.ok 10) :=
    advance (s1.set _ _ _ (.inl rfl)) rfl rfl (by omega) (by omega)
  have p1 := maybe (Nat.le_refl _) p0 b2 (g := (LeanGz.skipExtra · t.bytes)) (fun _ => rfl)
    (skip := skipExtra t) (skipExtra_ends t p0)
  have p2 := maybe (Nat.le_refl _) p1 b3 (g := (LeanGz.skipText · t.bytes)) (fun _ => rfl)
    (skip := skipText t) (skipText_ends t p1)
  have p3 := maybe (Nat.le_refl _) p2 b4 (g := (LeanGz.skipText · t.bytes)) (fun _ => rfl)
    (skip := skipText t) (skipText_ends t p2)
  exact maybe (by decide) p3 b1 (g := (LeanGz.skipChecksum · t.bytes)) (fun _ => rfl)
    (skip := skipChecksum t) (skipChecksum_ends t filled p3)

end LeanGz.Core.Gzip
