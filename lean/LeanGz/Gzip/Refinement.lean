-- SPDX-License-Identifier: MIT
import LeanGz.Crc32.Refinement
import LeanGz.Gzip.Impl
import LeanGz.Gzip.Spec
import LeanGz.Inflate.Refinement

/-!
# The gzip decoder does what its specification says

`gunzip_keeps` at the end: the core that runs keeps every promise of `Gzip.Promise`. What the DEFLATE
decoder and the CRC-32 core do is taken from their own theorems, `decode_does` and `goOn_ends`.
-/

namespace LeanGz

/-- Gzip never gives more bytes than the capacity. -/
theorem gunzip_size (capacity : Nat) (input : List UInt8) :
    (gunzip capacity input).bytes.size ≤ capacity := by
  unfold gunzip
  split
  · exact Nat.zero_le _
  · exact inflate_size _ _

end LeanGz

/-!
## The header

`header_ends`: the core reads the header as `headerLength` does, and its work is paid for by the bytes
that it reads.
-/

namespace LeanGz.Core.Gzip

open LeanGz.Core.Codes (Step)

open LeanGz.Core.Inflate (refusalOf going)

variable {n c : UInt64}

/-- The words that reading the header changes. -/
def Changed (j : Nat) : Prop := j = 3120 ∨ j = 3123

/-- What a step of the header leaves, where `e` is what the specification says of the steps so far. A byte
of input pays for `f` rounds. -/
def Place (m0 m : Mem n c size) (f : Nat) (e : Except Refusal Nat) : Prop :=
  ∃ k, Step m0 m k Changed ∧ match e with
    | .ok i => m.now.work 3120 = going ∧ (m.now.work 3123).toNat = i ∧ i ≤ n.toNat ∧ k ≤ f * i
    | .error why => refusalOf (m.now.work 3120) = some why ∧ k ≤ f * n.toNat

variable {m0 m : Mem n c size} {k f : Nat}

theorem answer_work (m : Mem n c size) (status : UInt64) (j : Nat) :
    (answer m status).now.work j = if j = 3120 then status else m.now.work j := Mem.work_setWork ..

theorem refuse (h : Step m0 m k Changed) (hk : k ≤ f * n.toNat) {status : UInt64} {why : Refusal}
    (hw : refusalOf status = some why) : Place m0 (answer m status) f (.error why) :=
  ⟨k, h.set _ _ _ (.inl rfl), by rw [answer_work]; exact hw, hk⟩

theorem advance (h : Step m0 m k Changed) (going : m.now.work 3120 = going) {i : UInt64} {j : Nat}
    (e : i.toNat = j) (hi : j ≤ n.toNat) (hk : k ≤ f * j) :
    Place m0 (m.setWork startAt i (by decide)) f (.ok j) :=
  ⟨k, h.set _ _ _ (.inr rfl), by rw [Mem.work_setWork]; exact going, by rw [Mem.work_setWork]; exact e, hi, hk⟩

/-- Going on from the place that a step left. -/
theorem withPlace_ends {e : Except Refusal Nat} (h : Place m0 m f e) {f' : Nat} (hf : f ≤ f')
    {next : (i : UInt64) → i ≤ n → Mem n c size → Mem n c size} {g : Nat → Except Refusal Nat}
    (step : ∀ i hi m' k, Step m0 m' k Changed → m'.now.work 3120 = going → k ≤ f * i.toNat →
      Place m0 (next i hi m') f' (g i.toNat)) :
    Place m0 (withPlace m next) f' (e >>= g) := by
  obtain ⟨k, hs, h⟩ := h
  unfold withPlace
  simp only [Mem.withWork_eq, Mem.now_noteWork]
  rw [show (statusAt : UInt64).toNat = 3120 from rfl, show (startAt : UInt64).toNat = 3123 from rfl]
  cases e with
  | error why =>
    rw [ite_eq_left (fun e => by rw [e] at h; cases h.1)]
    exact ⟨k, hs.note _ _, by plain; exact h.1, Nat.le_trans h.2 (Nat.mul_le_mul_right _ hf)⟩
  | ok i =>
    obtain ⟨h1, h2, h3, h4⟩ := h
    subst h2
    have h3' : m.now.work 3123 ≤ n := h3
    rw [ite_eq_right (fun h => h h1)]
    simp only [h3', ↓reduceDIte]
    exact step _ _ _ k ((hs.note _ _).note _ _) (by plain; exact h1) h4

/-- Two bytes. -/
theorem withPair_ends {α : Type} (t : Input n) (i : UInt64) (m : Mem n c size) (h) (next : UInt64 → Mem n c size → α) :
    ∃ v m', withPair t i m h next = next v m' ∧
      v.toNat = littleEndian ((t.bytes.drop i.toNat).take 2) ∧ m'.now = m.now ∧
      ∀ m0 k (s : Nat → Prop), Step m0 m k s → Step m0 m' k s := by
  refine ⟨_, _, rfl, ?_, by plain, fun _ _ _ hs => (hs.input _ _ _).input _ _ _⟩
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
  rw [LeanGz.skipExtra, ite_eq_left rfl]
  dsimp only
  by_cases h2 : n - i < 2
  · have h2' := (few hi).mp h2
    simp only [UInt64.reduceToNat] at h2'
    rw [dite_eq_left h2, ite_eq_left (.inl (by omega))]
    exact refuse s (by omega) rfl
  · have h2' := two_left hi h2
    rw [dite_eq_right h2]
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
      rw [ite_eq_left h3, ite_eq_left (.inr (by omega))]
      exact refuse s (by omega) rfl
    · have h3' : ¬ (n - i - 2).toNat < v.toNat := h3
      rw [ite_eq_right h3, ite_eq_right (by omega)]
      refine advance s ((congrArg (·.work 3120) hn).trans hg) ?_ (by omega) (by omega)
      have a : (i + 2).toNat = i.toNat + 2 := toNat_add_of_le (z := n) h2'
      rw [toNat_add_of_le (z := n) (by omega), a]

theorem skipText_ends (t : Input n) {e : Except Refusal Nat} (h : Place m0 m 1 e) :
    Place m0 (skipText t m) 1 (e >>= LeanGz.skipText true t.bytes) := by
  have hl := t.sized
  refine withPlace_ends h (Nat.le_refl _) fun i hi m' k s hg hk => ?_
  have hi' : i.toNat ≤ n.toNat := hi
  refine loop_rule (fun left j _ _ _ m => j.toNat + left.toNat = n.toNat ∧ i.toNat ≤ j.toNat ∧
      Step m0 m (k + (j.toNat - i.toNat)) Changed ∧ m.now.work 3120 = going ∧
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
    rw [LeanGz.skipText, LeanGz.skipText, ite_eq_left rfl, ite_eq_left rfl, List.drop_eq_getElem_cons hlt,
      List.idxOf?_cons] at hj
    unfold Mem.withByte Mem.inputByte
    dsimp only
    by_cases hb : t.bytes[j.toNat] = 0
    · rw [ite_eq_left (byte.mpr hb)]
      rw [ite_eq_left (by simpa using hb)] at hj
      dsimp only
      rw [show LeanGz.skipText true t.bytes i.toNat = .ok (j.toNat + 1) from hj]
      exact advance s1 (by plain; exact hg) e1 (by omega) (by omega)
    · rw [ite_eq_right (fun h => hb (byte.mp h))]
      rw [ite_eq_right (by simpa using hb)] at hj
      refine ⟨by omega, by omega, s1.cast (by omega), by plain; exact hg, ?_⟩
      rw [e1]
      refine (show LeanGz.skipText true t.bytes i.toNat = _ from hj).trans ?_
      rw [LeanGz.skipText, ite_eq_left rfl]
      cases (t.bytes.drop (j.toNat + 1)).idxOf? 0 with
      | none => rfl
      | some x => simp only [Option.map_some]; congr 1; omega
  · rintro j _ _ _ m _ ⟨h1, h2, hs, hg, hj⟩
    simp only [UInt64.toNat_zero, Nat.add_zero] at h1
    rw [hj, LeanGz.skipText, ite_eq_left rfl, List.drop_eq_nil_of_le (by omega)]
    exact refuse hs (by omega) rfl

/-- What the CRC-32 core answers for some bytes. -/
theorem goOn_value {size : UInt64} (t : Input size) (done : List UInt8) (m : Mem size 0 0) :
    (Crc32.goOn (crc32 done).toUInt64 t m).value = (crc32 (done ++ t.bytes)).toUInt64 := by
  rw [(Crc32.goOn_ends t (crc32 done) m).2]
  simp only [crc32, UInt32.not_not, List.foldl_append]

theorem skipChecksum_ends (t : Input n) {e : Except Refusal Nat} (h : Place m0 m 1 e) :
    Place m0 (skipChecksum t m) 2 (e >>= LeanGz.skipChecksum true t.bytes) := by
  have hl := t.sized
  refine withPlace_ends h (by decide) fun i hi m' k s hg hk => ?_
  have hi' : i.toNat ≤ n.toNat := hi
  rw [LeanGz.skipChecksum, ite_eq_left rfl]
  by_cases h2 : n - i < 2
  · have h2' := (few hi).mp h2
    simp only [UInt64.reduceToNat] at h2'
    rw [dite_eq_left h2, ite_eq_left (by omega)]
    exact refuse s (by omega) rfl
  · have h2' := two_left hi h2
    rw [dite_eq_right h2, ite_eq_right (by omega), Mem.askInput_eq]
    dsimp only
    have value := goOn_value (Mem.inputFrom t 0 i (by simp only [UInt64.reduceToNat]; omega)) []
      (given i 0 0 (m'.seen 0))
    obtain ⟨⟨k', hk', same, rounds, _⟩, _⟩ := Crc32.goOn_ends
      (Mem.inputFrom t 0 i (by simp only [UInt64.reduceToNat]; omega)) (crc32 [])
      (given i 0 0 (m'.seen 0))
    rw [show (crc32 []).toUInt64 = 0 from by decide] at value same rounds
    rw [now_given] at same
    rw [rounds_given] at rounds
    generalize Crc32.goOn 0 (Mem.inputFrom t 0 i _) (given i 0 0 (m'.seen 0)) = r
      at value same rounds ⊢
    have s2 := (s.trans (Mem.returned_asked m' (0 : UInt64).toNat r.mem (.inl ⟨rfl, by
      simp only [UInt64.reduceToNat]; omega⟩) (Nat.zero_le _) (by decide) same Changed)).cast
      (show _ = k + k' by rw [rounds]; omega)
    have hg2 : (m'.returned .input (0 : UInt64).toNat (0 : UInt64).toNat r.mem (.inl ⟨rfl, by
      simp only [UInt64.reduceToNat]; omega⟩) (Nat.zero_le _) (by decide)).now.work 3120 = going :=
      (Mem.work_returned_other _ _ _ _ _ _ _ (.inr (by decide))).trans hg
    generalize m'.returned .input (0 : UInt64).toNat (0 : UInt64).toNat r.mem _ _ _ = m2 at s2 hg2 ⊢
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
    · rw [ite_eq_left h3, ite_eq_left (congrArg _ h3)]
      exact advance s3 ((congrArg (·.work 3120) hn).trans hg2) (toNat_add_of_le (z := n) h2') h2'
        (by omega)
    · rw [ite_eq_right h3, ite_eq_right fun h => h3 (UInt64.toNat_inj.mp h)]
      exact refuse s3 (by omega) rfl

/-! ### All of it -/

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
  · rw [ite_eq_left h', hp.mp h']
    obtain ⟨k, hs, h⟩ := h
    cases e with
    | error why => exact ⟨k, hs, h.1, Nat.le_trans h.2 (Nat.mul_le_mul_right _ hf)⟩
    | ok i =>
      show Place m0 m f' (g false i)
      rw [absent]
      exact ⟨k, hs, h.1, h.2.1, h.2.2.1, Nat.le_trans h.2.2.2 (Nat.mul_le_mul_right _ hf)⟩
  · rw [ite_eq_right h']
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
  rw [ite_eq_right h1]
  simp only [ite_eq_right h2]
  rfl

/-- **The header.** -/
theorem header_ends (t : Input n) :
    Place m0 (header t m0) 2 (headerLength t.bytes) := by
  have hl := t.sized
  unfold header
  by_cases h10 : n < 10
  · have h10' : n.toNat < 10 := h10
    rw [dite_eq_left h10, headerLength, ite_eq_left (by omega)]
    exact refuse .refl (Nat.zero_le _) rfl
  have h10' : ¬ n.toNat < 10 := h10
  rw [dite_eq_right h10]
  unfold Mem.withWord
  dsimp only
  have fits : (0 : UInt64).toNat + (8 : UInt64).toNat ≤ n.toNat := by
    simp only [UInt64.reduceToNat]; omega
  have s1 : Step m0 (m0.noteInput 0 8 fits) 0 Changed :=
    Step.refl.input _ _ _
  generalize hf : (m0.noteInput 0 8 fits).inputWord t 0 (Mem.head_noteInput ..) = first
  have hfirst : first.toNat = littleEndian (t.bytes.take 8) := by
    rw [← hf]
    exact UInt64.toNat_ofNat_of_lt' (Nat.lt_of_lt_of_le (littleEndian_lt _) (Nat.le_trans
      (Nat.pow_le_pow_right (by decide) (by rw [List.length_take]; exact Nat.min_le_left _ _))
      (by decide)))
  generalize m0.noteInput 0 8 fits = m at s1 ⊢
  obtain ⟨magic, hflags⟩ := first_bytes (by omega) hfirst
  generalize (first >>> 24) &&& 255 = flags at hflags ⊢
  by_cases hm : first &&& 0xffffff = 0x088b1f
  case neg =>
    rw [ite_eq_left hm, headerLength, ite_eq_right (by omega)]
    rw [ite_eq_left (.inl fun h => hm (magic.mpr h))]
    exact refuse s1 (Nat.zero_le _) rfl
  rw [ite_eq_right (fun h => h hm)]
  by_cases h32 : 32 ≤ flags
  · have h32' : 32 ≤ flags.toNat := h32
    rw [ite_eq_left h32, headerLength, ite_eq_right (by omega)]
    rw [ite_eq_left (.inr (by rw [← hflags]; exact h32'))]
    exact refuse s1 (Nat.zero_le _) rfl
  have h32' : ¬ 32 ≤ flags.toNat := h32
  rw [ite_eq_right h32, headerLength_eq (by omega) (by
    rw [← hflags]; exact fun h => h.elim (fun h => h (magic.mp hm)) h32')]
  rw [← hflags]
  obtain ⟨b1, b2, b3, b4⟩ := flag (x := flags) (by omega)
  have p0 : Place m0 ((answer m going).setWork startAt 10 (by decide)) 1 (.ok 10) :=
    advance (s1.set _ _ _ (.inl rfl)) (by rw [Mem.work_setWork]; rfl) rfl (by omega) (by omega)
  have p1 := maybe (Nat.le_refl _) p0 b2 (g := (LeanGz.skipExtra · t.bytes)) (fun _ => rfl)
    (skip := skipExtra t) (skipExtra_ends t p0)
  have p2 := maybe (Nat.le_refl _) p1 b3 (g := (LeanGz.skipText · t.bytes)) (fun _ => rfl)
    (skip := skipText t) (skipText_ends t p1)
  have p3 := maybe (Nat.le_refl _) p2 b4 (g := (LeanGz.skipText · t.bytes)) (fun _ => rfl)
    (skip := skipText t) (skipText_ends t p2)
  exact maybe (by decide) p3 b1 (g := (LeanGz.skipChecksum · t.bytes)) (fun _ => rfl)
    (skip := skipChecksum t) (skipChecksum_ends t p3)

end LeanGz.Core.Gzip

/-! ## The specification of the trailer -/

namespace LeanGz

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

open LeanGz.Core.Codes (Step)

open LeanGz.Core.Inflate (refusalOf going)

variable {n c : UInt64}

/-- What memory holds between two calls. -/
def state : State := fun input capacity used written memory =>
  ∃ start used', headerLength input = .ok start ∧ start ≤ input.length ∧ used = start + used' ∧
    (memory.work 3123).toNat = start ∧ (memory.work 3122).toNat = written ∧
    memory.work 3124 =
      (crc32 ((inflate capacity (input.drop start)).bytes.toList.take written)).toUInt64 ∧
    Inflate.state (input.drop start) capacity used' written memory

/-- What the caller reads in the work area after a call. -/
noncomputable def answerOf (work : Nat → UInt64) : Answer :=
  if work 3120 = 0 then .done (work 3121).toNat (work 3122).toNat
  else if work 3120 = 1 then .more (work 3122).toNat
  else .refused ((refusalOf (work 3120)).getD .truncated)

theorem answerOf_refused {work : Nat → UInt64} {why : Refusal} (h : refusalOf (work 3120) = some why) :
    answerOf work = .refused why := by
  rw [answerOf, ite_eq_right (fun e => by rw [e] at h; cases h), ite_eq_right (fun e => by rw [e] at h; cases h), h]
  rfl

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
  · unchanged
  · split
    · exact h _ _ _ (by unchanged)
    · unchanged

theorem answer_before (m : Mem n c size) (status : UInt64) : (answer m status).before = m.before :=
  Mem.before_setWork ..

theorem trailer_before (hm : m.before = b) (t : Input n) (i crc written : UInt64) (h) :
    (trailer t i crc written m h).before = b := by
  unfold trailer
  split
  · unchanged
  · unfold Mem.withWord
    dsimp only
    split
    · unchanged
    · split <;> unchanged

theorem summed_before (hm : m.before = b) (t : Input n) (out : Output c)
    (start status old written : UInt64) (h ho) :
    (summed t out start status old written m h ho).before = b := by
  unfold summed
  simp only [Mem.withWork_eq]
  rw [Mem.askOutput_eq]
  dsimp only
  generalize Crc32.goOn _ _ _ = r
  split
  · unchanged
  · split
    · exact (trailer_before rfl ..).trans (by unchanged)
    · unchanged

theorem body_before (hm : m.before = b) (first limit : UInt64) (t : Input n) (out : Output c) :
    (body first limit t out m).before = b := by
  unfold body
  refine withPlace_before hm fun start h m hm => ?_
  unfold stream checked
  rw [Mem.lendInput_eq]
  generalize Inflate.decode _ _ _ _ _ = r
  simp only [Mem.withWork_eq]
  split
  · unchanged
  · split
    · exact (summed_before rfl ..).trans (by unchanged)
    · unchanged

theorem call_before (n c first limit : UInt64) (t : Input n) (out : Output c) (m : Mem n c size) :
    (call n c first limit t out m).before = m.before := by
  unfold call Mem.after
  split
  · refine body_before ?_ ..
    obtain ⟨_, s, _⟩ := header_ends (m0 := prepare m) t
    exact s.before.trans (by simp only [prepare, Mem.before_setWork])
  · exact (body_before rfl ..).trans (Mem.before_setWork ..)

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
  words : (m.now.work 3122).toNat = w
  /-- The work. -/
  rounds : m.rounds ≤ 1024 * (used' - used) + 4 * min limit (c.toNat - written) + 8192
  /-- What was read back. -/
  backed : Backed written w m.log

/-- The words of the answer. -/
def Told (j : Nat) : Prop := j = 3120 ∨ j = 3121

theorem Closing.close {t : Input n} {used written w limit used' : Nat} {before : Memory}
    {m m' : Mem n c size} (h : Closing t used written w limit used' before m) (s : Step m m' 0 Told)
    (answer : answerOf m'.now.work = (gunzip c.toNat t.bytes).upTo (written + limit))
    (goes_on : (answerOf m'.now.work).isMore = true →
      state t.bytes c.toNat used' (written + limit) m'.now) :
    OneCall (gunzip c.toNat t.bytes) state Gzip.budget 3128 t.bytes c.toNat used written limit before
      ⟨answerOf m'.now.work, m'.now, m'.log.reverse, m'.rounds⟩ used' := by
  have hw : ∀ x, (answerOf m'.now.work).written = some x → w = x := fun x hx => by
    have e := (congrArg UInt64.toNat (s.same 3122 (by unfold Told; omega))).trans h.words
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
    OneCall (gunzip c.toNat t.bytes) state Gzip.budget 3128 t.bytes c.toNat used written limit before
      ⟨answerOf (answer m' status).now.work, (answer m' status).now, (answer m' status).log.reverse,
        (answer m' status).rounds⟩ used' := by
  have e : answerOf (answer m' status).now.work = .refused why :=
    answerOf_refused (by rw [answer_work]; exact hs)
  refine h.close (s.set _ _ _ (.inl rfl)) ?_ fun hm => ?_
  · rw [e, Result.upTo, ite_eq_right (by omega), hend]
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
    OneCall (gunzip c.toNat t.bytes) state Gzip.budget 3128 t.bytes c.toNat used written limit before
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
    rw [dite_eq_left h8]
    exact h.refuse .refl (why := .truncated) rfl hsize' (refused (by
      rw [checkTrailer, ite_eq_left (by rw [List.length_drop]; omega)]))
  have h8' := mt (few hi).mpr h8
  simp only [UInt64.reduceToNat] at h8'
  rw [dite_eq_right h8]
  unfold Mem.withWord
  dsimp only
  have fits : i.toNat + (8 : UInt64).toNat ≤ n.toNat := by
    simp only [UInt64.reduceToNat]; omega
  have s1 : Step m (m.noteInput i 8 fits) 0 Told :=
    Step.refl.input _ _ _
  generalize hf : (m.noteInput i 8 fits).inputWord t i (Mem.head_noteInput ..) = sent
  have hsent : sent.toNat = littleEndian ((t.bytes.drop i.toNat).take 8) := by
    rw [← hf]
    exact UInt64.toNat_ofNat_of_lt' (Nat.lt_of_lt_of_le (littleEndian_lt _) (Nat.le_trans
      (Nat.pow_le_pow_right (by decide) (by rw [List.length_take]; exact Nat.min_le_left _ _))
      (by decide)))
  generalize m.noteInput i 8 fits = m1 at s1 ⊢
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
    rw [ite_eq_left hc]
    exact h.refuse s1 (why := .wrongChecksum) rfl hsize' (refused (by
      rw [checkTrailer, ite_eq_right long, ite_eq_left (fun h => hc (h1.mpr h))]))
  rw [ite_eq_right (fun h => h hc)]
  by_cases hz : sent >>> 32 = written' &&& 0xffffffff
  case neg =>
    rw [ite_eq_left hz]
    exact h.refuse s1 (why := .wrongLength) rfl hsize' (refused (by
      rw [checkTrailer, ite_eq_right long, ite_eq_right (fun h => h (h1.mp hc)), ite_eq_left (fun h => hz (h2.mpr h))]))
  rw [ite_eq_right (fun h => h hz)]
  have e8 : (i + 8).toNat = i.toNat + 8 := toNat_add_of_le (z := n) (by
    simp only [UInt64.reduceToNat]; omega)
  have ew : (m1.now.work 3122).toNat = w :=
    (congrArg UInt64.toNat (s1.same 3122 (by unfold Told; omega))).trans h.words
  have ans : answerOf (answer (m1.setWork usedAt (i + 8) (by decide)) 0).now.work =
      .done (i.toNat + 8) w := by
    rw [← e8, ← ew]
    simp only [answerOf, answer_work, Mem.work_setWork]; rfl
  refine h.close ((s1.set _ _ _ (.inr rfl)).set _ _ _ (.inl rfl)) ?_ fun hm => ?_
  · rw [ans, Result.upTo, ite_eq_right (by omega), spec]
    rw [checkTrailer, ite_eq_right long, ite_eq_right (fun h => h (h1.mp hc)), ite_eq_right (fun h => h (h2.mp hz)), hw]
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
  place : (m.now.work 3123).toNat = start
  /-- The bytes that were out before the call. -/
  count : (m.now.work 3122).toNat = written
  /-- Their checksum. -/
  crc : m.now.work 3124 =
    (crc32 ((inflate c.toNat (t.bytes.drop start)).bytes.toList.take written)).toUInt64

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
    OneCall (gunzip c.toNat t.bytes) state Gzip.budget 3128 t.bytes c.toNat used written limit before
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
    · rw [ite_eq_left h0]; rfl
    · rw [ite_eq_right h0, ite_eq_left (UInt64.toNat_inj.mp (by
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
  rw [show (Inflate.usedAt : UInt64).toNat = 3105 from rfl, show (crcAt : UInt64).toNat = 3124 from rfl]
  have s1 : Step m0 (m.noteWork crcAt (by decide)) 0 (fun _ => False) := s0.note _ _
  have n1 : (m.noteWork crcAt (by decide)).now = m0.now := (Mem.now_noteWork ..).trans n0
  rw [n0]
  generalize m.noteWork crcAt _ = m1 at s1 n1 ⊢
  rw [Mem.askOutput_eq]
  dsimp only
  rw [beside.crc]
  have value := goOn_value (m1.outputFrom (old) (wide - old))
    ((inflate c.toNat (t.bytes.drop start)).bytes.toList.take written)
    (given _ 0 0 (m1.seen 0))
  obtain ⟨⟨k, hk, same, hr, _⟩, _⟩ := Crc32.goOn_ends
    (m1.outputFrom (old) (wide - old))
    (crc32 ((inflate c.toNat (t.bytes.drop start)).bytes.toList.take written))
    (given _ 0 0 (m1.seen 0))
  rw [now_given] at same
  rw [rounds_given] at hr
  rw [show (m1.outputFrom (old) (wide - old)).bytes =
      (List.range (wide.toNat - written)).map (fun k => m0.now.output (written + k)) by
    show (List.range (wide - old).toNat).map (fun k => m1.now.output (old.toNat + k)) = _
    rw [hsub, hold, n1],
    new_bytes (by omega) (by omega) out1] at value
  generalize Crc32.goOn _ (m1.outputFrom (old) (wide - old))
    (given _ 0 0 (m1.seen 0)) = r at value same hr ⊢
  rw [value]
  have hrange : (old).toNat + (wide - old).toNat ≤ c.toNat := by
    rw [hsub, hold]; have : wide.toNat ≤ c.toNat := ho.2; omega
  have r2 : (m1.returned .output (old).toNat (0 : UInt64).toNat r.mem
      (.inr ⟨rfl, hrange⟩) (Nat.zero_le _) (by decide)).rounds = m0.rounds + k := by
    rw [Mem.rounds_returned, hr, s1.rounds]; omega
  have b2 : Backed written wide.toNat (m1.returned .output (old).toNat
      (0 : UInt64).toNat r.mem (.inr ⟨rfl, hrange⟩) (Nat.zero_le _) (by decide)).log := by
    rw [Mem.log_returned]
    exact (s1.backed _ _ backed).read (.inr ⟨rfl, by rw [hsub, hold]; omega⟩) r.mem.inside
  have o2 : (m1.returned .output (old).toNat (0 : UInt64).toNat r.mem
      (.inr ⟨rfl, hrange⟩) (Nat.zero_le _) (by decide)).now.output = m0.now.output :=
    (Mem.output_returned_none _ _ _ _ _ _ _ rfl).trans (congrArg _ n1)
  have w2 : ∀ j, (m1.returned .output (old).toNat (0 : UInt64).toNat r.mem
      (.inr ⟨rfl, hrange⟩) (Nat.zero_le _) (by decide)).now.work j = m0.now.work j := fun j =>
    (Mem.work_returned_same _ _ _ _ _ _ same j).trans (congrArg (·.work j) n1)
  generalize m1.returned .output (old).toNat (0 : UInt64).toNat r.mem _ _ _ = m2
    at r2 b2 o2 w2 ⊢
  rw [hsub] at hk
  -- The checksum and the number of bytes are stored.
  have s3 : Step m2 ((m2.setWork crcAt (crc32 ((inflate c.toNat (t.bytes.drop start)).bytes.toList.take
      wide.toNat)).toUInt64 (by decide)).setWork writtenAt wide (by decide)) 0
      (fun j => j = 3122 ∨ j = 3124) := (Step.refl.set _ _ _ (.inr rfl)).set _ _ _ (.inl rfl)
  have c3 : ((m2.setWork crcAt (crc32 ((inflate c.toNat (t.bytes.drop start)).bytes.toList.take
      wide.toNat)).toUInt64 (by decide)).setWork writtenAt wide (by decide)).now.work 3124 =
      (crc32 ((inflate c.toNat (t.bytes.drop start)).bytes.toList.take wide.toNat)).toUInt64 := by
    simp only [Mem.work_setWork]; rfl
  have w3 : ((m2.setWork crcAt (crc32 ((inflate c.toNat (t.bytes.drop start)).bytes.toList.take
      wide.toNat)).toUInt64 (by decide)).setWork writtenAt wide (by decide)).now.work 3122 = wide := by
    simp only [Mem.work_setWork]; rfl
  generalize (m2.setWork crcAt _ _).setWork writtenAt wide _ = m3 at s3 c3 w3 ⊢
  have same3 : ∀ j, j ≠ 3122 → j ≠ 3124 → m3.now.work j = m0.now.work j := fun j h1 h2 =>
    (s3.same j (by omega)).trans (w2 j)
  have closing : Closing t used written wide.toNat limit (start + used') before m3 := by
    refine ⟨forward, ?_, by rw [w3], ?_, s3.backed _ _ b2⟩
    · rw [s3.output, o2, gbytes]; exact ⟨out1, out2⟩
    · rw [s3.rounds, r2]; omega
  by_cases hs : status = 1
  · -- There is more.
    rw [ite_eq_left hs]
    have ea : Inflate.answerOf m0.now.work = .more wide.toNat := by
      rw [Inflate.answerOf, hstatus, ite_eq_right (by rw [hs]; decide), ite_eq_left hs, hw]
    have e : answerOf (answer m3 1).now.work = .more wide.toNat := by
      rw [← w3]
      simp only [answerOf, answer_work]; rfl
    rw [ea] at hans
    obtain ⟨h3, h4⟩ := hans
    refine closing.close (Step.refl.set _ _ _ (.inl rfl)) ?_ fun _ => ?_
    · rw [e, Result.upTo, gbytes, ite_eq_left h4, h3]
    · have s4 : Step m3 (answer m3 1) 0 (· = 3120) := Step.refl.set _ _ _ rfl
      have same4 : ∀ j, j ≠ 3120 → j ≠ 3122 → j ≠ 3124 → (answer m3 1).now.work j = m0.now.work j :=
        fun j h1 h2 h3 => (s4.same j h1).trans (same3 j h2 h3)
      refine ⟨start, used', head, by omega, rfl, ?_, ?_, ?_, ?_⟩
      · rw [same4 _ (by omega) (by omega) (by omega)]; exact beside.place
      · rw [s4.same _ (by omega), w3]; exact h3
      · rw [s4.same _ (by omega), c3, h3]
      · refine Inflate.state_congr (decoded.goes_on (by rw [ea]; rfl)) (fun p _ => ?_) fun j hj =>
          same4 j (by omega) (by omega) (by omega)
        rw [s4.output, s3.output, o2]
  · -- The stream is at its end.
    have h0 : status = 0 := UInt64.toNat_inj.mp (by
      have : (status).toNat ≠ 1 := fun h => hs (UInt64.toNat_inj.mp h)
      simp only [UInt64.reduceToNat]; omega)
    rw [ite_eq_right hs]
    have ea : Inflate.answerOf m0.now.work = .done (m0.now.work 3105).toNat wide.toNat := by
      rw [Inflate.answerOf, hstatus, ite_eq_left h0, hw]
    rw [ea] at hans
    obtain ⟨h2, h3, h4⟩ := hans
    have used_le := inflate_used h4
    rw [List.length_drop, hl] at used_le
    rw [same3 3105 (by omega) (by omega)]
    have e0 := rest_toNat hfirst
    have hu : m0.now.work 3105 ≤ n - first := by
      show (m0.now.work 3105).toNat ≤ (n - first).toNat; omega
    rw [dite_eq_left hu]
    have s4 : Step m3 (m3.noteWork Inflate.usedAt (by decide)) 0 (fun _ => False) := Step.refl.note _ _
    have closing : Closing t used written wide.toNat limit (start + used') before
        (m3.noteWork Inflate.usedAt (by decide)) :=
      ⟨closing.forward, by plain; exact closing.output, by plain; exact closing.words,
        by rw [Mem.rounds_noteWork]; exact closing.rounds, s4.backed _ _ closing.backed⟩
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
    OneCall (gunzip c.toNat t.bytes) state Gzip.budget 3128 t.bytes c.toNat used written limit before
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
    show (writtenAt : UInt64).toNat = 3122 from rfl]
  by_cases h1 : 1 < m.now.work 3104
  · -- It refused, and so does gzip.
    rw [ite_eq_left h1]
    have h1' : 1 < (m.now.work 3104).toNat := h1
    obtain ⟨why, hwhy⟩ := (decoded.known.resolve_left fun h => by rw [h] at h1'; cases h1').resolve_left
      fun h => by rw [h] at h1'; exact absurd h1' (by decide)
    have ea : Inflate.answerOf m.now.work = .refused why := by
      rw [Inflate.answerOf, ite_eq_right (fun e => by rw [e] at hwhy; cases hwhy),
        ite_eq_right (fun e => by rw [e] at hwhy; cases hwhy), hwhy]; rfl
    rw [ea] at hans
    have hans : (inflate c.toNat (t.bytes.drop start)).bytes.size ≤ written + limit ∧ _ := hans
    have e : answerOf (answer (m.noteWork Inflate.statusAt (by decide)) (m.now.work 3104)).now.work =
      .refused why := answerOf_refused (by rw [answer_work]; exact hwhy)
    have s : Step m (answer (m.noteWork Inflate.statusAt (by decide)) (m.now.work 3104)) 0 Told :=
      (Step.refl.note _ _).set _ _ _ (.inl rfl)
    refine ⟨forward, ?_, fun w hw => ?_, fun hm => ?_, ?_, fun a ha => ?_, total, ?_, fun w hw => ?_⟩
    · show answerOf _ = _
      rw [e, Result.upTo, gbytes, ite_eq_right (by omega), gend _ hans.2]
    · rw [show (Outcome.answer _) = _ from e] at hw; cases hw
    · rw [show (Outcome.answer _) = _ from e] at hm; cases hm
    · show Mem.rounds _ ≤ _
      rw [s.rounds]; simp only [Gzip.budget]; omega
    · exact hl ▸ Mem.inside _ a (List.mem_reverse.mp ha)
    · show Backed _ _ (List.reverse (List.reverse _))
      rw [List.reverse_reverse]; exact s.backed _ _ backed
    · rw [show (Outcome.answer _) = _ from e] at hw; cases hw
  rw [ite_eq_right h1]
  have h1' : ¬ 1 < (m.now.work 3104).toNat := h1
  have ho : m.now.work 3122 ≤ m.now.work 3106 ∧ m.now.work 3106 ≤ c := by
    have hsome : (Inflate.answerOf m.now.work).written = some (m.now.work 3106).toNat := by
      unfold Inflate.answerOf
      by_cases h0 : m.now.work 3104 = 0
      · rw [ite_eq_left h0]; rfl
      · rw [ite_eq_right h0, ite_eq_left (UInt64.toNat_inj.mp (by
          have : (m.now.work 3104).toNat ≠ 0 := fun h => h0 (UInt64.toNat_inj.mp h)
          simp only [UInt64.reduceToNat]; omega))]; rfl
    have hwide : (m.now.work 3106).toNat =
        min (written + limit) (inflate c.toNat (t.bytes.drop start)).bytes.size :=
      Result.written_upTo (decoded.answer ▸ hsome)
    constructor
    · show (m.now.work 3122).toNat ≤ (m.now.work 3106).toNat; rw [beside.count, hwide]; omega
    · show (m.now.work 3106).toNat ≤ c.toNat; rw [hwide]; omega
  simp only [ho.1, ho.2, and_self, ↓reduceDIte]
  exact summed_ends output hfirst place head forward decoded beside least rounds
    (((Step.refl.note _ _).note _ _).note _ _) (by plain) rfl beside.count rfl h1 ho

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
    ∃ used'', OneCall (gunzip c.toNat t.bytes) state Gzip.budget 3128 t.bytes c.toNat used written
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
  rw [before_given] at hbefore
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
      (.inl ⟨rfl, Nat.le_of_eq e0⟩) (Nat.le_refl _) (by decide)).log := by
    rw [Mem.log_returned]
    exact (s1.backed _ _ backed).append ((List.reverse_reverse r.log ▸ b).placed _ _)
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
    ⟨by omega, by omega⟩ ⟨?_, ?_, ?_, ?_, total, b2, ?_⟩ ⟨?_, ?_, ?_⟩ least ?_⟩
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
  · omega

/-- **The stream and the trailer.** `m` is what the first call has after the header, or a later one at its
start. -/
theorem body_ends (t : Input n) (hs : n.toNat < 2 ^ 63) (hs' : c.toNat < 2 ^ 63) (output : Output c)
    (first : Bool) (limit : UInt64) {start used used' written : Nat} {before : Memory}
    {m : Mem n c size} (head : headerLength t.bytes = .ok start)
    (inside : start ≤ t.bytes.length) (forward : used ≤ start + used')
    (status : m.now.work 3120 = going) (beside : Beside t start written m)
    (starts : Starts Inflate.state first (t.bytes.drop start) c.toNat used' written (m.seen 0))
    (same : m.now.output = before.output) (backed : Backed written written m.log)
    (rounds : m.rounds ≤ 1024 * (start + used' - used) + 300) :
    let m' := body (if first then 1 else 0) limit t output m
    ∃ used'', OneCall (gunzip c.toNat t.bytes) state Gzip.budget 3128 t.bytes c.toNat used written
      limit.toNat before ⟨answerOf m'.now.work, m'.now, m'.log.reverse, m'.rounds⟩ used'' := by
  have hl := t.sized
  dsimp only
  unfold body withPlace
  simp only [Mem.withWork_eq, Mem.now_noteWork]
  have hplace := beside.place
  have hfirst : m.now.work 3123 ≤ n := by
    show (m.now.work 3123).toNat ≤ n.toNat; rw [hplace]; omega
  rw [show (statusAt : UInt64).toNat = 3120 from rfl, show (startAt : UInt64).toNat = 3123 from rfl,
    ite_eq_right (fun h => h status)]
  simp only [hfirst, ↓reduceDIte]
  exact stream_ends t hs hs' output first limit head inside forward beside starts same backed rounds
    ((Step.refl.note _ _).note _ _) (by plain) hplace hfirst

/-- **One call.** -/
theorem call_does (t : Input n) (hs : n.toNat < 2 ^ 63) (hs' : c.toNat < 2 ^ 63) (output : Output c)
    (first : Bool) (limit : UInt64) {used written : Nat} {before : Memory}
    (h : Starts state first t.bytes c.toNat used written before) :
    let m := call n c (if first then 1 else 0) limit t output (given n c size before)
    ∃ used', OneCall (gunzip c.toNat t.bytes) state Gzip.budget 3128 t.bytes c.toNat used written
      limit.toNat before ⟨answerOf m.now.work, m.now, m.log.reverse, m.rounds⟩ used' := by
  have hl := t.sized
  dsimp only
  unfold call Mem.after
  cases first with
  | false =>
    rw [ite_eq_right (by decide)]
    obtain ⟨start, used', head, inside, rfl, h1, h2, h3, h4⟩ := h
    have out0 : (answer (given n c size before) going).now.output = before.output := by
      rw [answer, Mem.output_setWork, now_given]
    exact body_ends t hs hs' output false limit (used := start + used') head inside (Nat.le_refl _)
      (m := answer (given n c size before) going) (by rw [answer_work]; rfl)
      (by constructor <;> simp only [answer_work, now_given] <;> assumption)
      (Inflate.state_congr h4 (fun _ _ => by rw [Mem.seen, out0]) fun j _ => by
        show (answer (given n c size before) going).now.work ((0 : UInt64).toNat + j) = _
        rw [answer_work, now_given, show (0 : UInt64).toNat + j = j from Nat.zero_add j, ite_eq_right (by omega)])
      out0 (by rw [answer, Mem.log_setWork, log_given]; exact (Backed.nil written).other _ (by simp))
      (by rw [answer, Mem.rounds_setWork, rounds_given]; omega)
  | true =>
    rw [ite_eq_left (by decide)]
    obtain ⟨rfl, rfl⟩ := h
    have o1 : (prepare (given n c size before)).now.output = before.output := by
      simp only [prepare, Mem.output_setWork, now_given]
    have r1 : (prepare (given n c size before)).rounds = 0 := by
      simp only [prepare, Mem.rounds_setWork, rounds_given]
    have b1 : Backed 0 0 (prepare (given n c size before)).log := by
      simp only [prepare, Mem.log_setWork, log_given]
      exact ((Backed.nil 0).other _ (by simp)).other _ (by simp)
    have w1 : (prepare (given n c size before)).now.work 3122 = 0 := by
      simp only [prepare, Mem.work_setWork]; rfl
    have w2 : (prepare (given n c size before)).now.work 3124 = 0 := by
      simp only [prepare, Mem.work_setWork]; rfl
    generalize prepare (given n c size before) = m1 at o1 r1 b1 w1 w2 ⊢
    obtain ⟨k, s, h⟩ := header_ends (m0 := m1) t
    generalize header t m1 = m2 at s h ⊢
    have hr := s.rounds
    have b2 := s.backed _ _ b1
    cases head : headerLength t.bytes with
    | ok start =>
      rw [head] at h
      obtain ⟨h1, h2, h3, h4⟩ := h
      refine body_ends t hs hs' output true limit (used := 0) (used' := 0) (start := start) head
        (by omega) (Nat.zero_le _) h1 ⟨h2, ?_, ?_⟩ ⟨rfl, rfl⟩ (s.output.trans o1)
        b2 (by omega)
      · rw [s.same _ (by unfold Changed; omega), w1]; rfl
      · rw [s.same _ (by unfold Changed; omega), w2, List.take_zero]; decide
    | error why =>
      rw [head] at h
      obtain ⟨h1, h2⟩ := h
      have spec : gunzip c.toNat t.bytes = ⟨#[], .error why⟩ := by rw [gunzip, head]
      have e : body 1 limit t output m2 = m2.noteWork statusAt (by decide) := by
        unfold body withPlace
        rw [Mem.withWork_eq]
        exact ite_eq_left fun e => by
          rw [show m2.now.work 3120 = going from e] at h1; cases h1
      rw [e]
      have ans : answerOf (m2.noteWork statusAt (by decide)).now.work = .refused why :=
        answerOf_refused (by plain; exact h1)
      refine ⟨t.bytes.length, ⟨Nat.zero_le _, Nat.le_refl _⟩, ?_, fun w hw => ?_, fun hm => ?_, ?_,
        fun a ha => ?_, 0, ?_, fun w hw => ?_⟩
      · show answerOf _ = _
        rw [ans, spec]; rfl
      · rw [show (Outcome.answer _) = _ from ans] at hw; cases hw
      · rw [show (Outcome.answer _) = _ from ans] at hm; cases hm
      · show (m2.noteWork statusAt _).rounds ≤ _
        rw [Mem.rounds_noteWork]
        simp only [Gzip.budget]; omega
      · exact hl ▸ Mem.inside _ a (List.mem_reverse.mp ha)
      · show Backed _ _ (List.reverse (List.reverse _))
        rw [List.reverse_reverse, Mem.log_noteWork]; exact b2.other _ (by simp)
      · rw [show (Outcome.answer _) = _ from ans] at hw; cases hw

end Core.Gzip

open Core Core.Gzip

/-- The core that runs, as its caller sees it. The sizes that no caller can hand over are the
only thing it does not pass on. -/
noncomputable def gunzipDecoder : Decoder where
  workWords := 3128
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
  simp only [gunzipDecoder, dite_eq_left (And.intro hf.1 hf.2.1)]
  have := call_does (c := .ofNat capacity) (written := written) ⟨input, en.symm⟩
    (by rw [en]; exact hf.1) (by rw [ec]; exact hf.2.1) ⟨#[]⟩ first (.ofNat limit)
    (by rw [ec]; exact hs)
  rw [ec, el] at this
  exact this

/-- **The core that runs keeps every promise.** -/
theorem gunzip_keeps : Gzip.Promise gunzipDecoder := by
  refine keeps_of_eachCall gunzip_size gunzipDecoder_eachCall ?_
  intro first input capacity limit before hf
  simp only [gunzipDecoder, dite_eq_left (And.intro hf.1 hf.2.1)]
  have h := (Core.Gzip.call (.ofNat input.length) (.ofNat capacity) (if first then 1 else 0)
    (.ofNat limit) ⟨input, (UInt64.toNat_ofNat_of_lt' (Nat.lt_trans hf.1 (by decide))).symm⟩ ⟨#[]⟩
    (given _ _ _ before)).honest
  rw [call_before, before_given] at h
  exact ⟨fun p hp => (h.1 p hp).imp fun _ ⟨a, b⟩ => ⟨List.mem_reverse.mpr a, b⟩,
    fun i hi => (h.2 i hi).imp fun _ ⟨a, b⟩ => ⟨List.mem_reverse.mpr a, b⟩⟩

end LeanGz
