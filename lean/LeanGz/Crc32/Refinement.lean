-- SPDX-License-Identifier: MIT
import LeanGz.Crc32.Impl
import LeanGz.Crc32.Spec
import LeanGz.Memory.Refinement
import LeanGz.Words.Refinement

/-!
# The checksum core does what the specification says

First, moving a word of the input keeps its checksum. A step of CRC-32 is linear, so the state after some words is an exclusive or of what each bit adds.
`moved` is the one fact about the polynomial, and `run_fold` makes of it that a word can be added again
at the places where the core adds it. `run_words` says that the state is then the specification's.
-/

namespace LeanGz.Core.Crc32

/-! ## Steps are linear -/

theorem and_one (x : UInt64) : x &&& 1 = 0 ∨ x &&& 1 = 1 := by
  have h : (x &&& 1).toNat = x.toNat % 2 := by
    rw [UInt64.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod x.toNat 1
  rcases Nat.mod_two_eq_zero_or_one x.toNat with e | e
  · exact .inl (UInt64.toNat_inj.mp (h.trans e))
  · exact .inr (UInt64.toNat_inj.mp (h.trans e))

/-- A step is linear. -/
theorem bitStep_xor (a b : UInt64) : bitStep (a ^^^ b) = bitStep a ^^^ bitStep b := by
  have h : (a ^^^ b) &&& 1 = (a &&& 1) ^^^ (b &&& 1) := by
    apply UInt64.toBitVec_inj.mp; ext i hi; simp [Bool.and_xor_distrib_right]
  have mask : ∀ x y : UInt64, (x = 0 ∨ x = 1) → (y = 0 ∨ y = 1) →
      (0xedb88320 &&& (0 - (x ^^^ y))) = (0xedb88320 &&& (0 - x)) ^^^ (0xedb88320 &&& (0 - y)) := by
    rintro x y (rfl | rfl) (rfl | rfl) <;> decide
  simp only [bitStep, h, UInt64.shiftRight_xor, mask _ _ (and_one a) (and_one b)]
  ac_rfl

theorem wordStep_xor (a b : UInt64) : wordStep (a ^^^ b) = wordStep a ^^^ wordStep b := by
  simp only [wordStep, byteStep, bitStep_xor]

theorem linear_zero {f : UInt64 → UInt64} (hf : ∀ a b, f (a ^^^ b) = f a ^^^ f b) : f 0 = 0 := by
  have := hf 0 0
  rwa [UInt64.xor_self, UInt64.xor_self] at this

/-- Two linear functions agree if they do on every single bit. -/
theorem linear_eq {f g : UInt64 → UInt64} (hf : ∀ a b, f (a ^^^ b) = f a ^^^ f b)
    (hg : ∀ a b, g (a ^^^ b) = g a ^^^ g b)
    (h : ∀ i < 64, f ((1 : UInt64) <<< UInt64.ofNat i) = g ((1 : UInt64) <<< UInt64.ofNat i)) (x : UInt64) : f x = g x := by
  have : ∀ k ≤ 64, ∀ x : UInt64, x.toNat < 2 ^ k → f x = g x := by
    intro k
    induction k with
    | zero =>
      intro _ x hx
      rw [show x = 0 from UInt64.toNat_inj.mp (by simpa using hx), linear_zero hf, linear_zero hg]
    | succ k ih =>
      intro hk x hx
      by_cases hlt : x.toNat < 2 ^ k
      · exact ih (by omega) x hlt
      have hi : (UInt64.ofNat k).toNat = k := UInt64.toNat_ofNat_of_lt' (by
        show k < 18446744073709551616; omega)
      have one : ((1 : UInt64) <<< UInt64.ofNat k).toNat = 2 ^ k := by
        rw [one_shiftLeft (by omega), hi]
      have e : x = (x ^^^ 1 <<< UInt64.ofNat k) ^^^ 1 <<< UInt64.ofNat k := by
        rw [UInt64.xor_assoc, UInt64.xor_self, UInt64.xor_zero]
      rw [e, hf, hg, h k (by omega), ih (by omega) _ (by
        refine Nat.lt_pow_two_of_testBit _ fun i hi => ?_
        rw [UInt64.toNat_xor, Nat.testBit_xor, one, Nat.testBit_two_pow]
        by_cases hki : k = i
        · subst hki
          rw [Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt (by omega) hx]; simp
        · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx
            (Nat.pow_le_pow_right (by decide) (by omega)))]; simp [hki])]
  exact this 64 (Nat.le_refl _) x x.toNat_lt

/-- **The polynomial.** After a word and five of zeros, the state is what it is after the four places
that the word moves to. Both sides are linear, so the kernel checks this for each of the 64 bits. -/
theorem moved (v : UInt64) :
    wordStep (wordStep (wordStep (wordStep (wordStep (wordStep v))))) =
      wordStep (wordStep (wordStep (wordStep ((v <<< 17) ^^^ (v <<< 55)) ^^^
        ((v >>> 47) ^^^ (v >>> 9) ^^^ (v <<< 19))) ^^^ ((v >>> 45) ^^^ (v <<< 44))) ^^^ (v >>> 20)) := by
  refine linear_eq
    (f := fun v => wordStep (wordStep (wordStep (wordStep (wordStep (wordStep v))))))
    (g := fun v => wordStep (wordStep (wordStep (wordStep ((v <<< 17) ^^^ (v <<< 55)) ^^^
      ((v >>> 47) ^^^ (v >>> 9) ^^^ (v <<< 19))) ^^^ ((v >>> 45) ^^^ (v <<< 44))) ^^^ (v >>> 20)))
    (fun a b => by simp only [wordStep_xor]) (fun a b => ?_) (by decide +kernel) v
  simp only [UInt64.shiftLeft_xor, UInt64.shiftRight_xor, wordStep_xor]
  ac_rfl

/-! ## Moving a word -/

section

attribute [local irreducible] wordStep

/-- The state after some words, where `a` to `f` are still to be added to the first five. -/
noncomputable def run : (a b d e f : UInt64) → List UInt64 → UInt64
  | a, _, _, _, _, [] => a
  | a, b, d, e, f, w :: ws => run (b ^^^ wordStep (a ^^^ w)) d e f 0 ws

theorem run_xor (ws : List UInt64) : ∀ a b d e f a' b' d' e' f' : UInt64,
    run (a ^^^ a') (b ^^^ b') (d ^^^ d') (e ^^^ e') (f ^^^ f') ws =
      run a b d e f ws ^^^ run a' b' d' e' f' (ws.map fun _ => 0) := by
  induction ws with
  | nil => intros; rfl
  | cons w ws ih =>
    intro a b d e f a' b' d' e' f'
    simp only [run, List.map_cons, UInt64.xor_zero]
    rw [← ih, UInt64.xor_zero, show a ^^^ a' ^^^ w = (a ^^^ w) ^^^ a' by ac_rfl, wordStep_xor]
    congr 1
    ac_rfl

/-- **A word can move,** if five more follow. -/
theorem run_fold (a b d e f w : UInt64) (ws : List UInt64) (h : 5 ≤ ws.length) :
    run a b d e f (w :: ws) =
      let v := a ^^^ w
      run b (d ^^^ (v <<< 17) ^^^ (v <<< 55)) (e ^^^ (v >>> 47) ^^^ (v >>> 9) ^^^ (v <<< 19))
        (f ^^^ (v >>> 45) ^^^ (v <<< 44)) (v >>> 20) ws := by
  dsimp only
  rw [run]
  generalize a ^^^ w = v
  have h1 := run_xor ws b d e f 0 (wordStep v) 0 0 0 0
  have h2 := run_xor ws b d e f 0 0 ((v <<< 17) ^^^ (v <<< 55))
    ((v >>> 47) ^^^ (v >>> 9) ^^^ (v <<< 19)) ((v >>> 45) ^^^ (v <<< 44)) (v >>> 20)
  simp only [UInt64.xor_zero, UInt64.zero_xor, ← UInt64.xor_assoc] at h1 h2
  rw [h1, h2]
  refine congrArg _ ?_
  have z : wordStep 0 = 0 := linear_zero wordStep_xor
  have key := moved v
  match ws, h with
  | w1 :: w2 :: w3 :: w4 :: w5 :: ws, _ =>
    simp only [List.map_cons, run, UInt64.xor_zero, UInt64.zero_xor, z]
    rw [key]
    simp only [UInt64.xor_comm]

end

/-! ## Words and the specification -/

theorem bitStep_even {x : UInt64} {m : Nat} (h : x.toNat = 2 * m) : (bitStep x).toNat = m := by
  have e : x &&& 1 = 0 := by
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_and]
    refine (Nat.and_two_pow_sub_one_eq_mod x.toNat 1).trans ?_
    simp only [UInt64.reduceToNat]; omega
  rw [bitStep, e, show (0xedb88320 &&& (0 - 0) : UInt64) = 0 from by decide, UInt64.xor_zero,
    UInt64.toNat_shiftRight]
  simp only [UInt64.reduceToNat, Nat.reduceMod, Nat.shiftRight_eq_div_pow]
  omega

/-- The higher bytes only move down. -/
theorem byteStep_high {x : UInt64} {m : Nat} (h : x.toNat = 256 * m) : (byteStep x).toNat = m := by
  iterate 8 refine bitStep_even (m := _) ?_
  rw [h]; omega

/-- A byte. -/
theorem byteStep_eq (x : UInt32) (b : UInt8) :
    byteStep (x.toUInt64 ^^^ b.toUInt64) = (crcByte x b).toUInt64 := by
  have one : ∀ y : UInt32, y &&& 1 = 0 ∨ y &&& 1 = 1 := fun y => by
    have h : (y &&& 1).toNat = y.toNat % 2 := by
      rw [UInt32.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod y.toNat 1
    rcases Nat.mod_two_eq_zero_or_one y.toNat with e | e
    · exact .inl (UInt32.toNat_inj.mp (h.trans e))
    · exact .inr (UInt32.toNat_inj.mp (h.trans e))
  have bit : ∀ y : UInt32, bitStep y.toUInt64 = (crcBit y).toUInt64 := fun y => by
    have h : y.toUInt64 &&& 1 = (y &&& 1).toUInt64 := rfl
    have s : y.toUInt64 >>> 1 = (y >>> 1).toUInt64 := by
      rw [UInt32.toUInt64_shiftRight]; rfl
    rw [bitStep, crcBit, h, s]
    rcases one y with e | e <;> rw [e]
    · exact UInt64.xor_zero
    · rfl
  rw [show b.toUInt64 = b.toUInt32.toUInt64 from rfl, ← UInt32.toUInt64_xor]
  simp only [byteStep, crcByte, bit]

/-- The steps for so many bytes. -/
noncomputable def steps : Nat → UInt64 → UInt64
  | 0, x => x
  | k + 1, x => steps k (byteStep x)

theorem steps_eq (l : List UInt8) : ∀ (c : UInt32) (v : UInt64), l.length ≤ 8 →
    v.toNat = littleEndian l → steps l.length (c.toUInt64 ^^^ v) = (l.foldl crcByte c).toUInt64 := by
  induction l with
  | nil =>
    intro c v _ hv
    rw [show v = 0 from UInt64.toNat_inj.mp hv, UInt64.xor_zero]; rfl
  | cons b l ih =>
    intro c v hl hv
    simp only [List.length_cons] at hl
    have small := littleEndian_lt l
    have hp : 256 ^ l.length ≤ 256 ^ 7 := Nat.pow_le_pow_right (by decide) (by omega)
    have hb := b.toNat_lt
    simp only [Nat.reducePow] at hp
    rw [littleEndian] at hv
    have hm : (UInt64.ofNat (littleEndian l)).toNat = littleEndian l :=
      UInt64.toNat_ofNat_of_lt' (by show _ < 18446744073709551616; omega)
    have hh : (UInt64.ofNat (256 * littleEndian l)).toNat = 256 * littleEndian l :=
      UInt64.toNat_ofNat_of_lt' (by show _ < 18446744073709551616; omega)
    have e : v = b.toUInt64 ^^^ .ofNat (256 * littleEndian l) := by
      apply UInt64.toNat_inj.mp
      rw [UInt64.toNat_xor, hh, hv, UInt8.toNat_toUInt64]
      apply Nat.eq_of_testBit_eq
      intro i
      rw [Nat.testBit_xor, Nat.add_comm, show 256 = 2 ^ 8 from rfl,
        Nat.testBit_two_pow_mul_add _ (by omega), Nat.testBit_two_pow_mul]
      by_cases hi : i < 8
      · simp [hi, show ¬ 8 ≤ i by omega]
      · rw [Nat.testBit_lt_two_pow (x := b.toNat) (Nat.lt_of_lt_of_le hb
          (show 2 ^ 8 ≤ 2 ^ i from Nat.pow_le_pow_right (by decide) (by omega)))]
        simp [hi, show 8 ≤ i by omega]
    have down : byteStep (.ofNat (256 * littleEndian l)) = .ofNat (littleEndian l) :=
      UInt64.toNat_inj.mp ((byteStep_high hh).trans hm.symm)
    rw [List.length_cons, steps, e, ← UInt64.xor_assoc]
    have lin : ∀ a b, byteStep (a ^^^ b) = byteStep a ^^^ byteStep b := fun a b => by
      simp only [byteStep, bitStep_xor]
    rw [lin, byteStep_eq, down, List.foldl_cons]
    exact ih _ _ (by omega) hm

/-- Eight bytes. -/
theorem wordStep_eq (l : List UInt8) (hl : l.length = 8) (c : UInt32) (v : UInt64)
    (hv : v.toNat = littleEndian l) :
    wordStep (c.toUInt64 ^^^ v) = (l.foldl crcByte c).toUInt64 := by
  rw [← steps_eq l c v (by omega) hv, hl]; rfl

/-- The words that `k` groups of eight bytes make. -/
noncomputable def wordsOf (l : List UInt8) : Nat → List UInt64
  | 0 => []
  | k + 1 => .ofNat (littleEndian (l.take 8)) :: wordsOf (l.drop 8) k

theorem wordsOf_length (k : Nat) : ∀ l, (wordsOf l k).length = k := by
  induction k with
  | zero => exact fun _ => rfl
  | succ k ih => exact fun l => congrArg (· + 1) (ih _)

theorem word_toNat (l : List UInt8) :
    (UInt64.ofNat (littleEndian (l.take 8))).toNat = littleEndian (l.take 8) :=
  UInt64.toNat_ofNat_of_lt' (Nat.lt_of_lt_of_le (littleEndian_lt _) (Nat.le_trans
    (Nat.pow_le_pow_right (by decide) (by rw [List.length_take]; exact Nat.min_le_left _ _))
    (by decide)))

/-- **Whole words.** With nothing to add, the state is the specification's. -/
theorem run_words (k : Nat) : ∀ (l : List UInt8) (c : UInt32), 8 * k ≤ l.length →
    run c.toUInt64 0 0 0 0 (wordsOf l k) = ((l.take (8 * k)).foldl crcByte c).toUInt64 := by
  induction k with
  | zero => intro l c _; simp [wordsOf, run]
  | succ k ih =>
    intro l c hl
    rw [wordsOf, run, UInt64.zero_xor,
      wordStep_eq (l.take 8) (by rw [List.length_take]; omega) c _ (word_toNat l),
      ih _ _ (by rw [List.length_drop]; omega), show 8 * (k + 1) = 8 + 8 * k by omega, List.take_add,
      List.foldl_append]

end LeanGz.Core.Crc32

/-!
## The loops

They keep one thing true: the state after the words that are left, with what is still to be added
to them, is the specification's after all whole words. What the core loads and how often it goes
round depends on the length alone.
-/

namespace LeanGz.Core.Crc32

variable {n : UInt64}

/-- The state that a checksum stands for, and back. -/
theorem flip_eq (x : UInt32) : x.toUInt64 ^^^ 0xffffffff = (~~~x).toUInt64 := by
  have h : x ^^^ 0xffffffff = ~~~x := by
    apply UInt32.toBitVec_inj.mp
    exact BitVec.xor_allOnes
  exact (UInt32.toUInt64_xor x 0xffffffff).symm.trans (congrArg _ h)

/-- From `m` to `m'` there were `k` rounds, only loads, and no change. -/
def Reads (m m' : Mem n 0 0) (k : Nat) : Prop :=
  m'.now = m.now ∧ m'.rounds = m.rounds + k ∧
    ((∀ a ∈ m.log, a.store = false) → ∀ a ∈ m'.log, a.store = false)

/-- A round that loads something. -/
theorem Reads.load {m m' : Mem n 0 0} {k : Nat} (h : Reads m m' k) (i size : UInt64) (hi) :
    Reads m (m'.noteInput i size hi) k :=
  ⟨by rw [Mem.now_noteInput, h.1], by rw [Mem.rounds_noteInput, h.2.1], fun ho a ha => by
    rw [Mem.log_noteInput] at ha
    rcases ha with _ | ⟨_, ha⟩
    · rfl
    · exact h.2.2 ho a ha⟩

theorem Reads.tick {m m' : Mem n 0 0} {k : Nat} (h : Reads m m' k) : Reads m m'.tick (k + 1) :=
  ⟨by rw [Mem.now_tick, h.1], by rw [Mem.rounds_tick, h.2.1, Nat.add_assoc], by
    rw [Mem.log_tick]; exact h.2.2⟩

/-- The state after the first `i` bytes. -/
noncomputable def after (t : Input n) (crc : UInt32) (i : Nat) : UInt32 := (t.bytes.take i).foldl crcByte crc

theorem lastBytes_ends (t : Input n) (count i a : UInt64) (m : Mem n 0 0) (h : Fit n 1 count i)
    (start : UInt32) (ha : a = (after t start i.toNat).toUInt64) :
    Reads m (lastBytes t count i a m h).mem count.toNat ∧
      (lastBytes t count i a m h).value =
        (~~~ after t start (i.toNat + count.toNat)).toUInt64 := by
  unfold lastBytes
  refine loop_rule (fun left i' a' _ _ m' => ∃ k, i'.toNat = i.toNat + k ∧
      k + left.toNat = count.toNat ∧ Reads m m' k ∧ a' = (after t start i'.toNat).toUInt64)
    (fun r : Reply n 0 0 => Reads m r.mem count.toNat ∧
      r.value = (~~~ after t start (i.toNat + count.toNat)).toUInt64) ?_ ?_ h
    ⟨0, rfl, Nat.zero_add _, ⟨rfl, rfl, id⟩, ha⟩
  · rintro left i' a' _ _ m' h0 hfit ⟨k, hi, hk, hr, hv⟩
    have e := toNat_pred h0
    simp only [Fit, UInt64.reduceToNat] at hfit
    have next : (i' + 1).toNat = i'.toNat + 1 := toNat_add_of_le (z := n) (by
      simp only [UInt64.reduceToNat]; omega)
    refine ⟨k + 1, by omega, by omega, hr.tick.load _ _ _, ?_⟩
    have hlt : i'.toNat < t.bytes.length := by rw [t.sized]; omega
    rw [next, after, List.take_succ_eq_append_getElem hlt, List.foldl_append, hv]
    have := byteStep_eq (after t start i'.toNat) t.bytes[i'.toNat]
    rw [List.getElem_eq_getD (fallback := 0)] at this ⊢
    exact this
  · rintro i' a' _ _ m' _ ⟨k, hi, hk, hr, hv⟩
    have hk : k = count.toNat := by simpa using hk
    subst hk
    refine ⟨by rw [Mem.mem_reply]; exact hr, ?_⟩
    rw [← hi, ← flip_eq, ← hv]; rfl

theorem lastWords_ends (t : Input n) (count i a b d e f : UInt64) (m : Mem n 0 0)
    (h : Fit n 8 count i) (hc : count.toNat = (n.toNat - i.toNat) / 8) (start : UInt32)
    (ha : run a b d e f (wordsOf (t.bytes.drop i.toNat) count.toNat) =
      (after t start (i.toNat + 8 * count.toNat)).toUInt64) :
    (∃ k, k + i.toNat ≤ n.toNat ∧ Reads m (lastWords t count i a b d e f m h).mem k) ∧
      (lastWords t count i a b d e f m h).value = (~~~ t.bytes.foldl crcByte start).toUInt64 := by
  unfold lastWords
  refine wideLoop_rule (fun left i' a b d e f m' => ∃ k, i'.toNat = i.toNat + 8 * k ∧
      k + left.toNat = count.toNat ∧ Reads m m' k ∧
      run a b d e f (wordsOf (t.bytes.drop i'.toNat) left.toNat) =
        (after t start (i.toNat + 8 * count.toNat)).toUInt64)
    (fun r : Reply n 0 0 => (∃ k, k + i.toNat ≤ n.toNat ∧ Reads m r.mem k) ∧
      r.value = (~~~ t.bytes.foldl crcByte start).toUInt64) ?_ ?_ h
    ⟨0, rfl, Nat.zero_add _, ⟨rfl, rfl, id⟩, ha⟩
  · rintro left i' a b d e f m' h0 hfit ⟨k, hi, hk, hr, hv⟩
    have e' := toNat_pred h0
    simp only [Fit, UInt64.reduceToNat] at hfit
    have next : (i' + 8).toNat = i'.toNat + 8 := toNat_add_of_le (z := n) (by
      simp only [UInt64.reduceToNat]; omega)
    refine ⟨k + 1, by omega, by omega, hr.tick.load _ _ _, ?_⟩
    rw [← e', wordsOf, run, List.drop_drop] at hv
    rw [next]
    exact hv
  · rintro i' a b d e f m' hfit ⟨k, hi, hk, hr, hv⟩
    have hk : k = count.toNat := by simpa using hk
    subst hk
    have hle : i'.toNat ≤ n.toNat := Nat.le_trans (Nat.le_add_right _ _) hfit
    have hsub : (n - i').toNat = n.toNat - i'.toNat := UInt64.toNat_sub_of_le n i' hle
    have ⟨⟨f1, f2, f3⟩, fv⟩ := lastBytes_ends t (n - i') i' a m' (by
      simp only [Fit, UInt64.reduceToNat]; omega) start (by rw [hi]; exact hv)
    refine ⟨⟨count.toNat + (n - i').toNat, by omega, f1.trans hr.1, f2.trans (by
      have := hr.2.1; omega), fun ho => f3 (hr.2.2 ho)⟩, fv.trans ?_⟩
    rw [after, List.take_of_length_le (by rw [t.sized]; omega)]

/-- Four words move in a round. -/
theorem run_round (l : List UInt8) (q : Nat) (hq : 5 ≤ q) (a b d e f r : UInt64)
    (h : run a b d e f (wordsOf l (q + 4)) = r) :
    let w (k : Nat) := UInt64.ofNat (littleEndian ((l.drop k).take 8))
    let go (w a b d e f : UInt64) (next : (a b d e f : UInt64) → Prop) : Prop :=
      let v := a ^^^ w
      next b (d ^^^ (v <<< 17) ^^^ (v <<< 55)) (e ^^^ (v >>> 47) ^^^ (v >>> 9) ^^^ (v <<< 19))
        (f ^^^ (v >>> 45) ^^^ (v <<< 44)) (v >>> 20)
    go (w 0) a b d e f fun a b d e f => go (w 8) a b d e f fun a b d e f =>
      go (w 16) a b d e f fun a b d e f => go (w 24) a b d e f fun a b d e f =>
        run a b d e f (wordsOf (l.drop 32) q) = r := by
  have len := wordsOf_length
  simp only [wordsOf, List.drop_drop, Nat.reduceAdd] at h
  rw [run_fold _ _ _ _ _ _ _ (by simp only [List.length_cons, len]; omega),
    run_fold _ _ _ _ _ _ _ (by simp only [List.length_cons, len]; omega),
    run_fold _ _ _ _ _ _ _ (by simp only [List.length_cons, len]; omega),
    run_fold _ _ _ _ _ _ _ (by simp only [len]; omega)] at h
  exact h

theorem goOn_ends (t : Input n) (crc : UInt32) (m : Mem n 0 0) :
    (∃ k, k ≤ n.toNat ∧ Reads m (goOn crc.toUInt64 t m).mem k) ∧
      (goOn crc.toUInt64 t m).value = (~~~ t.bytes.foldl crcByte (~~~ crc)).toUInt64 := by
  have hl := t.sized
  have hf := folds_le n
  unfold goOn
  refine wideLoop_rule (fun left i a b d e f m' => ∃ k, i.toNat = 32 * k ∧
      k + left.toNat = (folds n).toNat ∧ Reads m m' k ∧
      run a b d e f (wordsOf (t.bytes.drop i.toNat) ((n.toNat - i.toNat) / 8)) =
        (after t (~~~ crc) (8 * (n.toNat / 8))).toUInt64)
    (fun r : Reply n 0 0 => (∃ k, k ≤ n.toNat ∧ Reads m r.mem k) ∧
      r.value = (~~~ t.bytes.foldl crcByte (~~~ crc)).toUInt64) ?_ ?_ _
    ⟨0, rfl, Nat.zero_add _, ⟨rfl, rfl, id⟩, by
      rw [flip_eq]; exact run_words _ _ _ (by simp only [List.drop_zero, UInt64.toNat_zero]; omega)⟩
  · rintro left i a b d e f m' h0 hfit ⟨k, hi, hk, hr, hv⟩
    have e' := toNat_pred h0
    have next : ∀ x : UInt64, x.toNat ≤ 32 → (i + x).toNat = i.toNat + x.toNat := fun x hx =>
      toNat_add_of_le (z := n) (by omega)
    refine ⟨k + 1, by rw [next 32 (by decide)]; simp only [UInt64.reduceToNat]; omega, by omega,
      (((hr.tick.load _ _ _).load _ _ _).load _ _ _).load _ _ _, ?_⟩
    have n0 := next 0 (by decide)
    have n8 := next 8 (by decide)
    have n16 := next 16 (by decide)
    have n24 := next 24 (by decide)
    have n32 := next 32 (by decide)
    simp only [UInt64.reduceToNat] at n0 n8 n16 n24 n32
    have := run_round (t.bytes.drop i.toNat) ((n.toNat - (i + 32).toNat) / 8) (by omega) a b d e f _
      ((congrArg (fun k => run a b d e f (wordsOf (t.bytes.drop i.toNat) k)) (by omega)).trans hv)
    simp only [List.drop_drop, Nat.add_zero, ← n8, ← n16, ← n24, ← n32] at this
    exact this
  · rintro i a b d e f m' hfit ⟨k, hi, hk, hr, hv⟩
    have hle : i.toNat ≤ n.toNat := Nat.le_trans (Nat.le_add_right _ _) hfit
    have hc : ((n - i) >>> 3).toNat = (n.toNat - i.toNat) / 8 := by
      rw [UInt64.toNat_shiftRight, UInt64.toNat_sub_of_le n i hle]
      exact Nat.shiftRight_eq_div_pow _ _
    have ⟨⟨k', hk', f1, f2, f3⟩, fv⟩ := lastWords_ends t ((n - i) >>> 3) i a b d e f m' (by
      simp only [Fit, UInt64.reduceToNat]; omega) hc (~~~ crc) (by
        rw [hc, hv]; congr 2; omega)
    exact ⟨⟨k + k', by omega, f1.trans hr.1, f2.trans (by have := hr.2.1; omega),
      fun ho => f3 (hr.2.2 ho)⟩, fv⟩

theorem update_ends (t : Input n) (crc : UInt32) (m : Mem n 0 0) :
    (∃ k, k ≤ n.toNat ∧ Reads m (update n crc.toUInt64 t m).mem k) ∧
      (update n crc.toUInt64 t m).value = (~~~ t.bytes.foldl crcByte (~~~ crc)).toUInt64 :=
  goOn_ends t crc m

end LeanGz.Core.Crc32

namespace LeanGz

open Core Core.Crc32

/-- The core that runs, as its caller sees it. It has no tables, so there is nothing to prepare and it
needs no work area. A length that no caller can hand over is the only thing it does not pass on. -/
noncomputable def crc32Checksum : Checksum where
  workWords := 0
  prepare work := (work, [], 0)
  update work crc input :=
    if input.length < 2 ^ 63 then
      let r := Core.Crc32.update (.ofNat input.length) crc.toUInt64
        (handed _ 0 input)
        (given _ 0 0 ⟨fun _ => 0, work⟩)
      (r.value.toUInt32, r.mem.log.reverse, r.mem.rounds)
    else (crc, [], 0)

/-- The accesses on a memory's list are allowed, first to last, where there is no output. -/
theorem allAllowed_log {n w : UInt64} (m : Mem n 0 w) {size : Nat} (h : n.toNat = size) :
    AllAllowed m.log.reverse size 0 (8 * w.toNat) := fun earlier a later e =>
  have inside := m.inside a (List.mem_reverse.mp (e ▸ by simp))
  h ▸ inside.allowed (inside.readsBack earlier)

theorem crc32_keeps : Crc32.Promise crc32Checksum where
  exact work done input h := by
    have ends := update_ends (n := .ofNat input.length)
      (handed _ 0 input) (crc32 done)
      (given _ 0 0 ⟨fun _ => 0, work⟩)
    simp only [crc32Checksum, ite_eq_left h]
    rw [ends.2, UInt32.toUInt32_toUInt64,
      bytes_handed _ (UInt64.toNat_ofNat_of_lt' (Nat.lt_trans h (by decide))).symm]
    simp only [crc32, UInt32.not_not, List.foldl_append]
  prepare_in_bounds _ := fun earlier a later e => absurd e (by simp [crc32Checksum])
  changes_are_stores _ _ hi := absurd rfl hi
  update_in_bounds work crc input h := by
    have e : (UInt64.ofNat input.length).toNat = input.length :=
      UInt64.toNat_ofNat_of_lt' (Nat.lt_trans h (by decide))
    simp only [crc32Checksum, ite_eq_left h]
    refine ⟨allAllowed_log _ e, fun a ha => ?_⟩
    obtain ⟨_, _, _, _, loads⟩ := (update_ends (n := .ofNat input.length) (handed _ 0 input) crc
      (given _ 0 0 ⟨fun _ => 0, work⟩)).1
    exact loads (fun _ h => by rw [log_given] at h; cases h) a (List.mem_reverse.mp ha)
  prepare_bounded _ := Nat.zero_le _
  update_bounded work crc input h := by
    have e : (UInt64.ofNat input.length).toNat = input.length :=
      UInt64.toNat_ofNat_of_lt' (Nat.lt_trans h (by decide))
    obtain ⟨k, hk, _, hr, _⟩ := (update_ends (n := .ofNat input.length) (handed _ 0 input) crc
      (given _ 0 0 ⟨fun _ => 0, work⟩)).1
    simp only [crc32Checksum, ite_eq_left h, hr, rounds_given]
    omega

end LeanGz
