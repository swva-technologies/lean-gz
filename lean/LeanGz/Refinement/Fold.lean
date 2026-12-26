-- SPDX-License-Identifier: MIT
import LeanGz.Core.Crc32
import LeanGz.Memory.Refinement
import LeanGz.Spec.Crc32
import LeanGz.Words.Refinement

/-!
# Moving a word of the input keeps its checksum

A step of CRC-32 is linear, so the state after some words is an exclusive or of what each bit adds.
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
