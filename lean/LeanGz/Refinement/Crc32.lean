-- SPDX-License-Identifier: MIT
import LeanGz.Promises
import LeanGz.Refinement.Fold

/-!
# The checksum core does what the specification says

Its loops keep one thing true: the state after the words that are left, with what is still to be added
to them, is the specification's after all whole words. `Fold.lean` has the reasons. What the core loads
and how often it goes round depends on the length alone.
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
  ⟨h.1, h.2.1, fun ho a ha => by
    rcases ha with _ | ⟨_, ha⟩
    · rfl
    · exact h.2.2 ho a ha⟩

theorem Reads.tick {m m' : Mem n 0 0} {k : Nat} (h : Reads m m' k) : Reads m m'.tick (k + 1) :=
  ⟨h.1, by show m'.rounds + 1 = _; have := h.2.1; omega, h.2.2⟩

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
    refine ⟨hr, ?_⟩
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
    if h : input.length < 2 ^ 63 then
      let r := Core.Crc32.update (.ofNat input.length) crc.toUInt64
        ⟨input, (UInt64.toNat_ofNat_of_lt' (Nat.lt_trans h (by decide))).symm⟩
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
      ⟨input, (UInt64.toNat_ofNat_of_lt' (Nat.lt_trans h (by decide))).symm⟩ (crc32 done)
      (given _ 0 0 ⟨fun _ => 0, work⟩)
    simp only [crc32Checksum, dite_eq_left h]
    rw [ends.2, UInt32.toUInt32_toUInt64]
    simp only [crc32, UInt32.not_not, List.foldl_append]
  prepare_in_bounds _ := fun earlier a later e => absurd e (by simp [crc32Checksum])
  changes_are_stores _ _ hi := absurd rfl hi
  update_in_bounds work crc input h := by
    have e : (UInt64.ofNat input.length).toNat = input.length :=
      UInt64.toNat_ofNat_of_lt' (Nat.lt_trans h (by decide))
    simp only [crc32Checksum, dite_eq_left h]
    refine ⟨allAllowed_log _ e, fun a ha => ?_⟩
    obtain ⟨_, _, _, _, loads⟩ := (update_ends (n := .ofNat input.length) ⟨input, e.symm⟩ crc
      (given _ 0 0 ⟨fun _ => 0, work⟩)).1
    exact loads (fun _ h => by cases h) a (List.mem_reverse.mp ha)
  prepare_bounded _ := Nat.zero_le _
  update_bounded work crc input h := by
    have e : (UInt64.ofNat input.length).toNat = input.length :=
      UInt64.toNat_ofNat_of_lt' (Nat.lt_trans h (by decide))
    obtain ⟨k, hk, _, hr, _⟩ := (update_ends (n := .ofNat input.length) ⟨input, e.symm⟩ crc
      (given _ 0 0 ⟨fun _ => 0, work⟩)).1
    simp only [crc32Checksum, dite_eq_left h, hr]
    show 0 + k ≤ _
    omega

end LeanGz
