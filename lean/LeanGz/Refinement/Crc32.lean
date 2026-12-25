-- SPDX-License-Identifier: MIT
import LeanGz.Core.Crc32
import LeanGz.Refinement.Memory
import LeanGz.Theorems.Crc32

/-!
# The checksum core does what the specification says

The core's state is always the specification's, in a word of 64 bits. `prepare` leaves
the work area `Filled`, and with such tables each round of `update` takes the state over the
bytes that it read. What `update` loads and how often it goes round does not depend on the tables.
-/

namespace LeanGz.Core.Crc32

/-! ## Words and states -/

theorem byteStep_eq (x : UInt32) : byteStep x.toUInt64 = (crcShift x).toUInt64 := by
  have bit : ∀ y : UInt32, bitStep y.toUInt64 = (crcBit y).toUInt64 := fun y => by
    have h : y.toUInt64 &&& 1 = (y &&& 1).toUInt64 := rfl
    have s : y.toUInt64 >>> 1 = (y >>> 1).toUInt64 := by
      rw [UInt32.toUInt64_shiftRight]; rfl
    rw [bitStep, crcBit, h, s]
    rcases and_one y with e | e <;> rw [e]
    · exact UInt64.xor_zero
    · rfl
  simp only [byteStep, crcShift, bit]

theorem low_eq (x : UInt64) : low x = x.toUInt32.toUInt64 := by
  apply UInt64.toNat_inj.mp
  rw [low, UInt64.toNat_and]
  exact (Nat.and_two_pow_sub_one_eq_mod x.toNat 32).trans (by simp)

/-- The state that a checksum stands for, and back. -/
theorem flip_eq (x : UInt32) : x.toUInt64 ^^^ 0xffffffff = (~~~x).toUInt64 := by
  have h : x ^^^ 0xffffffff = ~~~x := by
    apply UInt32.toBitVec_inj.mp
    exact BitVec.xor_allOnes
  exact (UInt32.toUInt64_xor x 0xffffffff).symm.trans (congrArg _ h)

/-- Byte `k` of a word. -/
theorem byte_eq (x s : UInt64) (k : Nat) (hs : s.toNat = 8 * k) (hk : k < 8) :
    (x >>> s).toUInt8 = UInt8.ofNat (x.toNat / 256 ^ k) := by
  apply UInt8.toNat_inj.mp
  rw [UInt64.toNat_toUInt8, UInt64.toNat_shiftRight, hs,
    Nat.mod_eq_of_lt (show 8 * k < 64 by omega), Nat.shiftRight_eq_div_pow, Nat.pow_mul,
    UInt8.toNat_ofNat']

/-! ## The tables -/

/-- What the word for byte `b` in table `j` holds. -/
def entry (j b : Nat) : UInt64 :=
  (crcShare (2 * j + 1) (.ofNat b)).toUInt64 ||| ((crcShare (2 * j + 2) (.ofNat b)).toUInt64 <<< 32)

theorem low_entry (j b : Nat) : low (entry j b) = (crcShare (2 * j + 1) (.ofNat b)).toUInt64 := by
  rw [low_eq, entry]
  generalize crcShare (2 * j + 1) (.ofNat b) = x
  generalize crcShare (2 * j + 2) (.ofNat b) = y
  have h : (y.toUInt64 <<< 32).toUInt32 = 0 := by
    apply UInt32.toNat_inj.mp
    simp [Nat.shiftLeft_eq]
  rw [UInt64.toUInt32_or, h, UInt32.toUInt32_toUInt64, UInt32.or_zero]

theorem high_entry (j b : Nat) : entry j b >>> 32 = (crcShare (2 * j + 2) (.ofNat b)).toUInt64 := by
  rw [entry]
  generalize crcShare (2 * j + 1) (.ofNat b) = x
  generalize crcShare (2 * j + 2) (.ofNat b) = y
  have hx := x.toNat_lt
  have hy := y.toNat_lt
  have h1 : x.toUInt64 >>> 32 = 0 := by
    apply UInt64.toNat_inj.mp
    simp [Nat.shiftRight_eq_div_pow]; omega
  have h2 : (y.toUInt64 <<< 32) >>> 32 = y.toUInt64 := by
    apply UInt64.toNat_inj.mp
    simp [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]; omega
  rw [UInt64.shiftRight_or, h1, h2, UInt64.zero_or]

/-- The tables are filled for the bytes below `b`. -/
def Filled (work : Nat → UInt64) (b : Nat) : Prop :=
  ∀ j k, j < 4 → k < b → work (256 * j + k) = entry j k

theorem prepare_ends (m : Mem 0 0 1024) :
    Filled (prepare m).now.work 256 ∧ (prepare m).rounds = m.rounds + 256 ∧
      (prepare m).before = m.before := by
  unfold prepare
  refine loop_rule (fun left b _ _ _ m' => b.toNat + left.toNat = 256 ∧
      Filled m'.now.work b.toNat ∧ m'.rounds = m.rounds + b.toNat ∧ m'.before = m.before)
    (fun m' : Mem 0 0 1024 => Filled m'.now.work 256 ∧ m'.rounds = m.rounds + 256 ∧
      m'.before = m.before) ?_ ?_ rfl ⟨rfl, fun _ _ _ h => absurd h (Nat.not_lt_zero _), rfl, rfl⟩
  · rintro left b _ _ _ m' h0 _ ⟨hb, hf, hr, hm⟩
    have e := toNat_pred h0
    have next : (b + 1).toNat = b.toNat + 1 :=
      toNat_add_of_le (z := 256) (by simp only [UInt64.reduceToNat]; omega)
    have at_ : ∀ t : UInt64, t.toNat ≤ 768 → (t + b).toNat = t.toNat + b.toNat := fun t ht =>
      toNat_add_of_le (z := 1024) (by simp only [UInt64.reduceToNat]; omega)
    have a0 := at_ 0 (by decide)
    have a1 := at_ 256 (by decide)
    have a2 := at_ 512 (by decide)
    have a3 := at_ 768 (by decide)
    simp only [UInt64.reduceToNat] at a0 a1 a2 a3
    have eb : b = (UInt32.ofNat b.toNat).toUInt64 := by
      apply UInt64.toNat_inj.mp
      simp; omega
    have shift : ∀ k x, crcShift (crcShare k x) = crcShare (k + 1) x := fun k x =>
      crcShare_add 1 k x
    have one : ∀ x, crcShift x = crcShare 1 x := fun _ => rfl
    refine ⟨by omega, fun j k hj hk => ?_, ?_, hm⟩
    · simp only [Mem.work_setWork, a0, a1, a2, a3, Mem.now_tick]
      by_cases hkb : k = b.toNat
      · subst hkb
        have hj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
        rw [eb]
        simp only [byteStep_eq, shift, one]
        rw [← eb]
        rcases hj with rfl | rfl | rfl | rfl
        · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]; rfl
        · rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]; rfl
        · rw [if_neg (by omega), if_pos (by omega)]; rfl
        · rw [if_pos (by omega)]; rfl
      · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
        exact hf j k hj (by omega)
    · simp only [Mem.rounds_setWork, Mem.rounds_tick]; omega
  · rintro b _ _ _ m' _ ⟨hb, hf, hr, hm⟩
    have : b.toNat = 256 := by simpa using hb
    rw [this] at hf hr
    exact ⟨hf, hr, hm⟩

/-! ## A round -/

/-- Looking up a byte in filled tables. -/
theorem filled_at {work : Nat → UInt64} (h : Filled work 256) (table x : UInt64) (j : Nat)
    (hj : j < 4) (ht : table.toNat = 256 * j) :
    work (table + (x &&& 255)).toNat = entry j x.toUInt8.toNat := by
  have hx := lowest x
  rw [toNat_add_of_le (z := 1024) (by simp only [UInt64.reduceToNat]; omega), ht, hx]
  rw [h j _ hj (Nat.mod_lt _ (by decide)), UInt64.toNat_toUInt8]

theorem ofNat_byte (b : UInt8) : UInt32.ofNat b.toNat = b.toUInt32 := by
  apply UInt32.toNat_inj.mp
  simp

theorem finish_round {work : Nat → UInt64} (h : Filled work 256) (x : UInt32) (b : UInt8) :
    low (work ((0 : UInt64) + ((x.toUInt64 ^^^ b.toUInt64) &&& 255)).toNat) ^^^
      (x.toUInt64 >>> 8) = (crcByte x b).toUInt64 := by
  have hb : (x.toUInt64 ^^^ b.toUInt64).toUInt8 = x.toUInt8 ^^^ b := by
    rw [UInt64.toUInt8_xor, UInt32.toUInt8_toUInt64, UInt8.toUInt8_toUInt64]
  rw [filled_at h 0 _ 0 (by decide) rfl, low_entry, hb, ofNat_byte, crc_one, UInt32.toUInt64_xor,
    UInt32.toUInt64_shiftRight]
  rfl

theorem update_round {work : Nat → UInt64} (h : Filled work 256) (c : UInt32) (v : UInt64)
    (l : List UInt8) (hl : l.length = 8) (hv : v.toNat = littleEndian l) :
    let x := c.toUInt64 ^^^ v
    let at_ (table y : UInt64) := work (table + (y &&& 255)).toNat
    (at_ 768 x >>> 32) ^^^ low (at_ 768 (x >>> 8)) ^^^ (at_ 512 (x >>> 16) >>> 32) ^^^
      low (at_ 512 (x >>> 24)) ^^^ (at_ 256 (x >>> 32) >>> 32) ^^^ low (at_ 256 (x >>> 40)) ^^^
      (at_ 0 (x >>> 48) >>> 32) ^^^ low (at_ 0 (x >>> 56)) = (l.foldl crcByte c).toUInt64 := by
  match l, hl with
  | [b0, b1, b2, b3, b4, b5, b6, b7], _ =>
  have hc := c.toNat_lt
  have split : ∀ (s : UInt64) (k : Nat), s.toNat = 8 * k → k < 8 →
      ((c.toUInt64 ^^^ v) >>> s).toUInt8 = UInt8.ofNat (c.toNat / 256 ^ k) ^^^
        [b0, b1, b2, b3, b4, b5, b6, b7].getD k 0 := fun s k hs hk => by
    rw [UInt64.shiftRight_xor, UInt64.toUInt8_xor, byte_eq _ s k hs hk, byte_eq _ s k hs hk, hv,
      littleEndian_byte]; rfl
  have s0 : (c.toUInt64 ^^^ v).toUInt8 = c.toUInt8 ^^^ b0 := by
    have := split 0 0 rfl (by decide)
    simpa using this
  have s1 : ((c.toUInt64 ^^^ v) >>> 8).toUInt8 = (c >>> 8).toUInt8 ^^^ b1 :=
    (split 8 1 rfl (by decide)).trans (congrArg (· ^^^ b1) (by
      apply UInt8.toNat_inj.mp; simp [Nat.shiftRight_eq_div_pow]))
  have s2 : ((c.toUInt64 ^^^ v) >>> 16).toUInt8 = (c >>> 16).toUInt8 ^^^ b2 :=
    (split 16 2 rfl (by decide)).trans (congrArg (· ^^^ b2) (by
      apply UInt8.toNat_inj.mp; simp [Nat.shiftRight_eq_div_pow]))
  have s3 : ((c.toUInt64 ^^^ v) >>> 24).toUInt8 = (c >>> 24).toUInt8 ^^^ b3 :=
    (split 24 3 rfl (by decide)).trans (congrArg (· ^^^ b3) (by
      apply UInt8.toNat_inj.mp; simp [Nat.shiftRight_eq_div_pow]))
  have none : ∀ k, 4 ≤ k → ∀ b : UInt8, UInt8.ofNat (c.toNat / 256 ^ k) ^^^ b = b := by
    intro k hk b
    have : 256 ^ 4 ≤ 256 ^ k := Nat.pow_le_pow_right (by decide) hk
    rw [Nat.div_eq_of_lt (Nat.lt_of_lt_of_le hc this)]
    exact UInt8.zero_xor
  have s4 := (split 32 4 rfl (by decide)).trans (none 4 (by decide) b4)
  have s5 := (split 40 5 rfl (by decide)).trans (none 5 (by decide) b5)
  have s6 := (split 48 6 rfl (by decide)).trans (none 6 (by decide) b6)
  have s7 := (split 56 7 rfl (by decide)).trans (none 7 (by decide) b7)
  simp only [filled_at h 768 _ 3 (by decide) rfl, filled_at h 512 _ 2 (by decide) rfl,
    filled_at h 256 _ 1 (by decide) rfl, filled_at h 0 _ 0 (by decide) rfl, low_entry, high_entry,
    s0, s1, s2, s3, s4, s5, s6, s7, ofNat_byte, ← UInt32.toUInt64_xor, crc_eight]

/-! ## The loops -/

variable {n c : UInt64}

/-- What a load of a word of the input gives. -/
theorem inputWord_toNat (m : Mem n c 1024) (t : Input n) (i : UInt64) (h) :
    (m.inputWord t i h).toNat = littleEndian ((t.bytes.drop i.toNat).take 8) := by
  refine UInt64.toNat_ofNat_of_lt' (Nat.lt_of_lt_of_le (littleEndian_lt _) (Nat.le_trans
    (Nat.pow_le_pow_right (by decide) (by rw [List.length_take]; exact Nat.min_le_left _ _))
    (by decide)))

/-- From `m` to `m'` there were `k` rounds, only loads, and no change. -/
def Reads (m m' : Mem n c 1024) (k : Nat) : Prop :=
  m'.now = m.now ∧ m'.rounds = m.rounds + k ∧
    ((∀ a ∈ m.log, a.store = false) → ∀ a ∈ m'.log, a.store = false)

/-- The state after the first `i` bytes. -/
def after (t : Input n) (crc : UInt32) (i : Nat) : UInt32 := (t.bytes.take i).foldl crcByte crc

theorem finish_ends (t : Input n) (count i crc : UInt64) (m : Mem n c 1024)
    (h : Fit n 1 count i crc 0 0) :
    Reads m (finish t count i crc m h).mem count.toNat ∧
      ∀ start, Filled m.now.work 256 → crc = (after t start i.toNat).toUInt64 →
        (finish t count i crc m h).value =
          (~~~ after t start (i.toNat + count.toNat)).toUInt64 := by
  unfold finish
  refine loop_rule (fun left i' crc' _ _ m' => ∃ k, i'.toNat = i.toNat + k ∧
      k + left.toNat = count.toNat ∧ Reads m m' k ∧
      ∀ start, Filled m.now.work 256 → crc = (after t start i.toNat).toUInt64 →
        crc' = (after t start i'.toNat).toUInt64)
    (fun r : Reply n c 1024 => Reads m r.mem count.toNat ∧
      ∀ start, Filled m.now.work 256 → crc = (after t start i.toNat).toUInt64 →
        r.value = (~~~ after t start (i.toNat + count.toNat)).toUInt64) ?_ ?_ h
    ⟨0, rfl, Nat.zero_add _, ⟨rfl, rfl, id⟩, fun _ _ h => h⟩
  · rintro left i' crc' _ _ m' h0 hfit ⟨k, hi, hk, ⟨r1, r2, r3⟩, hv⟩
    have e := toNat_pred h0
    simp only [Fit] at hfit
    have next : (i' + 1).toNat = i'.toNat + 1 := toNat_add_of_le (z := n) (by
      simp only [UInt64.reduceToNat]; omega)
    refine ⟨k + 1, by omega, by omega, ⟨r1, ?_, fun ho a ha => ?_⟩, fun start hf hc => ?_⟩
    · show m'.rounds + 1 = _; omega
    · rcases ha with _ | ⟨_, _ | ⟨_, ha⟩⟩
      · rfl
      · rfl
      · exact r3 ho a ha
    · have hlt : i'.toNat < t.bytes.length := by rw [t.sized]; omega
      rw [next, after, List.take_succ_eq_append_getElem hlt, List.foldl_append, hv start hf hc]
      have := finish_round (r1 ▸ hf) (after t start i'.toNat) t.bytes[i'.toNat]
      rw [List.getElem_eq_getD (fallback := 0)] at this ⊢
      exact this
  · rintro i' crc' _ _ m' _ ⟨k, hi, hk, hr, hv⟩
    have hk : k = count.toNat := by simpa using hk
    subst hk
    refine ⟨hr, fun start hf hc => ?_⟩
    rw [← hi, ← flip_eq, ← hv start hf hc]; rfl

theorem goOn_ends (t : Input n) (crc : UInt32) (m : Mem n 0 1024) :
    (∃ k, k ≤ n.toNat ∧ Reads m (goOn crc.toUInt64 t m).mem k) ∧
      (Filled m.now.work 256 → (goOn crc.toUInt64 t m).value =
        (~~~ t.bytes.foldl crcByte (~~~ crc)).toUInt64) := by
  have hs := split8 n
  unfold goOn
  refine loop_rule (fun left i crc' _ _ m' => i.toNat + 8 * left.toNat = 8 * (n >>> 3).toNat ∧
      (∃ k, 8 * k = i.toNat ∧ Reads m m' k) ∧
      (Filled m.now.work 256 → crc' = (after t (~~~ crc) i.toNat).toUInt64))
    (fun r : Reply n 0 1024 => (∃ k, k ≤ n.toNat ∧ Reads m r.mem k) ∧
      (Filled m.now.work 256 → r.value =
        (~~~ t.bytes.foldl crcByte (~~~ crc)).toUInt64)) ?_ ?_ _
    ⟨by simp, ⟨0, rfl, rfl, rfl, id⟩, fun _ => flip_eq crc⟩
  · rintro left i crc' _ _ m' h0 hfit ⟨hi, ⟨k, hk, r1, r2, r3⟩, hv⟩
    have e := toNat_pred h0
    simp only [Fit] at hfit
    have next : (i + 8).toNat = i.toNat + 8 := toNat_add_of_le (z := n) (by
      simp only [UInt64.reduceToNat]; omega)
    refine ⟨by omega, ⟨k + 1, by omega, r1, ?_, fun ho a ha => ?_⟩, fun hf => ?_⟩
    · show m'.rounds + 1 = _; omega
    · rcases ha with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, ha⟩⟩⟩⟩⟩⟩⟩⟩⟩
      all_goals first | rfl | exact r3 ho a ha
    · have hl : ((t.bytes.drop i.toNat).take 8).length = 8 := by
        rw [List.length_take, List.length_drop, t.sized]; omega
      rw [next, after, List.take_add, List.foldl_append, hv hf]
      exact update_round (r1 ▸ hf) _ _ _ hl (inputWord_toNat _ t i rfl)
  · rintro i crc' _ _ m' hfit ⟨hi, ⟨k, hk, r1, r2, r3⟩, hv⟩
    have hle : i.toNat ≤ n.toNat := Nat.le_trans (Nat.le_add_right _ _) hfit
    have hsub : (n - i).toNat = n.toNat - i.toNat := UInt64.toNat_sub_of_le n i hle
    have ⟨⟨f1, f2, f3⟩, fv⟩ := finish_ends t (n - i) i crc' m' (by
      simp only [Fit]; omega)
    refine ⟨⟨k + (n - i).toNat, by omega, f1.trans r1, ?_, fun ho => f3 (r3 ho)⟩, fun hf => ?_⟩
    · exact f2.trans (by omega)
    · refine (fv (~~~ crc) (r1 ▸ hf) (hv hf)).trans ?_
      rw [after, List.take_of_length_le (by rw [t.sized]; omega)]

theorem update_ends (t : Input n) (crc : UInt32) (m : Mem n 0 1024) :
    (∃ k, k ≤ n.toNat ∧ Reads m (update n crc.toUInt64 t m).mem k) ∧
      (Filled m.now.work 256 → (update n crc.toUInt64 t m).value =
        (~~~ t.bytes.foldl crcByte (~~~ crc)).toUInt64) := goOn_ends t crc m

end LeanGz.Core.Crc32

namespace LeanGz

open Core Core.Crc32

/-- The core that runs, as its caller sees it. A length that no caller can hand over is the only
thing it does not pass on. -/
def crc32Checksum : Checksum where
  workWords := 1024
  prepare work :=
    let m := Core.Crc32.prepare (given 0 0 1024 ⟨fun _ => 0, work⟩)
    (m.now.work, m.log.reverse, m.rounds)
  update work crc input :=
    if h : input.length < 2 ^ 63 then
      let r := Core.Crc32.update (.ofNat input.length) crc.toUInt64
        ⟨input, (UInt64.toNat_ofNat_of_lt' (Nat.lt_trans h (by decide))).symm⟩
        (given _ 0 1024 ⟨fun _ => 0, work⟩)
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
      (given _ 0 1024 ⟨fun _ => 0, (crc32Checksum.prepare work).1⟩)
    simp only [crc32Checksum, dif_pos h] at ends ⊢
    rw [ends.2 (prepare_ends _).1, UInt32.toUInt32_toUInt64]
    simp only [crc32, UInt32.not_not, List.foldl_append]
  prepare_in_bounds work := allAllowed_log _ rfl
  changes_are_stores work i hi := by
    have h := (Core.Crc32.prepare (given 0 0 1024 ⟨fun _ => 0, work⟩)).honest.2 i
    rw [(prepare_ends _).2.2] at h
    exact (h hi).imp fun _ ⟨a, b⟩ => ⟨List.mem_reverse.mpr a, b⟩
  update_in_bounds work crc input h := by
    have e : (UInt64.ofNat input.length).toNat = input.length :=
      UInt64.toNat_ofNat_of_lt' (Nat.lt_trans h (by decide))
    simp only [crc32Checksum, dif_pos h]
    refine ⟨allAllowed_log _ e, fun a ha => ?_⟩
    obtain ⟨_, _, _, _, loads⟩ := (update_ends (n := .ofNat input.length) ⟨input, e.symm⟩ crc
      (given _ 0 1024 ⟨fun _ => 0, work⟩)).1
    exact loads (fun _ h => by cases h) a (List.mem_reverse.mp ha)
  prepare_bounded work := by
    show (Core.Crc32.prepare _).rounds ≤ _
    rw [(prepare_ends _).2.1]
    show 0 + 256 ≤ 4096
    decide
  update_bounded work crc input h := by
    have e : (UInt64.ofNat input.length).toNat = input.length :=
      UInt64.toNat_ofNat_of_lt' (Nat.lt_trans h (by decide))
    obtain ⟨k, hk, _, hr, _⟩ := (update_ends (n := .ofNat input.length) ⟨input, e.symm⟩ crc
      (given _ 0 1024 ⟨fun _ => 0, work⟩)).1
    simp only [crc32Checksum, dif_pos h, hr]
    show 0 + k ≤ _
    omega

end LeanGz
