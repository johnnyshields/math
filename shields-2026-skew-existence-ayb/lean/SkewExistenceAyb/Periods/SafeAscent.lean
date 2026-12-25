/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Periods.FirstSteps
import SkewExistenceAyb.Periods.Split

/-!
# Higher safe starts in `lem:original-stop`

The end of **Safe lifts of the remaining classes**: a safe grid position above the modulus `L` is
split into two safe positions, and the `p`-step follows by ascent from the two splits.
-/

namespace SkewExistenceAyb

open Finset

variable {K : Type*} [Field K]

namespace FirstSteps

variable {X Y : ℕ → ℕ → K} {n e a H p q L R i : ℕ}

/-- **The split at a higher safe start**, from the leading cycle: `C^0` is read off a list `c` on
the cycle of length `M = L / q`, odd about `H / q`, with no nonzero period. -/
theorem split_of_cycle [CharZero K] {M H0 : ℕ} [NeZero M] (hL : L = q * M) (hq : 0 < q)
    (hH : H = q * H0) (c : ZMod M → K) (odd : ∀ x, c ((H0 : ZMod M) - x) = -c x)
    (least : ∀ s : ZMod M, (∀ x, c (x + s) = c x) → s = 0)
    (cycle : ∀ s : ℤ, 0 < s → s ≤ n → (q : ℤ) ∣ s → ¬(L : ℤ) ∣ s - H →
      tabC Y n 0 s = c ((s / q : ℤ) : ZMod M))
    {j : ℤ} (hj : (L : ℤ) < j) (hjn : j ≤ n) (qj : (q : ℤ) ∣ j) (safe : ¬(L : ℤ) ∣ j - H) :
    ∃ s : ℕ, 0 < s ∧ s ≤ L ∧ q ∣ s ∧ ¬(L : ℤ) ∣ (s : ℤ) - H ∧ ¬(L : ℤ) ∣ j - s - H ∧
      tabC Y n 0 s + tabC Y n 0 (j - s) ≠ 0 := by
  obtain ⟨j0, rfl⟩ := qj
  have hq' : (q : ℤ) ≠ 0 := by exact_mod_cast hq.ne'
  have dvd : ∀ t : ℤ, (L : ℤ) ∣ q * t ↔ ((t : ℤ) : ZMod M) = 0 := by
    intro t
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd, hL, Nat.cast_mul, mul_dvd_mul_iff_left hq']
  have safeiff : ∀ t : ℤ, (L : ℤ) ∣ q * t - H ↔ (t : ZMod M) = (H0 : ZMod M) := by
    intro t
    rw [hH, Nat.cast_mul, ← mul_sub, dvd, Int.cast_sub, sub_eq_zero, Int.cast_natCast]
  obtain ⟨x, h1, h2, h3⟩ := exists_safe_split odd least (j := (j0 : ZMod M))
    fun h => safe ((safeiff j0).2 h)
  set s0 : ℕ := if x.val = 0 then M else x.val with hs0
  have hs0x : (s0 : ZMod M) = x := by
    rw [hs0]
    split_ifs with h
    · rw [ZMod.natCast_self, (ZMod.val_eq_zero x).1 h]
    · exact ZMod.natCast_zmod_val x
  have hs0pos : 0 < s0 := by
    have := NeZero.pos M
    rw [hs0]
    split_ifs with h
    · exact this
    · exact Nat.pos_of_ne_zero h
  have hs0le : s0 ≤ M := by
    rw [hs0]
    split_ifs
    · exact le_rfl
    · exact (ZMod.val_lt x).le
  have hsL : q * s0 ≤ L := hL ▸ Nat.mul_le_mul_left q hs0le
  have safe1 : ¬(L : ℤ) ∣ ((q * s0 : ℕ) : ℤ) - H := by
    rw [Nat.cast_mul, safeiff, Int.cast_natCast, hs0x]
    exact h1
  have e2 : (q : ℤ) * j0 - ((q * s0 : ℕ) : ℤ) = q * (j0 - s0) := by push_cast; ring
  have safe2 : ¬(L : ℤ) ∣ (q : ℤ) * j0 - ((q * s0 : ℕ) : ℤ) - H := by
    rw [e2, safeiff, Int.cast_sub, Int.cast_natCast, hs0x]
    exact h2
  refine ⟨q * s0, Nat.mul_pos hq hs0pos, hsL, dvd_mul_right q s0, safe1, safe2, ?_⟩
  have pos1 : (0 : ℤ) < ((q * s0 : ℕ) : ℤ) := by exact_mod_cast Nat.mul_pos hq hs0pos
  have le1 : ((q * s0 : ℕ) : ℤ) ≤ L := by exact_mod_cast hsL
  rw [cycle _ pos1 (by omega) (by exact_mod_cast dvd_mul_right q s0) safe1,
    cycle _ (by omega) (by omega) (by rw [e2]; exact dvd_mul_right _ _) safe2, e2,
    show ((q * s0 : ℕ) : ℤ) = q * s0 by push_cast; ring,
    Int.mul_ediv_cancel_left _ hq', Int.mul_ediv_cancel_left _ hq', Int.cast_sub,
    Int.cast_natCast, hs0x]
  exact h3

/-- **Safe lifts of the remaining classes**, on the whole fitted range: at a grade with
`q ∤ a + r`, `Z^r` has the step `p` at every safe grid position `j` with `j + a + r + p ≤ n + e`. -/
theorem safe_ascent (D : FirstSteps X Y n e a H p q L R i) {r : ℕ} (hr : r ≤ R)
    (off : ¬q ∣ a + r) (e_lt : e < a + q) (base : L + a + R + i + p ≤ n + e)
    (split : ∀ j : ℤ, (L : ℤ) < j → j ≤ n → (q : ℤ) ∣ j → ¬(L : ℤ) ∣ j - H →
      ∃ s : ℕ, 0 < s ∧ s ≤ L ∧ q ∣ s ∧ ¬(L : ℤ) ∣ (s : ℤ) - H ∧ ¬(L : ℤ) ∣ j - s - H ∧
        tabC Y n 0 s + tabC Y n 0 (j - s) ≠ 0)
    (periodC : ∀ z ≤ r, ∀ s : ℤ, -(e : ℤ) ≤ s → s + p ≤ n → (q : ℤ) ∣ s →
      tabC Y n z (s + p) = tabC Y n z s)
    (low : ∀ z, 1 ≤ z → z ≤ r → q ∣ z → ∀ s : ℤ, -(e : ℤ) ≤ s →
      s + a + (r - z : ℕ) + p ≤ n + e → (q : ℤ) ∣ s →
      tabZ X n a (r - z) (s + p) = tabZ X n a (r - z) s) :
    ∀ j : ℤ, -(e : ℤ) ≤ j → j + a + r + p ≤ n + e → (q : ℤ) ∣ j → ¬(L : ℤ) ∣ j - H →
      tabZ X n a r (j + p) = tabZ X n a r j := by
  have he := D.e_le
  have hif := D.i_fit
  have hile := D.i_le
  have qp : (q : ℤ) ∣ p := Int.natCast_dvd_natCast.2 D.q_p
  have Lp : (L : ℤ) ∣ p := Int.natCast_dvd_natCast.2 D.L_p
  have probe := (D.safe_step hr off
    (fun z hz s hs hfit qs => periodC z hz s hs (by omega) qs) low).2
  suffices H' : ∀ k : ℕ, ∀ j : ℤ, j.toNat = k → -(e : ℤ) ≤ j → j + a + r + p ≤ n + e →
      (q : ℤ) ∣ j → ¬(L : ℤ) ∣ j - H → tabZ X n a r (j + p) = tabZ X n a r j from
    fun j => H' j.toNat j rfl
  rcases Nat.eq_zero_or_pos p with rfl | p0
  · intro k j _ _ _ _ _
    rw [Nat.cast_zero, add_zero]
  have hqp : q ≤ p := Nat.le_of_dvd p0 D.q_p
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro j hk hj hfit qj sj
    by_cases hjL : j ≤ L
    · exact probe j hj (by omega) qj sj
    push Not at hjL
    have hjn : j ≤ n := by omega
    obtain ⟨s, s0, sL, qs, ss, sv, hC⟩ := split j hjL hjn qj sj
    have qs' : (q : ℤ) ∣ s := Int.natCast_dvd_natCast.2 qs
    have hqs : q ≤ s := Nat.le_of_dvd s0 qs
    set v : ℤ := j - s with hv
    have qv : (q : ℤ) ∣ v := dvd_sub qj qs'
    have qvp : (q : ℤ) ∣ v + p := dvd_add qv qp
    have svp : ¬(L : ℤ) ∣ v + p - H := fun h => sv <| by
      have := dvd_sub h Lp
      rwa [show v + p - H - p = v - H by ring] at this
    -- the step at the smaller start
    have prev : tabZ X n a r (v + p) = tabZ X n a r v :=
      ih v.toNat (by omega) v rfl (by omega) (by omega) qv sv
    have h1 := D.safe_both hr off (u := s) (v := v) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) qs' qv (Or.inr ss) (Or.inr sv)
    have h2 := D.safe_both hr off (u := s) (v := v + p) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) qs' qvp (Or.inr ss) (Or.inr svp)
    have h := congrArg₂ (· - ·) h2 h1
    simp only [sub_zero] at h
    rw [← sum_sub_distrib, sum_eq_single 0] at h
    · simp only [Nat.sub_zero, Nat.cast_zero, add_zero] at h
      rw [periodC 0 (by omega) v (by omega) (by omega) qv, prev,
        show (s : ℤ) + (v + p) = j + p by omega, show (s : ℤ) + v = j by omega] at h
      have : (tabC Y n 0 s + tabC Y n 0 v) * (tabZ X n a r (j + p) - tabZ X n a r j) = 0 := by
        linear_combination -h
      exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left hC)
    · intro z hz hz0
      have hzr := mem_range.1 hz
      rw [periodC z (by omega) v (by omega) (by omega) qv,
        show (s : ℤ) + (v + p) + z = j + z + p by omega,
        show (s : ℤ) + v + z = j + z by omega]
      by_cases hC' : tabC Y n z s = 0 ∧ tabC Y n z v = 0
      · rw [hC'.1, hC'.2]
        ring
      have qz : q ∣ z := by
        rcases not_and_or.1 hC' with c | c
        · exact (D.tabC_support (by omega) c).2
        · exact (D.tabC_support (by omega) c).2
      have qz' : (q : ℤ) ∣ z := Int.natCast_dvd_natCast.2 qz
      have e1 := low z (by omega) (by omega) qz v (by omega) (by omega) qv
      have e2 := low z (by omega) (by omega) qz (j + z) (by omega) (by omega) (dvd_add qj qz')
      rw [e1, e2]
      ring
    · intro h
      exact absurd (mem_range.2 (by omega)) h

end FirstSteps

/-- The odd character of `ℤ/3`. -/
def cycChar (k : ℕ) : ℚ := if k % 3 = 1 then 1 else if k % 3 = 2 then -1 else 0

/-- A leading list on the diagonal `36`, of least period `6` on the even positions. -/
def leadY (u v : ℕ) : ℚ := if u + v = 36 ∧ v % 2 = 0 then cycChar (v / 2) else 0

theorem cycChar_neg {a b : ℕ} (h : (a + b) % 3 = 0) : cycChar a = -cycChar b := by
  have : a % 3 = 0 ∧ b % 3 = 0 ∨ a % 3 = 1 ∧ b % 3 = 2 ∨ a % 3 = 2 ∧ b % 3 = 1 := by omega
  rcases this with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [cycChar, h1, h2]

theorem leadY_at {s : ℕ} (h : s ≤ 36) (even : s % 2 = 0) :
    tabC leadY 36 0 s = cycChar (s / 2) := by
  unfold tabC zent
  rw [ite_eq_left (by omega)]
  unfold leadY
  rw [show ((36 : ℕ) - (s : ℤ)).toNat = 36 - s by omega,
    show ((s : ℤ) + (0 : ℕ)).toNat = s by omega, ite_eq_left (by omega)]

/-- The hypotheses of `FirstSteps.safe_ascent` are satisfiable, with a nonzero leading list and a
split at every higher safe start.  Here `X = 0`, so the lists `Z` vanish. -/
example : FirstSteps (fun _ _ => (0 : ℚ)) leadY 36 0 1 6 6 2 6 0 2 ∧
    (∀ j : ℤ, (6 : ℤ) < j → j ≤ 36 → (2 : ℤ) ∣ j → ¬(6 : ℤ) ∣ j - 6 →
      ∃ s : ℕ, 0 < s ∧ s ≤ 6 ∧ 2 ∣ s ∧ ¬(6 : ℤ) ∣ (s : ℤ) - 6 ∧ ¬(6 : ℤ) ∣ j - s - 6 ∧
        tabC leadY 36 0 s + tabC leadY 36 0 (j - s) ≠ 0) := by
  refine ⟨?_, fun j hj hj' ev safe => ?_⟩
  · refine
      { X_skew := fun _ _ => by simp
        Y_skew := fun u v => ?_
        X_zero := fun _ => rfl
        X_low := fun _ _ _ => rfl
        Y_low := fun u v h => ite_eq_right (by omega)
        pol := fun _ _ _ _ _ _ => by simp
        H_le := by decide
        q_n := by decide
        q_H := by decide
        q_p := by decide
        q_L := by decide
        L_p := dvd_rfl
        L_m := by decide
        a_lt := by decide
        old_on_L := fun _ _ h => absurd rfl h
        grid := fun u v h _ => ?_
        q_i := by decide
        i_safe := by decide
        e_le := by decide
        i_fit := by decide
        i_le := by decide
        anchor := fun z hz => ?_
        lead := ?_ }
    · unfold leadY
      by_cases h : u + v = 36 ∧ v % 2 = 0
      · rw [ite_eq_left h, ite_eq_left (by omega)]
        exact cycChar_neg (by omega)
      · rw [ite_eq_right h, ite_eq_right (by omega), neg_zero]
    · unfold leadY at h
      split_ifs at h with c
      · omega
      · exact absurd rfl h
    · rw [Nat.le_zero.1 hz, show ((2 + 6 : ℕ) : ℤ) = ((8 : ℕ) : ℤ) by norm_num,
        leadY_at (by omega) (by omega), leadY_at (by omega) (by omega)]
      rfl
    · rw [leadY_at (by omega) (by omega)]
      simp [cycChar]
  · obtain ⟨t, rfl⟩ : ∃ t : ℕ, j = t := ⟨j.toNat, by omega⟩
    have ht : t % 6 = 2 ∨ t % 6 = 4 := by omega
    have key : ∀ s : ℕ, s ≤ t → s ≤ 6 → s % 2 = 0 → t % 2 = 0 →
        tabC leadY 36 0 s + tabC leadY 36 0 (t - s) = cycChar (s / 2) + cycChar ((t - s) / 2) := by
      intro s h1 h2 h3 h4
      rw [show (t : ℤ) - s = ((t - s : ℕ) : ℤ) by omega, leadY_at (by omega) h3,
        leadY_at (by omega) (by omega)]
    rcases ht with ht | ht
    · refine ⟨4, by omega, by omega, by omega, by omega, by omega, ?_⟩
      rw [key 4 (by omega) (by omega) rfl (by omega)]
      have : (t - 4) / 2 % 3 = 2 := by omega
      norm_num [cycChar, this]
    · refine ⟨2, by omega, by omega, by omega, by omega, by omega, ?_⟩
      rw [key 2 (by omega) (by omega) rfl (by omega)]
      have : (t - 2) / 2 % 3 = 1 := by omega
      norm_num [cycChar, this]

end SkewExistenceAyb
