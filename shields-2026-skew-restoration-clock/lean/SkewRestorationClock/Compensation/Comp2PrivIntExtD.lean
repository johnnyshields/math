/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Compensation.Comp2PrivIntExt

/-!
# Period `d` of the integer extension from a shift law off the `d`-grid

Let `d ∣ p` and let `P₀ : ℕ → ℕ → K` satisfy
`P₀(i, b + d) = [d ≤ i] P₀(i - d, b)` for every row `i` that is not a multiple of `d`.  Then
`IntExt p P₀` is invariant under `(i, j) ↦ (i + d, j + d)` on the rows that are not multiples of `d`
(`intExt_period_d`), and `Cond2 p g d_* P₀` holds for `g ∣ d ∣ d_*` (`cond2_of_fold`).

Sorry-free.
-/

namespace SkewRestorationClock.Compensation

section Shift

variable {K : Type*} [Zero K] {p d : ℕ}

theorem ng_add_mul (hdp : d ∣ p) {i : ℤ} (hi : ¬ (d : ℤ) ∣ i) (c : ℤ) :
    ¬ (d : ℤ) ∣ i + c * p := by
  intro h
  apply hi
  have h2 : (d : ℤ) ∣ c * p := Dvd.dvd.mul_left (Int.natCast_dvd_natCast.mpr hdp) c
  exact (Int.dvd_add_left h2).mp h

theorem not_dvd_toNat {x : ℤ} (hx : 0 ≤ x) (h : ¬ (d : ℤ) ∣ x) : ¬ d ∣ x.toNat := by
  intro h'
  apply h
  have := Int.natCast_dvd_natCast.mpr h'
  rwa [Int.toNat_of_nonneg hx] at this

/-- `P₀(a + n d, b + n d) = P₀(a, b)` off the grid. -/
theorem fold_iter (P : ℕ → ℕ → K)
    (R : ∀ i b, ¬ d ∣ i → P i (b + d) = if d ≤ i then P (i - d) b else 0) :
    ∀ n a b, ¬ d ∣ a → P (a + n * d) (b + n * d) = P a b := by
  intro n
  induction n with
  | zero => intro a b _; simp
  | succ n ih =>
    intro a b ha
    have hng : ¬ d ∣ a + (n + 1) * d := fun h => ha ((Nat.dvd_add_left (dvd_mul_left d _)).mp h)
    have e : b + (n + 1) * d = (b + n * d) + d := by ring
    rw [e, R _ _ hng, if_pos (by nlinarith [Nat.zero_le a])]
    have e2 : a + (n + 1) * d - d = a + n * d := by
      have : a + (n + 1) * d = (a + n * d) + d := by ring
      omega
    rw [e2]
    exact ih a b ha

/-- The cut persists: `P₀(r, c) = 0` for `r` off the grid and `r < t d ≤ c`. -/
theorem fold_cut (P : ℕ → ℕ → K) (hd : 0 < d)
    (R : ∀ i b, ¬ d ∣ i → P i (b + d) = if d ≤ i then P (i - d) b else 0) :
    ∀ t r c, ¬ d ∣ r → r < (t + 1) * d → (t + 1) * d ≤ c → P r c = 0 := by
  intro t
  induction t with
  | zero =>
    intro r c hr h1 h2
    obtain ⟨b, rfl⟩ : ∃ b, c = b + d := ⟨c - d, by omega⟩
    rw [R r b hr, if_neg (by omega)]
  | succ t ih =>
    intro r c hr h1 h2
    have hdc : d ≤ c := by
      have : (t + 1 + 1) * d = (t + 1) * d + d := by ring
      omega
    obtain ⟨b, rfl⟩ : ∃ b, c = b + d := ⟨c - d, by omega⟩
    rw [R r b hr]
    by_cases hrd : d ≤ r
    · rw [if_pos hrd]
      have hr' : ¬ d ∣ r - d := fun h => hr (by
        have : r = (r - d) + d := by omega
        rw [this]; exact dvd_add h dvd_rfl)
      refine ih (r - d) b hr' ?_ ?_
      · have : (t + 1 + 1) * d = (t + 1) * d + d := by ring
        omega
      · have : (t + 1 + 1) * d = (t + 1) * d + d := by ring
        omega
    · rw [if_neg hrd]

theorem cut_general_ng (_hp : 0 < p) (hdp : d ∣ p) (P : ℕ → ℕ → K)
    (E1 : ∀ a b, ¬ d ∣ a → P (a + p) (b + p) = P a b)
    (Ecut : ∀ r c, ¬ d ∣ r → r < p → p ≤ c → P r c = 0) :
    ∀ q r c : ℕ, 1 ≤ q → ¬ d ∣ r → r < q * p → q * p ≤ c → P r c = 0 := by
  intro q
  induction q with
  | zero => intro r c h; omega
  | succ q ih =>
    intro r c _ hng hr hc
    rw [Nat.succ_mul] at hr hc
    by_cases hrp : r < p
    · exact Ecut r c hng hrp (by omega)
    · obtain ⟨r', rfl⟩ : ∃ r', r = r' + p := ⟨r - p, by omega⟩
      have hr'ng : ¬ d ∣ r' := fun h => hng (dvd_add h hdp)
      have hq : 1 ≤ q := by
        by_contra h
        have : q = 0 := by omega
        subst this
        simp at hr
      have hqp : p ≤ q * p := Nat.le_mul_of_pos_left p hq
      obtain ⟨b, rfl⟩ : ∃ b, c = b + p := ⟨c - p, by omega⟩
      rw [E1 r' b hr'ng]
      exact ih r' b hq hr'ng (by omega) (by omega)

/-- **Translation by `p` of the integer extension** on the rows that are not multiples of `d ∣ p`. -/
theorem intExt_shift_ng (hp : 0 < p) (hdp : d ∣ p) (P : ℕ → ℕ → K)
    (E1 : ∀ a b, ¬ d ∣ a → P (a + p) (b + p) = P a b)
    (Ecut : ∀ r c, ¬ d ∣ r → r < p → p ≤ c → P r c = 0)
    (i j : ℤ) (hi : ¬ (d : ℤ) ∣ i) :
    IntExt p P (i + p) (j + p) = IntExt p P i j := by
  have G := cut_general_ng hp hdp P E1 Ecut
  by_cases hj : j < 0
  · have hk := shiftCount_succ hp i j hj
    have hk1 := shiftCount_spec hp i j
    rw [hk] at hk1
    set k' := shiftCount p (i + p) (j + p) with hk'
    unfold IntExt
    have hn1 : ¬ (i < 0 ∧ 0 ≤ j) := by omega
    rw [if_neg hn1, hk]
    by_cases hc : i + p < 0 ∧ 0 ≤ j + p
    · rw [if_pos hc]
      have hr : (((i + ((k' + 1 : ℕ) : ℤ) * p).toNat : ℕ) : ℤ) = i + (k' : ℤ) * p + p := by
        rw [Int.toNat_of_nonneg hk1.1]; push_cast; ring
      have hc' : (((j + ((k' + 1 : ℕ) : ℤ) * p).toNat : ℕ) : ℤ) = j + (k' : ℤ) * p + p := by
        rw [Int.toNat_of_nonneg hk1.2]; push_cast; ring
      have hk1' : 1 ≤ k' := by
        by_contra h
        have : k' = 0 := by omega
        rw [this] at hr
        have := Int.natCast_nonneg ((i + ((k' + 1 : ℕ) : ℤ) * p).toNat)
        simp at hr
        omega
      have hrng : ¬ d ∣ (i + ((k' + 1 : ℕ) : ℤ) * p).toNat :=
        not_dvd_toNat hk1.1 (by
          have := ng_add_mul hdp hi ((k' + 1 : ℕ) : ℤ)
          exact this)
      symm
      refine G k' _ _ hk1' hrng ?_ ?_
      · have : (((i + ((k' + 1 : ℕ) : ℤ) * p).toNat : ℕ) : ℤ) < ((k' * p : ℕ) : ℤ) := by
          rw [hr]; push_cast; linarith [hc.1]
        exact_mod_cast this
      · have : ((k' * p : ℕ) : ℤ) ≤ (((j + ((k' + 1 : ℕ) : ℤ) * p).toNat : ℕ) : ℤ) := by
          rw [hc']; push_cast; linarith [hc.2]
        exact_mod_cast this
    · rw [if_neg hc]
      have e1 : i + ((k' + 1 : ℕ) : ℤ) * p = i + p + (k' : ℤ) * p := by push_cast; ring
      have e2 : j + ((k' + 1 : ℕ) : ℤ) * p = j + p + (k' : ℤ) * p := by push_cast; ring
      rw [e1, e2]
  · by_cases hi0 : i < 0
    · rw [IntExt_cut hi0 (by omega)]
      by_cases hi1 : i + p < 0
      · exact IntExt_cut hi1 (by omega)
      · rw [IntExt_nonneg hp P (by omega) (by omega)]
        apply Ecut
        · exact not_dvd_toNat (by omega) (by simpa using ng_add_mul hdp hi 1)
        · omega
        · omega
    · rw [IntExt_nonneg hp P (by omega) (by omega), IntExt_nonneg hp P (by omega) (by omega)]
      have e1 : (i + p).toNat = i.toNat + p := by omega
      have e2 : (j + p).toNat = j.toNat + p := by omega
      rw [e1, e2]
      exact E1 _ _ (not_dvd_toNat (by omega) hi)

theorem fold_to_p (hd : 0 < d) (hdp : d ∣ p) (P : ℕ → ℕ → K)
    (R : ∀ i b, ¬ d ∣ i → P i (b + d) = if d ≤ i then P (i - d) b else 0) :
    (∀ a b, ¬ d ∣ a → P (a + p) (b + p) = P a b) ∧
      (∀ r c, ¬ d ∣ r → r < p → p ≤ c → P r c = 0) := by
  obtain ⟨q, hq⟩ := hdp
  refine ⟨fun a b ha => ?_, fun r c hr hrp hc => ?_⟩
  · have := fold_iter P R q a b ha
    rw [hq, Nat.mul_comm d q]
    exact this
  · have hrq : r / d < q := (Nat.div_lt_iff_lt_mul hd).mpr (by rw [hq] at hrp; nlinarith)
    have h1 : r < (r / d + 1) * d := by
      have := Nat.div_add_mod r d
      have := Nat.mod_lt r hd
      nlinarith
    have h2 : (r / d + 1) * d ≤ c := by
      have : (r / d + 1) * d ≤ q * d := Nat.mul_le_mul_right d (by omega)
      rw [hq] at hc
      nlinarith
    exact fold_cut P hd R (r / d) r c hr h1 h2

/-- **Period `d` of the integer extension on the rows off the `d`-grid.** -/
theorem intExt_period_d (hp : 0 < p) (hd : 0 < d) (hdp : d ∣ p) (P : ℕ → ℕ → K)
    (R : ∀ i b, ¬ d ∣ i → P i (b + d) = if d ≤ i then P (i - d) b else 0)
    (i j : ℤ) (hi : ¬ (d : ℤ) ∣ i) :
    IntExt p P (i + d) (j + d) = IntExt p P i j := by
  obtain ⟨E1, Ecut⟩ := fold_to_p hd hdp P R
  have hiter : ∀ n : ℕ, ∀ i j : ℤ, ¬ (d : ℤ) ∣ i →
      IntExt p P (i + n * p) (j + n * p) = IntExt p P i j := by
    intro n
    induction n with
    | zero => intro i j _; simp
    | succ n ih =>
      intro i j hi
      have := intExt_shift_ng hp hdp P E1 Ecut (i + n * p) (j + n * p) (ng_add_mul hdp hi n)
      rw [show i + ((n + 1 : ℕ) : ℤ) * p = i + n * p + p by push_cast; ring,
        show j + ((n + 1 : ℕ) : ℤ) * p = j + n * p + p by push_cast; ring, this, ih i j hi]
  set n : ℕ := i.natAbs + j.natAbs with hn
  have hnp : (n : ℤ) ≤ n * p := by
    have : (1 : ℤ) ≤ p := by exact_mod_cast hp
    nlinarith [Int.natCast_nonneg n]
  have hi1 : 0 ≤ i + n * p := by omega
  have hj1 : 0 ≤ j + n * p := by omega
  have hi' : ¬ (d : ℤ) ∣ i + d := fun h => hi ((Int.dvd_add_left (dvd_refl _)).mp h)
  rw [← hiter n (i + d) (j + d) hi', ← hiter n i j hi,
    show i + d + n * p = (i + n * p) + d by ring, show j + d + n * p = (j + n * p) + d by ring]
  rw [IntExt_nonneg hp P (by omega) (by omega), IntExt_nonneg hp P (by omega) (by omega)]
  have e1 : (i + n * p + d).toNat = (i + n * p).toNat + d := by omega
  have e2 : (j + n * p + d).toNat = (j + n * p).toNat + d := by omega
  rw [e1, e2]
  have hang : ¬ d ∣ (i + n * p).toNat := not_dvd_toNat hi1 (ng_add_mul hdp hi n)
  have hang' : ¬ d ∣ (i + n * p).toNat + d := fun h => hang ((Nat.dvd_add_left dvd_rfl).mp h)
  rw [R _ _ hang', if_pos (by omega), Nat.add_sub_cancel]

/-- **`Cond2` at `d_*` from the shift law off the `d`-grid**, for `g ∣ d ∣ d_*`. -/
theorem cond2_of_fold (hp : 0 < p) (hd : 0 < d) (hdp : d ∣ p) (P : ℕ → ℕ → K)
    (R : ∀ i b, ¬ d ∣ i → P i (b + d) = if d ≤ i then P (i - d) b else 0) (g dstar : ℕ)
    (hg : g ∣ d) (hdd : d ∣ dstar) : Cond2 p g dstar P := by
  intro t _ i hi
  have hi' : ¬ (d : ℤ) ∣ i := fun h => hi (dvd_trans (Int.natCast_dvd_natCast.mpr hg) h)
  obtain ⟨k, hk⟩ := hdd
  have hit : ∀ n : ℕ, IntExt p P (i + n * d) (i + t + n * d) = IntExt p P i (i + t) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hng : ¬ (d : ℤ) ∣ i + n * d := fun h => hi' ((Int.dvd_add_left (dvd_mul_left _ _)).mp h)
      have := intExt_period_d hp hd hdp P R (i + n * d) (i + t + n * d) hng
      rw [show i + ((n + 1 : ℕ) : ℤ) * d = i + n * d + d by push_cast; ring,
        show i + t + ((n + 1 : ℕ) : ℤ) * d = i + t + n * d + d by push_cast; ring, this, ih]
  simp only [plist]
  rw [show i + (dstar : ℤ) + t = i + t + (k : ℤ) * d by rw [hk]; push_cast; ring,
    show i + (dstar : ℤ) = i + (k : ℤ) * d by rw [hk]; push_cast; ring]
  exact hit k

end Shift

end SkewRestorationClock.Compensation
