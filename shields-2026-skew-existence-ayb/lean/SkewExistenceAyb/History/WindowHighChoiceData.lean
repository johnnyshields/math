/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.History.WindowNoActing

/-!
# `subsec:cutoff-selection`, `subsec:lag-row`: the data of the high choice

The paper uses only high protected arguments if `D = s`, or if `L ∣ R` and `J` is zero off `L`;
otherwise it uses all.  This case split is the definition of the choice.  What the high producer
additionally consumes is derived here:

* `s ∣ D`, so outside `D = s` one has `D ≥ 2 s`;
* all the scores together generate one, `s` being the gcd of the visible exponents;
* the rows below the lag vanish, which gives all the prepared rows when `D ≥ 2 s` or when nothing
  is counted.  Only the whole rows `s + i` at `D = s` with a counted pair remain.
-/

namespace SkewExistenceAyb.History

open Finset

open SkewGluing SkewRestorationClock.Words SkewExistenceAyb.Classification
  SkewExistenceAyb.Boxes SkewExistenceAyb.Induction

variable {F B : Diagram} {N m n Q t D q₀ p l : ℕ} {h : Coequal F B N}
  {X Y : ℕ → ℕ → HField} {W' : ℤ → HField}

/-- **The rows below the lag** of the normalized array vanish. -/
theorem rows_below_lag (pair : IsNonrotationPair F B) (data : Entry h m n Q t D q₀)
    (pre : Prepared h m Q p X Y) : ∀ i < D, ∀ k, X i k = 0 := by
  obtain ⟨D', -, -, hu, hune, rows, -⟩ := h.exists_pivot_row cutWindow pair.not_same
  have e : D' = D := by
    rcases lt_trichotomy D' D with c | c | c
    · exact absurd (data.lag_eq D' c) hune
    · exact c
    · exact absurd (hu D c) data.lag_ne
  rw [e] at rows
  have base : ∀ i < D, ∀ k, ent h.xM i k = 0 := by
    intro i hi k
    by_cases hk : k ≤ N
    · exact rows i hi k hk
    · exact dite_eq_right fun c => hk (by omega)
  obtain ⟨φ, _, sub⟩ := Signal.changed_eq_subst pre.1
  intro i hi k
  rw [sub]
  exact substXY_row base hi k

/-- **The grid unit divides the lag**: the pivot row is visible. -/
theorem unit_dvd_lag (pair : IsNonrotationPair F B) (data : Entry h m n Q t D q₀)
    (pre : Prepared h m Q p X Y) {s : ℕ}
    (grid : ∀ u u', u + u' ≤ N → X u u' ≠ 0 → s ∣ u ∧ s ∣ u') : s ∣ D := by
  obtain ⟨j, jN, ne⟩ := lag_row_of_prepared pair data pre
  exact (grid D j jN ne).1

/-- **Outside `D = s` the lag is at least `2 s`.** -/
theorem two_le_lag (pair : IsNonrotationPair F B) (data : Entry h m n Q t D q₀)
    (pre : Prepared h m Q p X Y) {s : ℕ}
    (grid : ∀ u u', u + u' ≤ N → X u u' ≠ 0 → s ∣ u ∧ s ∣ u') (ne : D ≠ s) : 2 * s ≤ D := by
  obtain ⟨k, hk⟩ := unit_dvd_lag pair data pre grid
  have D0 := data.lag_pos
  match k, hk with
  | 0, hk => omega
  | 1, hk => exact absurd (hk.trans (mul_one s)) ne
  | k + 2, hk =>
    rw [hk, mul_comm]
    exact Nat.mul_le_mul_left s (by omega)

/-- **All the scores together generate one.**  `coarsest`: `s` is the gcd of the exponents of the
visible support.  A common divisor of `L` and of the arguments of the terminal score coarsens the
grid, so it is one. -/
theorem scores_generate (data : Entry h m n Q t D q₀)
    (pre : Prepared h m Q p X Y) {R s γ P : ℕ} [NeZero s] (γs : γ < s)
    (grid : ∀ u u', u + u' ≤ R * s + γ → X u u' ≠ 0 → s ∣ u ∧ s ∣ u')
    (coarsest : ∀ g, (∀ u u', u + u' ≤ R * s + γ → X u u' ≠ 0 → g * s ∣ u ∧ g * s ∣ u') →
      g = 1) :
    ∀ g, g ∣ earlierGcd X R s P →
      (∀ y, 0 < y → y < R → gridA X R s y ≠ 0 → g ∣ y) → g = 1 := by
  have s0 : 0 < s := Nat.pos_of_ne_zero (NeZero.ne s)
  have H := arrayFacts data pre
  intro g gL terminal
  refine coarsest g fun u u' le ne => ?_
  obtain ⟨⟨k, rfl⟩, ⟨k', rfl⟩⟩ := grid u u' le ne
  have sum : k + k' ≤ R := by
    by_contra c
    have := Nat.mul_le_mul_left s (show R + 1 ≤ k + k' by omega)
    rw [Nat.mul_add s R, Nat.mul_add s k, mul_one, mul_comm s R] at this
    omega
  have mirror : X (s * k') (s * k) ≠ 0 := by
    rw [H.X_skew]
    exact neg_ne_zero.2 ne
  have both : g ∣ k ∧ g ∣ k' := by
    rcases lt_or_eq_of_le sum with lt | eq
    · constructor
      · refine gL.trans (earlierGcd_dvd X (k + k') lt k (Nat.le_add_right _ _) ?_)
        rwa [Nat.add_sub_cancel_left, mul_comm k, mul_comm k']
      · refine gL.trans (earlierGcd_dvd X (k + k') lt k' (Nat.le_add_left _ _) ?_)
        rwa [Nat.add_sub_cancel_right, mul_comm k, mul_comm k']
    · have k0 : 0 < k := Nat.pos_of_ne_zero fun c => ne (by rw [c, mul_zero, H.X_row])
      have k0' : 0 < k' := Nat.pos_of_ne_zero fun c => mirror (by rw [c, mul_zero, H.X_row])
      have kk : R - k = k' := by omega
      have kk' : R - k' = k := by omega
      exact ⟨terminal k k0 (by omega) (by unfold gridA; rwa [kk, mul_comm k, mul_comm k']),
        terminal k' k0' (by omega) (by unfold gridA; rwa [kk', mul_comm k, mul_comm k'])⟩
  rw [mul_comm s k, mul_comm s k']
  exact ⟨Nat.mul_dvd_mul_right both.1 s, Nat.mul_dvd_mul_right both.2 s⟩

/-- **The high choice, counted case**, in the paper's two branches. -/
theorem high_choice_window_of_case (pair : IsNonrotationPair F B)
    (data : Entry h m n Q t D q₀) (LD : LeadingData h m n p l W') (pQ : p ∣ Q)
    (lowm : 2 * Q + p ≤ m) (mN : m ≤ N) (pre : Prepared h m Q p X Y) (mn : m < n)
    {R s γ e κ v : ℕ} [NeZero s] (sp : s ∣ p) (aR : m / s < R) (RP : R - m / s < p / s)
    (large : 5 ≤ R) (γs : γ < s) (es : e < s) (γκ : γ < κ) (κs : κ < s) (NR : N = R * s + γ)
    (nN : n + e = N)
    (grid : ∀ u u', u + u' ≤ R * s + γ → X u u' ≠ 0 → s ∣ u ∧ s ∣ u')
    (coarsest : ∀ g, (∀ u u', u + u' ≤ R * s + γ → X u u' ≠ 0 → g * s ∣ u ∧ g * s ∣ u') →
      g = 1)
    (first : FirstCounted X N R s γ (earlierGcd X R s (p / s)) κ)
    (ne : (countedSet X N R s (earlierGcd X R s (p / s)) κ).Nonempty)
    (rows : D = s → ∀ I J, s < I → ¬s ∣ I → I < s + κ → R * s + γ < I + J →
      I + J < R * s + (κ + countedGcd X N R s (earlierGcd X R s (p / s)) κ) → X I J = 0)
    (f : ℕ → ZMod s → HField)
    (read : OffJoint Y N n R e (κ + countedGcd X N R s (earlierGcd X R s (p / s)) κ - 1) f)
    (zero : ZeroCompleted n R f)
    (least : ∀ u : ℕ, 0 < u → Function.Periodic (f 0) (u : ZMod s) → e < u)
    (vg : v < κ + countedGcd X N R s (earlierGcd X R s (p / s)) κ) (regular : ¬s ∣ n + v)
    (choice : D = s ∨ (earlierGcd X R s (p / s) ∣ R ∧
      ∀ y, 0 < y → y < R → ¬earlierGcd X R s (p / s) ∣ y → gridJ Y R s y = 0)) :
    ∀ y, 0 < y → y ≤ R →
      cycleY Y n v ((y * s : ℕ) : ℤ) = cycleY Y n v ((R * s : ℕ) : ℤ) := by
  have s0 : 0 < s := Nat.pos_of_ne_zero (NeZero.ne s)
  have gridN : ∀ u u', u + u' ≤ N → X u u' ≠ 0 → s ∣ u ∧ s ∣ u' :=
    fun u u' le => grid u u' (NR ▸ le)
  have allRows : ∀ I J, ¬s ∣ I → I < s + κ → R * s + γ < I + J →
      I + J < R * s + (κ + countedGcd X N R s (earlierGcd X R s (p / s)) κ) → X I J = 0 := by
    intro I J pI Il above upto
    by_cases Ds : D = s
    swap
    · have := two_le_lag pair data pre gridN Ds
      exact rows_below_lag pair data pre I (by omega) J
    rcases lt_trichotomy I s with lt | eq | gt
    · exact rows_below_lag pair data pre I (by omega) J
    · exact absurd (eq ▸ dvd_refl s) pI
    · exact rows Ds I J gt pI Il above upto
  exact high_choice_window pair data LD pQ lowm mN pre mn sp aR RP large γs es γκ κs NR nN grid
    first ne allRows f read zero least vg regular (choice.imp id fun k =>
      ⟨k.1, k.2, scores_generate data pre γs grid coarsest⟩)

/-- **The high choice, uncounted case**, in the paper's two branches.  No row is left to prepare:
`s ≤ D`, so the private rows below `s` are below the lag. -/
theorem high_choice_uncounted_of_case (pair : IsNonrotationPair F B)
    (data : Entry h m n Q t D q₀) (LD : LeadingData h m n p l W') (pQ : p ∣ Q)
    (lowm : 2 * Q + p ≤ m) (mN : m ≤ N) (pre : Prepared h m Q p X Y) (mn : m < n)
    {R s γ e v : ℕ} [NeZero s] (sp : s ∣ p) (aR : m / s < R) (RP : R - m / s < p / s)
    (γs : γ < s) (es : e < s) (vs : v < s) (NR : N = R * s + γ) (nN : n + e = N)
    (grid : ∀ u u', u + u' ≤ R * s + γ → X u u' ≠ 0 → s ∣ u ∧ s ∣ u')
    (coarsest : ∀ g, (∀ u u', u + u' ≤ R * s + γ → X u u' ≠ 0 → g * s ∣ u ∧ g * s ∣ u') →
      g = 1)
    (first : FirstCounted X N R s γ (earlierGcd X R s (p / s)) s)
    (f : ℕ → ZMod s → HField) (read : OffJoint Y N n R e (max v (R * s - n)) f)
    (zero : ZeroCompleted n R f) (regular : ¬s ∣ n + v)
    (choice : D = s ∨ (earlierGcd X R s (p / s) ∣ R ∧
      ∀ y, 0 < y → y < R → ¬earlierGcd X R s (p / s) ∣ y → gridJ Y R s y = 0)) :
    ∀ y, 0 < y → y ≤ R →
      cycleY Y n v ((y * s : ℕ) : ℤ) = cycleY Y n v ((R * s : ℕ) : ℤ) := by
  have s0 : 0 < s := Nat.pos_of_ne_zero (NeZero.ne s)
  have H := arrayFacts data pre
  have gridN : ∀ u u', u + u' ≤ N → X u u' ≠ 0 → s ∣ u ∧ s ∣ u' :=
    fun u u' le => grid u u' (NR ▸ le)
  -- below `s` every row is below the lag, since `s ∣ D`
  have sD : s ≤ D := Nat.le_of_dvd data.lag_pos (unit_dvd_lag pair data pre gridN)
  have allShort : ∀ I J, ¬s ∣ I → I < s → R * s + γ < I + J → I + J < R * s + s → X I J = 0 :=
    fun I J _ Il _ _ => rows_below_lag pair data pre I (by omega) J
  exact high_choice_uncounted pair data LD pQ lowm mN pre mn sp aR RP γs es vs NR nN grid first
    allShort f read zero regular (choice.imp id fun k =>
      ⟨k.1, k.2, scores_generate data pre γs grid coarsest⟩)

end SkewExistenceAyb.History
