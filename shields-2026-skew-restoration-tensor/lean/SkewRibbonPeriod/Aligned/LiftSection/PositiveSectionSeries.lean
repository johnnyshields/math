-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Aligned/LiftSection/PositiveSectionSeries.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Aligned/LiftSection/PositiveSectionSeries.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Aligned/LiftSection/PositiveSectionSeries.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Aligned.LiftSection.SectionSeries

/-!
# Coefficients of the positive section

Formalizes `shields-2026-skew-ribbon-period.tex`, "A returned section realizes the whole
polynomial" (`prop:noncell-realization`, `eq:positive-section`).

The coefficients of `G† = g + g_τ z^τ (S(z^q) - 1)` and of the residual numerator
`L† = l + l_τ z^τ (Y(z^q) S(z^q) - 1)`: off the low band `[0, q)` they are supported on the
residue class `τ mod q`, where they read the coefficients of `S` and of `Y S`.

Sorry-free.
-/

namespace SkewRibbonPeriod

open PowerSeries

variable {K : Type*} [Field K] {q : ℕ} (hq : q ≠ 0)

/-- The coefficients of `expand q S - 1` for `S` with constant term one. -/
theorem coeff_expand_sub_one {S : K⟦X⟧} (hS : constantCoeff S = 1) (n : ℕ) :
    coeff n (expand q hq S - 1) = if n = 0 then 0 else if q ∣ n then coeff (n / q) S else 0 := by
  rw [map_sub, coeff_expand, PowerSeries.coeff_one]
  by_cases h0 : n = 0
  · subst h0
    simp [coeff_zero_eq_constantCoeff_apply, hS]
  · simp [h0]

/-- The coefficient of a shifted multiple. -/
theorem coeff_C_mul_X_pow_mul (a : K) (τ : ℕ) (f : K⟦X⟧) (k : ℕ) :
    coeff k (C a * X ^ τ * f) = if τ ≤ k then a * coeff (k - τ) f else 0 := by
  rw [mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul']
  split_ifs <;> simp

/-- The coefficients of `G†`. -/
theorem coeff_positiveSectionG {g S : K⟦X⟧} (hS : constantCoeff S = 1) (τ k : ℕ) :
    coeff k (positiveSectionG q hq τ g S) = coeff k g +
      if τ ≤ k then coeff τ g * (if k - τ = 0 then 0 else if q ∣ k - τ then
        coeff ((k - τ) / q) S else 0) else 0 := by
  unfold positiveSectionG
  rw [map_add, coeff_C_mul_X_pow_mul, coeff_expand_sub_one hq hS]

/-- The coefficients of `L†`. -/
theorem coeff_positiveSectionNum {l Y S : K⟦X⟧} (hYS : constantCoeff (Y * S) = 1) (τ k : ℕ) :
    coeff k (positiveSectionNum q hq τ l Y S) = coeff k l +
      if τ ≤ k then coeff τ l * (if k - τ = 0 then 0 else if q ∣ k - τ then
        coeff ((k - τ) / q) (Y * S) else 0) else 0 := by
  unfold positiveSectionNum
  rw [map_add, ← map_mul, coeff_C_mul_X_pow_mul, coeff_expand_sub_one hq hYS]

/-- The constant coefficient of `G†` is one when the phase is positive. -/
theorem constantCoeff_positiveSectionG {g S : K⟦X⟧} (hg : constantCoeff g = 1) {τ : ℕ}
    (hτ : τ ≠ 0) : constantCoeff (positiveSectionG q hq τ g S) = 1 := by
  simp [positiveSectionG, hg, hτ]

/-- The constant coefficient of `L†` is that of `l` when the phase is positive. -/
theorem constantCoeff_positiveSectionNum {l Y S : K⟦X⟧} (hl : constantCoeff l = 1) {τ : ℕ}
    (hτ : τ ≠ 0) : constantCoeff (positiveSectionNum q hq τ l Y S) = 1 := by
  simp [positiveSectionNum, hl, hτ]

/-- The constant coefficient of `H†` is one. -/
theorem constantCoeff_positiveSectionH {g l Y S : K⟦X⟧} (hg : constantCoeff g = 1)
    (hl : constantCoeff l = 1) {τ : ℕ} (hτ : τ ≠ 0) :
    constantCoeff (positiveSectionH q hq τ g l Y S) = 1 := by
  have hG : constantCoeff (positiveSectionG q hq τ g S) = 1 :=
    constantCoeff_positiveSectionG hq hg hτ
  unfold positiveSectionH
  rw [map_mul, constantCoeff_positiveSectionNum hq hl hτ, PowerSeries.constantCoeff_inv, hG]
  simp

end SkewRibbonPeriod
