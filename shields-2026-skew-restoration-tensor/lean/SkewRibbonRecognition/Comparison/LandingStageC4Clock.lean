-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Comparison/LandingStageC4Clock.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Comparison/LandingStageC4Clock.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Comparison/LandingStageC4Clock.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Comparison.LandingStageC4Plain

/-!
# The coefficients of the inverse clock as evaluated polynomials

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:gradient`: the coefficient
`U_m = [u^m] R(u)^{-1}` of the inverse of the substituted clock `R(u) = R_0 + ∑ R_ℓ u^ℓ` satisfies
`R_0^{m+1} U_m = V_m(R_0, R_1, …)` for the polynomial `V_m` of the recursion
`V_0 = 1`, `V_m = -∑_{i=1}^m x_i ρ^{i-1} V_{m-i}`.

* `clockInvPoly`: the polynomial `V_m`.
* `rho_pow_mul_coeff_clock_inv`: `R_0^{m+1} U_m = V_m` for `m ≤ M`.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open SkewGluing Endpoints Finset Matrix Polynomial

/-- The polynomial `V_m` with `ρ^{m+1} [u^m] R(u)^{-1} = V_m`: `V_0 = 1`,
`V_m = -∑_{i=1}^m x_i ρ^{i-1} V_{m-i}`. -/
noncomputable def clockInvPoly : ℕ → CoordRing
  | m =>
    if h : m = 0 then 1
    else -∑ i : Fin m, plainLetter ((i : ℕ) + 1) * (MvPolynomial.X none) ^ (i : ℕ)
      * clockInvPoly (m - 1 - i)
termination_by m => m
decreasing_by omega

theorem clockInvPoly_zero : clockInvPoly 0 = 1 := by
  rw [clockInvPoly]; simp

theorem clockInvPoly_succ (m : ℕ) :
    clockInvPoly (m + 1) = -∑ i ∈ Finset.range (m + 1),
      plainLetter ((i : ℕ) + 1) * (MvPolynomial.X none) ^ i * clockInvPoly (m - i) := by
  rw [clockInvPoly, dif_neg (by omega), ← Fin.sum_univ_eq_sum_range
    (fun i => plainLetter ((i : ℕ) + 1) * (MvPolynomial.X none) ^ i * clockInvPoly (m - i))]
  rfl

variable (L : LandingData)

theorem coeff_zero_clockSeries (s : ℕ) :
    PowerSeries.coeff 0 (clockSeries L s) = landingEv L s (MvPolynomial.X none) := by
  rw [PowerSeries.coeff_zero_eq_constantCoeff_apply]
  unfold clockSeries
  rw [constantCoeff_wholeCoord, landingEv_rho]
  rfl

theorem coeff_clockSeries_plain (s i : ℕ) (hi1 : 1 ≤ i) (hiM : i ≤ L.M) :
    PowerSeries.coeff i (clockSeries L s) = landingEv L s (plainLetter (i : ℤ)) := by
  rw [coeff_clockSeries_pos s i hi1 hiM]
  unfold plainLetter
  rw [dif_neg (by omega), dif_neg (by omega)]
  have := landingEv_x L s ⟨i, by omega⟩
  simpa using this.symm

/-- **The inverse clock.**  For `m ≤ M`, `R_0^{m+1} [u^m] R(u)^{-1} = V_m` in the returned
coordinates. -/
theorem rho_pow_mul_coeff_clock_inv (s : ℕ) :
    ∀ m, m ≤ L.M → (landingEv L s (MvPolynomial.X none)) ^ (m + 1)
      * PowerSeries.coeff m (clockSeries L s)⁻¹ = landingEv L s (clockInvPoly m) := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm
    have hc : PowerSeries.constantCoeff (clockSeries L s) ≠ 0 := constantCoeff_clockSeries (L := L) s
    have hρ : landingEv L s (MvPolynomial.X none) ≠ 0 := by
      rw [← coeff_zero_clockSeries, PowerSeries.coeff_zero_eq_constantCoeff_apply]; exact hc
    rcases m with _ | m
    · rw [clockInvPoly_zero, map_one, pow_one, PowerSeries.coeff_zero_eq_constantCoeff_apply,
        PowerSeries.constantCoeff_inv, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
        coeff_zero_clockSeries, mul_inv_cancel₀ hρ]
    · have hprod := PowerSeries.mul_inv_cancel (clockSeries L s) hc
      have h0 := congrArg (PowerSeries.coeff (m + 1)) hprod
      rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
        Finset.sum_range_succ', PowerSeries.coeff_one, if_neg (by omega)] at h0
      simp only [Nat.sub_zero] at h0
      rw [coeff_zero_clockSeries] at h0
      rw [clockInvPoly_succ, map_neg, map_sum]
      have hsum : ∑ i ∈ Finset.range (m + 1),
          landingEv L s (plainLetter ((i : ℕ) + 1) * (MvPolynomial.X none) ^ i * clockInvPoly (m - i))
          = ∑ i ∈ Finset.range (m + 1), PowerSeries.coeff (i + 1) (clockSeries L s)
              * (landingEv L s (MvPolynomial.X none)) ^ i
              * ((landingEv L s (MvPolynomial.X none)) ^ (m - i + 1)
                * PowerSeries.coeff (m - i) (clockSeries L s)⁻¹) := by
        refine Finset.sum_congr rfl fun i hi => ?_
        have hi' := Finset.mem_range.mp hi
        rw [map_mul, map_mul, map_pow, ih (m - i) (by omega) (by omega),
          coeff_clockSeries_plain L s (i + 1) (by omega) (by omega)]
        push_cast
        rfl
      rw [hsum]
      have h1 : ∑ i ∈ Finset.range (m + 1), PowerSeries.coeff (i + 1) (clockSeries L s)
              * (landingEv L s (MvPolynomial.X none)) ^ i
              * ((landingEv L s (MvPolynomial.X none)) ^ (m - i + 1)
                * PowerSeries.coeff (m - i) (clockSeries L s)⁻¹)
          = (landingEv L s (MvPolynomial.X none)) ^ (m + 1) *
            ∑ i ∈ Finset.range (m + 1), PowerSeries.coeff (i + 1) (clockSeries L s)
              * PowerSeries.coeff (m - i) (clockSeries L s)⁻¹ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i hi => ?_
        have hi' := Finset.mem_range.mp hi
        have : m + 1 = i + (m - i + 1) := by omega
        rw [this, pow_add]
        ring_nf
      rw [h1]
      simp only [Nat.add_sub_add_right] at h0
      have h2 : ∑ i ∈ Finset.range (m + 1), PowerSeries.coeff (i + 1) (clockSeries L s)
              * PowerSeries.coeff (m - i) (clockSeries L s)⁻¹
            = - (landingEv L s (MvPolynomial.X none) * PowerSeries.coeff (m + 1) (clockSeries L s)⁻¹) :=
        eq_neg_of_add_eq_zero_left h0
      rw [h2]
      ring

end SkewRibbonRecognition.Comparison
