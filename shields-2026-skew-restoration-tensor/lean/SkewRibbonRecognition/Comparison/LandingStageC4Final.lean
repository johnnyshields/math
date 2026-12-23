-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Comparison/LandingStageC4Final.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Comparison/LandingStageC4Final.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Comparison/LandingStageC4Final.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Comparison.LandingStageC4Grade

/-!
# The nonvanishing of `J_2` and `H_2` from the first graded part

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:gradient`: the first graded part of the
cutoff-two current is nonzero (`LandingFirstSplice`), hence the evaluated current `J_2` and the
order-two response `H_2 = ∑_n C_{2,n-2} [u^{n-1}] R(u)^{-1}` are nonzero in the returned
coordinates, and the diagonal gradient equation at the cutoff two follows from the baseline data.

* `landing_J2_ne_zero_of_firstSplice`, `landing_H2_ne_zero_of_firstSplice`.
* `landingGradientEq_of_firstSplice`: `LandingGradientEq` from the baseline data and
  `LandingFirstSplice`.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open SkewGluing Endpoints Finset Matrix Polynomial

variable {L : LandingData}

/-- The cutoff-two current as a polynomial in `ρ, x_1, x_2, …`. -/
noncomputable def currentPoly (L : LandingData) : CoordRing :=
  ∑ n ∈ Finset.Icc 2 L.M, plainLetter ((n : ℤ) - 1) * plainWeight L n

/-- The order-two response as a polynomial, after clearing the denominator `R_0^M`. -/
noncomputable def responsePoly (L : LandingData) : CoordRing :=
  ∑ n ∈ Finset.Icc 2 L.M, plainWeight L n * (MvPolynomial.X none) ^ (L.M - n)
    * clockInvPoly (n - 1)

theorem landingEv_plainLetter (s : ℕ) {z : ℤ} (hz : 1 ≤ z) :
    landingEv L s (plainLetter z) = landingR L z.toNat := by
  unfold plainLetter
  rw [dif_neg (by omega), dif_neg (by omega)]
  have := landingEv_x L s ⟨z.toNat, by omega⟩
  simpa using this

theorem jacobi_two_eq_currentPoly (s : ℕ) :
    jacobiForm (landingArray L s)
      (fun l : ℤ => if 1 ≤ l then landingR L l.toNat else 0) L.M 2
      = landingEv L s (currentPoly L) := by
  rw [jacobiForm_eq_sum, currentPoly, map_sum]
  refine Finset.sum_congr rfl fun n hn => ?_
  rw [Finset.mem_Icc] at hn
  rw [cutoffWeight_two_eq, map_mul, if_pos (by omega), landingEv_plainLetter s (by omega),
    mul_comm]

theorem coeff_scaleEps_currentPoly (μ : ℕ) :
    (scaleEps (currentPoly L)).coeff (μ + 1) = gradeSplice L μ := by
  unfold currentPoly gradeSplice
  rw [map_sum, Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl fun n hn => ?_
  rw [Finset.mem_Icc] at hn
  rw [map_mul, scaleEps_plainLetter_pos _ (by omega), mul_assoc, Polynomial.coeff_X_mul,
    Polynomial.coeff_C_mul, coeff_scaleEps_plainWeight]

/-- **`J_2 ≠ 0` from the first graded part.** -/
theorem landing_J2_ne_zero_of_firstSplice (s μ : ℕ) (h : LandingFirstSplice L μ) :
    jacobiForm (landingArray L s)
      (fun l : ℤ => if 1 ≤ l then landingR L l.toNat else 0) L.M 2 ≠ 0 := by
  rw [jacobi_two_eq_currentPoly]
  intro h0
  have h1 : currentPoly L = 0 := (landingEv_injective L s) (by rw [h0, map_zero])
  apply h.2
  rw [← coeff_scaleEps_currentPoly, h1, map_zero, Polynomial.coeff_zero]

theorem coeff_mul_aux {R : Type*} [CommRing R] (P Q : R[X]) (μ : ℕ)
    (hP : ∀ i < μ, P.coeff i = 0) (hQ : Q.coeff 0 = 0) :
    (P * Q).coeff (μ + 1) = P.coeff μ * Q.coeff 1 := by
  rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.sum_eq_single_of_mem μ (Finset.mem_range.mpr (by omega))]
  · simp
  · intro i hi hne
    rcases lt_or_gt_of_ne hne with h | h
    · rw [hP i h, zero_mul]
    · have : μ + 1 - i = 0 := by
        have := Finset.mem_range.mp hi; omega
      simp [this, hQ]

theorem coeff_scaleEps_responsePoly (μ : ℕ)
    (hlt : ∀ g < μ, ∀ j k : ℤ, gradeDiff g (cellProfile L.V).2 (cellProfile L.V').2 j k = 0) :
    (scaleEps (responsePoly L)).coeff (μ + 1)
      = -((MvPolynomial.X none) ^ (L.M - 2) * gradeSplice L μ) := by
  unfold responsePoly gradeSplice
  rw [map_sum, Polynomial.finsetSum_coeff, Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun n hn => ?_
  rw [Finset.mem_Icc] at hn
  have hP : ∀ i < μ, (scaleEps (plainWeight L n)).coeff i = 0 := fun i hi => by
    rw [coeff_scaleEps_plainWeight, gradeWeight_lt L hlt hi]
  have hQ : (scaleEps (clockInvPoly (n - 1))).coeff 0 = 0 := by
    rw [coeff_zero_scaleEps_clockInvPoly, if_neg (by omega)]
  have e : scaleEps (plainWeight L n * (MvPolynomial.X none) ^ (L.M - n) * clockInvPoly (n - 1))
      = Polynomial.C ((MvPolynomial.X none) ^ (L.M - n))
        * (scaleEps (plainWeight L n) * scaleEps (clockInvPoly (n - 1))) := by
    rw [map_mul, map_mul, map_pow, scaleEps_rho, Polynomial.C_pow]; ring
  rw [e, Polynomial.coeff_C_mul, coeff_mul_aux _ _ μ hP hQ, coeff_scaleEps_plainWeight,
    coeff_one_scaleEps_clockInvPoly (n - 1) (by omega)]
  have hn1 : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by omega
  rw [hn1]
  have hpow : (MvPolynomial.X none : CoordRing) ^ (L.M - 2)
      = (MvPolynomial.X none) ^ (L.M - n) * (MvPolynomial.X none) ^ (n - 1 - 1) := by
    rw [← pow_add]; congr 1; omega
  rw [hpow]
  ring

theorem hExpr_mul (s : ℕ) :
    (landingEv L s (MvPolynomial.X none)) ^ L.M *
      ∑ n ∈ Finset.Icc 2 L.M, cutoffWeight L s 2 n
        * PowerSeries.coeff (n - 1) (clockSeries L s)⁻¹
      = landingEv L s (responsePoly L) := by
  rw [Finset.mul_sum, responsePoly, map_sum]
  refine Finset.sum_congr rfl fun n hn => ?_
  rw [Finset.mem_Icc] at hn
  have h := rho_pow_mul_coeff_clock_inv L s (n - 1) (by omega)
  rw [show n - 1 + 1 = n by omega] at h
  rw [map_mul, map_mul, map_pow, ← h, cutoffWeight_two_eq]
  have : L.M = (L.M - n) + n := by omega
  conv_lhs => rw [this, pow_add]
  ring

/-- **`H_2 ≠ 0` from the first graded part.** -/
theorem landing_H2_ne_zero_of_firstSplice (s μ : ℕ) (h : LandingFirstSplice L μ) :
    ∑ n ∈ Finset.Icc 2 L.M, cutoffWeight L s 2 n
        * PowerSeries.coeff (n - 1) (clockSeries L s)⁻¹ ≠ 0 := by
  intro h0
  have h1 := hExpr_mul (L := L) s
  rw [h0, mul_zero] at h1
  have h2 : responsePoly L = 0 := (landingEv_injective L s) (by rw [← h1, map_zero])
  have h3 := coeff_scaleEps_responsePoly (L := L) μ h.1
  rw [h2, map_zero, Polynomial.coeff_zero] at h3
  have h4 : ((MvPolynomial.X none : CoordRing) ^ (L.M - 2) * gradeSplice L μ) = 0 := by
    simpa using h3.symm
  exact h.2 ((mul_eq_zero.mp h4).resolve_left (pow_ne_zero _ (MvPolynomial.X_ne_zero _)))

/-- **The diagonal gradient equation of a landing from the baseline data and the first graded
part of the cutoff-two current.**  This is `landingGradientEq_of_baselineJ` with the two
nonvanishing hypotheses `H_2 ≠ 0` and `J_2 ≠ 0` replaced by the single polynomial input
`LandingFirstSplice L μ`. -/
theorem landingGradientEq_of_firstSplice {s t r v : ℕ} (hw : 0 ≤ L.μ.width)
    (σ : Fin (landingRows L).card)
    (d : WholeData L s t L.δ (listOf (landingRows L) (landingRows L).card)
      (listOf (landingColsOrd L t) (landingRows L).card) L.M)
    (B₀ C₀ : Fin (landingRows L).card → ℕ)
    (hB : ∀ b, (B₀ b : ℤ) = listOf (landingRows L) (landingRows L).card b)
    (hC : ∀ c, (C₀ c : ℤ) = listOf (landingColsOrd L t) (landingRows L).card c)
    (hr : r = L.μ.period.toNat) {Q β τ : ℕ} (D : RotSameData L s t r v B₀ C₀ Q β τ)
    (hτ : τ ≤ 1) (T : WaveTransports L s t r v B₀ C₀ Q β)
    (μ : ℕ) (hμ : LandingFirstSplice L μ) :
    LandingGradientEq L s t σ :=
  landingGradientEq_of_baselineJ hw σ d B₀ C₀ hB hC hr D hτ T
    (landing_H2_ne_zero_of_firstSplice s μ hμ) (landing_J2_ne_zero_of_firstSplice s μ hμ)

end SkewRibbonRecognition.Comparison
