-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Comparison/LandingStageC5Grade.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Comparison/LandingStageC5Grade.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Comparison/LandingStageC5Grade.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Comparison.LandingStageC5Complete

/-!
# The `ε`-grading of a polynomial and the degree decomposition of its specialization

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:gradient`: "the complete-array grade is
the first cell-splice grade", i.e. the grading `x_ℓ ↦ ε x_ℓ` of the coordinate ring goes over,
under the specialization `ρ = 1`, `x_ℓ = h_ℓ`, to the decomposition into homogeneous components of
the complete ring.

* `hc_mul_X_succ`, `hc_mul_X_zero`: multiplication by a variable shifts the homogeneous component.
* `toComplete_coeff_scaleEps`: `toComplete ((scaleEps p).coeff d) = homogeneousComponent d
  (toComplete p)`.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open SkewGluing Endpoints Polynomial SkewCofactorIndependence MvPolynomial

section Hom

variable {σ : Type*} [DecidableEq σ]

theorem hc_mul_X_succ (q : MvPolynomial σ ℚ) (i : σ) (d : ℕ) :
    homogeneousComponent (d + 1) (q * X i) = homogeneousComponent d q * X i := by
  ext e
  rw [coeff_homogeneousComponent, coeff_mul_X', coeff_mul_X']
  by_cases hi : i ∈ e.support
  · rw [if_pos hi, if_pos hi, coeff_homogeneousComponent]
    have : (e - Finsupp.single i 1).degree + 1 = e.degree := by
      have h1 : e = (e - Finsupp.single i 1) + Finsupp.single i 1 := by
        ext j
        by_cases hj : j = i
        · subst hj
          have := Finsupp.mem_support_iff.mp hi
          simp; omega
        · simp [Finsupp.single_apply, Ne.symm hj]
      conv_rhs => rw [h1]
      rw [map_add, Finsupp.degree_single]
    by_cases h : e.degree = d + 1
    · rw [if_pos h, if_pos (by omega)]
    · rw [if_neg h, if_neg (by omega)]
  · rw [if_neg hi, if_neg hi]
    simp

theorem hc_mul_X_zero (q : MvPolynomial σ ℚ) (i : σ) :
    homogeneousComponent 0 (q * X i) = 0 := by
  ext e
  rw [coeff_homogeneousComponent, coeff_mul_X']
  by_cases hi : i ∈ e.support
  · rw [if_pos hi]
    have : 0 < e.degree := by
      have := Finsupp.mem_support_iff.mp hi
      have h2 : e i ≤ e.degree := Finsupp.le_degree i e
      omega
    rw [if_neg (by omega)]; simp
  · rw [if_neg hi]; simp

end Hom

/-- A polynomial whose terms of positive-letter degree `d` are read after the specialization:
the coefficient of `ε^d` of the `ε`-scaling specializes to the degree-`d` component. -/
theorem toComplete_coeff_scaleEps (p : CoordRing) (d : ℕ) :
    toComplete ((scaleEps p).coeff d) = homogeneousComponent d (toComplete p) := by
  induction p using MvPolynomial.induction_on generalizing d with
  | C a =>
    have h1 : scaleEps (MvPolynomial.C a) = Polynomial.C (MvPolynomial.C a) := by
      simp [scaleEps]
    have h2 : toComplete (MvPolynomial.C a) = MvPolynomial.C a := by simp [toComplete]
    rw [h1, h2, Polynomial.coeff_C]
    rcases d with _ | d
    · simp only [Nat.zero_eq, ite_true, h2, homogeneousComponent_zero]
      simp
    · simp only [show d + 1 ≠ 0 by omega, ite_false, map_zero]
      rw [homogeneousComponent_eq_zero]
      rw [totalDegree_C]; omega
  | add p q hp hq =>
    rw [map_add, Polynomial.coeff_add, map_add, hp, hq, map_add, map_add]
  | mul_X p i hp =>
    rcases i with _ | l
    · have h1 : scaleEps (p * X none) = scaleEps p * Polynomial.C (X none) := by
        simp [scaleEps]
      have h2 : toComplete (p * X none) = toComplete p := by simp [toComplete]
      rw [h1, h2, Polynomial.coeff_mul_C, map_mul, hp]
      simp [toComplete]
    · have h1 : scaleEps (p * X (some l))
          = Polynomial.X * Polynomial.C (X (some l)) * scaleEps p := by
        simp [scaleEps]; ring
      have h2 : toComplete (p * X (some l)) = toComplete p * X l := by simp [toComplete]
      rw [h1, h2]
      rcases d with _ | d
      · rw [mul_assoc, Polynomial.coeff_X_mul_zero, map_zero, hc_mul_X_zero]
      · rw [mul_assoc, Polynomial.coeff_X_mul, Polynomial.coeff_C_mul, map_mul, hp, hc_mul_X_succ]
        simp only [toComplete, RingHom.coe_coe, AlgHom.toRingHom_eq_coe, MvPolynomial.aeval_X]
        rw [mul_comm]

end SkewRibbonRecognition.Comparison
