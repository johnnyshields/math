-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Children/SplGCEval.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Children/SplGCEval.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Children/SplGCEval.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.MixedKeyedBridge
import SkewRibbonRecognition.Cofaces.AdjugateCoeffs
import SkewRibbonRecognition.Endpoints.FirstGradeDiagonals
import SkewRibbonRecognition.Endpoints.AllJNeutral

/-!
# The product of the two coframes below `M`, at the landing letters

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:matrix-powers`, "below \(M\) the common
class fixes the product", at the letters `hMix L s`.  The graded coupled product
`CoupledEq` (`coupledEq_of_schur_eq`) is evaluated at the letters; each boundary entry is
`κ` times two coframe coefficients (`absAdjSpec_eq_coframes`), so the coupled sum is
\(\kappa^2\,[z^t](G\,C)\), with \(G,C\) the right and left coframes (constant terms \(1\)).

* `evalOne_absAdj_hMix`, `hGC_of_E`.

**Vacuous at the landing letters.**  The hypothesis that the full Jacobi-Trudi determinant vanishes
at `hMix L s` cannot hold there (the evaluated determinant is nonzero), so this file's statements
hold only at letters where it does; the landing uses the neutral-letter versions
(`matrixPowers_landing_neutral`, `matrixPowers_final_neutral`, `hGC_neutral'`, `q1Raw_neutral`).

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open SkewGluing Endpoints SkewCofactorIndependence SkewCoframeRigidity SkewCoframeRigidity.Coframe
  SkewCoframeRigidity.FixedCap Matrix Finset

variable {L : LandingData}

theorem evalOne_absAdj_hMix (s : ℕ) {n : ℕ} (P : Profile n) (j k : ℤ) :
    evalOne (landingEvMix L s) (absAdj P j k) = absAdjSpec (hMix L s) P j k := by
  classical
  unfold absAdj absAdjSpec
  by_cases hX : ∃ i, P.xi i = j
  · by_cases hY : ∃ l, P.zeta l = k
    · rw [dif_pos hX, dif_pos hY, dif_pos hX, dif_pos hY]
      exact evalOne_adjugate_coherent s P _ _
    · rw [dif_pos hX, dif_neg hY, dif_pos hX, dif_neg hY]; simp
  · rw [dif_neg hX, dif_neg hX]; simp

theorem coeff_zero_coframeOf {n : ℕ} (P : Profile n) (h : ℕ → CoordField (LandingCoords L)) :
    (coframeOf h (betaDiagramOf P)).coeff 0 = 1 := by
  rw [coeff_coframeOf, if_pos rfl, Finset.sum_eq_zero, add_zero]
  intro j _
  rw [if_neg (by have := colPos_pos P j; omega)]

theorem coeff_zero_leftCoframeOf {n : ℕ} (P : Profile n) (h : ℕ → CoordField (LandingCoords L)) :
    (leftCoframeOf h (betaDiagramOf P)).coeff 0 = 1 := by
  rw [coeff_leftCoframeOf, if_pos rfl, Finset.sum_eq_zero, add_zero]
  intro j _
  rw [if_neg (by have := leftExp_pos P j; omega)]

/-- **The coupled product of the boundaries at the letters is `κ² [z^t](G C)`.** -/
theorem coupled_eval_eq (s : ℕ) {n : ℕ} (P : Profile n)
    (hT : IsUnit (properMatrixOf (hMix L s) (betaDiagramOf P)).det)
    (hdet : (fullMatrixOf (hMix L s) (betaDiagramOf P)).det = 0) {t : ℕ}
    (ht : (t : ℤ) < P.xi 0) :
    evalOne (landingEvMix L s) (∑ i ∈ range (t + 1), rightBd P i * leftBd P (t - i)) =
      cornerOf (hMix L s) (betaDiagramOf P) ^ 2 *
        (coframeOf (hMix L s) (betaDiagramOf P) *
          leftCoframeOf (hMix L s) (betaDiagramOf P)).coeff t := by
  have hM0 := xi_nonneg P 0
  rw [map_sum, Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hit : i ≤ t := Nat.lt_succ_iff.mp (mem_range.mp hi)
  rw [map_mul, rightBd, leftBd, evalOne_absAdj_hMix, evalOne_absAdj_hMix,
    absAdjSpec_eq_coframes P _ hT hdet _ _ (by omega) le_rfl (by omega),
    absAdjSpec_eq_coframes P _ hT hdet _ _ (by push_cast [hit]; omega) (by omega) le_rfl,
    adjugate_last_zero_eq_corner]
  have e1 : (P.xi 0 - P.xi 0).toNat = 0 := by simp
  have e2 : (P.xi 0 - (P.xi 0 - ((t - i : ℕ) : ℤ))).toNat = t - i := by
    push_cast [hit]; simp
  rw [e1, e2, Int.toNat_natCast, Int.toNat_zero, coeff_zero_leftCoframeOf, coeff_zero_coframeOf]
  ring

theorem cornerOf_ne_zero_of_unit {n : ℕ} (P : Profile n) (h : ℕ → CoordField (LandingCoords L))
    (hT : IsUnit (properMatrixOf h (betaDiagramOf P)).det) :
    cornerOf h (betaDiagramOf P) ≠ 0 :=
  mul_ne_zero (pow_ne_zero _ (by simp)) hT.ne_zero

/-- **`hGC` at the landing letters.**  For Schur-equal profiles of equal top, the coefficients of
`G C` below `M` agree, where `G`, `C` are the right and left coframes at the letters `hMix L s`. -/
theorem hGC_of_E (s : ℕ) {n : ℕ} {P P' : Profile n} (hs : P.schur = P'.schur)
    (hT : IsUnit (properMatrixOf (hMix L s) (betaDiagramOf P)).det)
    (hdet : (fullMatrixOf (hMix L s) (betaDiagramOf P)).det = 0)
    (hT' : IsUnit (properMatrixOf (hMix L s) (betaDiagramOf P')).det)
    (hdet' : (fullMatrixOf (hMix L s) (betaDiagramOf P')).det = 0) (hM : P.xi 0 = P'.xi 0)
    {t : ℕ} (ht : (t : ℤ) < P.xi 0) :
    (coframeOf (hMix L s) (betaDiagramOf P) *
        leftCoframeOf (hMix L s) (betaDiagramOf P)).coeff t =
      (coframeOf (hMix L s) (betaDiagramOf P') *
        leftCoframeOf (hMix L s) (betaDiagramOf P')).coeff t := by
  have hc := coupledEq_of_schur_eq hM hs t ht
  have e1 := coupled_eval_eq s P hT hdet ht
  have e2 := coupled_eval_eq s P' hT' hdet' (by rw [← hM]; exact ht)
  have hκ := corner_eq_of_schur_eq hs (hMix L s)
  have hκ0 := cornerOf_ne_zero_of_unit P _ hT
  have := congrArg (evalOne (landingEvMix L s)) hc
  rw [e1, e2, ← hκ] at this
  exact mul_left_cancel₀ (pow_ne_zero 2 hκ0) this

end SkewRibbonRecognition.Comparison
