/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonRecognition.Children.SplGCEval
import SkewRibbonRecognition.Children.SplMatrixPowersChart

/-!
# `ph:matrix-powers` at the landing letters, up to the two cutoff inputs

The crossed-assignment dichotomy `matrixPowers_of_chart` instantiated at the right and left
coframes `G = coframeOf (hMix L s) (betaDiagramOf P)`, `C = leftCoframeOf …` of two Schur-equal
profiles of equal top.  The keyed boundary entries are the differences of the `evalOne` images of
`absAdj` (`keyedBoundary_diff`), `hGC` is `hGC_of_E`, the degrees of `G, G'` and the constant terms
are read off the coframes, and `κ ≠ 0` is the unit hypothesis.  Left as hypotheses: the
boundary identity `hA` and the cutoff sums `hcurl`, and `ρ_0 ≠ 0`.

**Vacuous at the landing letters.**  The hypothesis that the full Jacobi-Trudi determinant vanishes
at `hMix L s` cannot hold there (the evaluated determinant is nonzero), so this file's statements
hold only at letters where it does; the landing uses the neutral-letter versions
(`matrixPowers_landing_neutral`, `matrixPowers_final_neutral`, `hGC_neutral'`, `q1Raw_neutral`).

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open SkewGluing Endpoints SkewCofactorIndependence SkewCoframeRigidity SkewCoframeRigidity.Coframe
  SkewCoframeRigidity.FixedCap Matrix Finset Polynomial

variable {L : LandingData}

theorem coeff_coframeOf_eq_zero_of_top_le {n : ℕ} (P : Profile n)
    (h : ℕ → CoordField (LandingCoords L)) {k : ℕ} (hk : (P.xi 0).toNat ≤ k) :
    (coframeOf h (betaDiagramOf P)).coeff k = 0 := by
  have hx0 := xi_nonneg P 0
  have hxp : 0 < (P.xi 0) := by
    have := P.xi_sub_zeta 0; have := P.r_pos 0; have := P.zeta_nonneg 0; omega
  rw [coeff_coframeOf, if_neg (by omega), zero_add]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [if_neg]
  have h1 := xi_le_top P j.castSucc
  have h2 := P.xi_sub_zeta j.castSucc
  have h3 := P.r_pos j.castSucc
  have h4 := P.zeta_nonneg j.castSucc
  unfold colPos
  simp only [betaDiagramOf]
  rw [P.zeta_last]
  omega

/-- **The cutoff equation of `ph:matrix-powers`, instantiated.**  Hypotheses `hA`, `hcurl` and
`hρ` are the inputs not yet derived. -/
theorem matrixPowers_of_chart_inst (s : ℕ) {n : ℕ} {P P' : Profile n}
    (hs : P.schur = P'.schur)
    (hT : IsUnit (properMatrixOf (hMix L s) (betaDiagramOf P)).det)
    (hdet : (fullMatrixOf (hMix L s) (betaDiagramOf P)).det = 0)
    (hT' : IsUnit (properMatrixOf (hMix L s) (betaDiagramOf P')).det)
    (hdet' : (fullMatrixOf (hMix L s) (betaDiagramOf P')).det = 0) (hM : P.xi 0 = P'.xi 0)
    (hM1 : 1 ≤ (P.xi 0).toNat) (rho : ℕ → CoordField (LandingCoords L)) (hρ : rho 0 ≠ 0)
    (hA : ∀ d, 1 ≤ d → d ≤ (P.xi 0).toNat - 1 →
      rho 0 * ((evalOne (landingEvMix L s) (absAdj P (d : ℤ) 0) -
            evalOne (landingEvMix L s) (absAdj P' (d : ℤ) 0)) +
          (evalOne (landingEvMix L s) (absAdj P (P.xi 0) (((P.xi 0).toNat - d : ℕ) : ℤ)) -
            evalOne (landingEvMix L s) (absAdj P' (P'.xi 0) (((P.xi 0).toNat - d : ℕ) : ℤ))))
        + ∑ D ∈ Finset.Ioo d (P.xi 0).toNat, rho (D - d) *
          (evalOne (landingEvMix L s) (absAdj P (D : ℤ) 0) -
            evalOne (landingEvMix L s) (absAdj P' (D : ℤ) 0)) = 0)
    (hcurl : ∀ a, 1 ≤ a → a ≤ (P.xi 0).toNat - 1 →
      ∑ E ∈ Ico a (P.xi 0).toNat, (coframeOf (hMix L s) (betaDiagramOf P)).coeff E *
          ∑ y ∈ antidiagonal ((P.xi 0).toNat + a - 1 - E), (rho y.1 / rho 0) *
            (leftCoframeOf (hMix L s) (betaDiagramOf P)).coeff y.2 =
      ∑ E ∈ Ico a (P.xi 0).toNat, (coframeOf (hMix L s) (betaDiagramOf P')).coeff E *
          ∑ y ∈ antidiagonal ((P.xi 0).toNat + a - 1 - E), (rho y.1 / rho 0) *
            (leftCoframeOf (hMix L s) (betaDiagramOf P')).coeff y.2) :
    (coframeOf (hMix L s) (betaDiagramOf P) = coframeOf (hMix L s) (betaDiagramOf P') ∧
      tprod (P.xi 0).toNat (fun k => rho k / rho 0)
          (leftCoframeOf (hMix L s) (betaDiagramOf P)) =
        tprod (P.xi 0).toNat (fun k => rho k / rho 0)
          (leftCoframeOf (hMix L s) (betaDiagramOf P'))) ∨
    (coframeOf (hMix L s) (betaDiagramOf P) =
        tprod (P.xi 0).toNat (fun k => rho k / rho 0)
          (leftCoframeOf (hMix L s) (betaDiagramOf P')) ∧
      tprod (P.xi 0).toNat (fun k => rho k / rho 0)
          (leftCoframeOf (hMix L s) (betaDiagramOf P)) =
        coframeOf (hMix L s) (betaDiagramOf P')) := by
  have hx0 := xi_nonneg P 0
  have hM' : P'.xi 0 = P.xi 0 := hM.symm
  refine matrixPowers_of_chart (P.xi 0).toNat hM1 (cornerOf (hMix L s) (betaDiagramOf P))
    (cornerOf_ne_zero_of_unit P _ hT) rho hρ _ _ _ _
    (fun k hk => coeff_coframeOf_eq_zero_of_top_le P _ hk)
    (fun k hk => coeff_coframeOf_eq_zero_of_top_le P' _ (by rw [hM']; exact hk))
    (by rw [coeff_zero_coframeOf, coeff_zero_coframeOf])
    (by rw [coeff_zero_leftCoframeOf, coeff_zero_leftCoframeOf])
    (fun D => evalOne (landingEvMix L s) (absAdj P (D : ℤ) 0) -
      evalOne (landingEvMix L s) (absAdj P' (D : ℤ) 0))
    (fun D => evalOne (landingEvMix L s) (absAdj P (P.xi 0) (((P.xi 0).toNat - D : ℕ) : ℤ)) -
      evalOne (landingEvMix L s) (absAdj P' (P'.xi 0) (((P.xi 0).toNat - D : ℕ) : ℤ)))
    ?_ ?_ hA ?_ hcurl
  · intro D hD0 hDM
    have := (keyedBoundary_diff (L := L) s hs hT hT' hdet hM (D := (D : ℤ)) (by omega)
      (by omega)).1
    rw [this]
    have e : (P.xi 0 - (D : ℤ)).toNat = (P.xi 0).toNat - D := by omega
    rw [e]
  · intro D hD0 hDM
    have := (keyedBoundary_diff (L := L) s hs hT hT' hdet hM
      (D := (((P.xi 0).toNat - D : ℕ) : ℤ)) (by omega) (by omega)).2
    rw [this]
    have e : ((((P.xi 0).toNat - D : ℕ) : ℤ)).toNat = (P.xi 0).toNat - D := by simp
    have e2 : (P.xi 0).toNat - ((P.xi 0).toNat - D) = D := by omega
    rw [e]
  · intro t ht
    exact hGC_of_E s hs hT hdet hT' hdet' hM (by omega)

end SkewRibbonRecognition.Comparison
