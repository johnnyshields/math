-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Endpoints/SpliceEquality.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Endpoints/SpliceEquality.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Endpoints/SpliceEquality.lean (dependency closure of the cell admission)
import SkewCoframeRigidity.Coframe.Coherent
import SkewRibbonRecognition.Endpoints.Normalization
import SkewRibbonRecognition.Endpoints.SpliceScalar

/-!
# Equal Schur functions and equal corners of the endpoint splices

Formalizes `shields-2026-skew-ribbon-recognition.tex`, section "Endpoint scalars and ordinary
reflection" (`app:endpoints`, `ph:endpoint-splice`).

From the whole scalar identity, read in the fraction field of `Λ`, the splices `S = D ◁ J` and
`T = J ◁ B` of connected normalized diagrams with caps of the same span have `s_S = s_T` and
`κ_B = κ_D`.  The scalar identity is the input; everything after it is proved: cross-multiplication
by the splice determinant, irreducibility of the splices, non-division by the lighter corners, and
the normalization of the associate constant.

Sorry-free.
-/

namespace SkewRibbonRecognition.Endpoints

open SkewGluing SkewCofactorIndependence SkewCoframeRigidity SkewCoframeRigidity.Coframe
  SkewCoframeRigidity.FixedCap SkewRibbonRecognition.Comparison Polynomial

/-- The letters of `Λ` in its fraction field. -/
noncomputable def fracLetters : ℕ → FractionRing Lambda :=
  fun k => algebraMap Lambda (FractionRing Lambda) (lambdaLetters k)

theorem schurOf_frac {n : ℕ} (D : BetaDiagram n) :
    schurOf fracLetters D = algebraMap Lambda (FractionRing Lambda) (schurOf lambdaLetters D) := by
  unfold schurOf
  rw [RingHom.map_det]
  congr 1
  ext i j
  simp only [fullMatrixOf, Matrix.of_apply, RingHom.mapMatrix_apply, Matrix.map_apply]
  exact SkewCoframeRigidity.Coframe.letterOf_map (algebraMap Lambda (FractionRing Lambda)) (map_zero _) lambdaLetters _

theorem properMatrix_frac {n : ℕ} (D : BetaDiagram (n + 1)) :
    properMatrixOf fracLetters D =
      (algebraMap Lambda (FractionRing Lambda)).mapMatrix (properMatrixOf lambdaLetters D) := by
  ext i j
  simp only [properMatrixOf, Matrix.of_apply, RingHom.mapMatrix_apply, Matrix.map_apply]
  exact SkewCoframeRigidity.Coframe.letterOf_map (algebraMap Lambda (FractionRing Lambda)) (map_zero _) lambdaLetters _

theorem cornerOf_frac {n : ℕ} (D : BetaDiagram (n + 1)) :
    cornerOf fracLetters D =
      algebraMap Lambda (FractionRing Lambda) (cornerOf lambdaLetters D) := by
  unfold cornerOf
  rw [properMatrix_frac, ← RingHom.map_det]
  simp

theorem properDet_frac_isUnit {n : ℕ} {D : BetaDiagram (n + 1)} (hc : D.Connected) :
    IsUnit (properMatrixOf fracLetters D).det := by
  rw [properMatrix_frac, ← RingHom.map_det]
  refine isUnit_iff_ne_zero.mpr ((map_ne_zero_iff _ (IsFractionRing.injective Lambda _)).2 ?_)
  have := cornerOf_lambda_ne_zero hc
  unfold cornerOf at this
  intro h
  rw [h, mul_zero] at this
  exact this rfl

variable {j d c : ℕ}

/-- **Equal Schur functions and equal corners of the two splices.** -/
theorem splice_schur_corner_eq (J : BetaDiagram (j + 1)) (D : BetaDiagram (d + 1))
    (B : BetaDiagram (c + 1)) (hJ : IsNorm J) (hD : IsNorm D) (hB : IsNorm B)
    (hJc : J.Connected) (hDc : D.Connected) (hBc : B.Connected) (hrow : B.row 0 = D.row 0)
    (hscalar : PowerSeries.coeff (J.row 0 + D.row 0).toNat (seriesOf fracLetters *
      ((coframeOf fracLetters J * leftCoframeOf fracLetters D -
        leftCoframeOf fracLetters J * coframeOf fracLetters B : (FractionRing Lambda)[X]) :
        PowerSeries (FractionRing Lambda))) = 0) :
    schurOf lambdaLetters (splice D J hD hJ) = schurOf lambdaLetters (splice J B hJ hB) ∧
      cornerOf lambdaLetters B = cornerOf lambdaLetters D := by
  have hcross := cross_mul_splices fracLetters J D B hJ hD hB (properDet_frac_isUnit hJc)
    (properDet_frac_isUnit hDc) (properDet_frac_isUnit hBc) hrow hscalar
  rw [cornerOf_frac, cornerOf_frac, schurOf_frac, schurOf_frac, ← map_mul, ← map_mul] at hcross
  have hcross' := IsFractionRing.injective Lambda (FractionRing Lambda) hcross
  have hassoc := associated_splices J D B hJ hD hB hJc hDc hBc hcross'
  have hs := eq_of_associated_schurOf _ _ hassoc
  refine ⟨hs, ?_⟩
  rw [hs] at hcross'
  exact mul_right_cancel₀ (schurOf_lambda_ne_zero _) hcross'

end SkewRibbonRecognition.Endpoints
