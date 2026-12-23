-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Endpoints/SpliceDeterminant.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Endpoints/SpliceDeterminant.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Endpoints/SpliceDeterminant.lean (dependency closure of the cell admission)
import SkewCoframeRigidity.FixedCap.SpliceIdentity

/-!
# The determinant of a horizontal splice

Formalizes `shields-2026-skew-ribbon-recognition.tex`, section "Endpoint scalars and ordinary
reflection" (`app:endpoints`, `ph:endpoint-splice`).

For connected normalized diagrams `A` and `Z` of spans `a` and `c`, the horizontal splice has
`s_{A ◁ Z} / (κ_A κ_Z) = [z^{a+c}] H C_A G_Z`, where `C_A` is the complete left coframe of `A` and
`G_Z` the complete right coframe of `Z`.  Over a field of letters, with both proper corner matrices
invertible, this is the splice identity of the coframe library stated with the two coframes.

Sorry-free.
-/

namespace SkewRibbonRecognition.Endpoints

open SkewCofactorIndependence SkewCoframeRigidity SkewCoframeRigidity.Coframe
  SkewCoframeRigidity.FixedCap Polynomial
open scoped Matrix

variable {L : Type*} [Field L] {k b : ℕ}

/-- **The splice determinant.**  `s_{K ◁ B} = κ_K κ_B [z^{c+a}] H C_K G_B`. -/
theorem schurOf_splice_coframes (h : ℕ → L) (K : BetaDiagram (k + 1)) (B : BetaDiagram (b + 1))
    (hK : IsNorm K) (hB : IsNorm B) (hKu : IsUnit (properMatrixOf h K).det)
    (hBu : IsUnit (properMatrixOf h B).det) :
    schurOf h (splice K B hK hB) = cornerOf h K * cornerOf h B *
      PowerSeries.coeff (B.row 0 + K.row 0).toNat (seriesOf h *
        ((leftCoframeOf h K * coframeOf h B : L[X]) : PowerSeries L)) := by
  have hw := leftVecOf_vecMul h K hKu
  have hg : properMatrixOf h B *ᵥ coframeVecOf h B = -topVecOf h B := by
    unfold coframeVecOf
    rw [Matrix.mulVec_neg, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hBu, Matrix.one_mulVec]
  have := schurOf_splice (h := h) (K := K) (B := B) (hK := hK) (hB := hB)
    (leftVecOf h K) (coframeVecOf h B) hw hg hKu
  rw [this]
  rfl

end SkewRibbonRecognition.Endpoints
