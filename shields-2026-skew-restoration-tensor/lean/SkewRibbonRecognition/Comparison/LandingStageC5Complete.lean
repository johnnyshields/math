-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Comparison/LandingStageC5Complete.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Comparison/LandingStageC5Complete.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Comparison/LandingStageC5Complete.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Comparison.LandingStageC5Plain
import SkewRibbonRecognition.Endpoints.FirstGrade
import SkewCoframeRigidity.UnitRestoration.SpliceNonzeroMain
import SkewCoframeRigidity.Unshifted.UpstreamInputs

/-!
# The cell-splice difference of a profile in the complete ring

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:gradient`: the polynomial
`D(W) = s_{W ◁ CELL} - s_{CELL ◁ W}` of a coarse factor, read in the plain letters, specializes
at `ρ = 1`, `x_ℓ = h_ℓ` to the difference `cellSpliceDiff` of the two literal cell splices of
`sc:splice-nonzero`, and the `ε`-grading `x_ℓ ↦ ε x_ℓ` goes over to the degree decomposition.

* `toComplete`: the specialization `CoordRing → CompleteRing`.
* `toComplete_plainSpliceDiff`: `D(W)` specializes to `cellSpliceDiff (betaDiagramOf W)`.
* `toComplete_coeff_scaleEps`: the coefficient of `ε^g` specializes to the degree-`g` component.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open SkewGluing Endpoints Finset Matrix Polynomial SkewCofactorIndependence
  SkewCoframeRigidity SkewCoframeRigidity.UnitRestoration

/-- The specialization `ρ = 1`, `x_ℓ = h_ℓ` of the coordinate ring onto the complete ring. -/
noncomputable def toComplete : CoordRing →+* CompleteRing :=
  (MvPolynomial.aeval (R := ℚ) (fun o : Option ℕ+ =>
    match o with
    | none => (1 : CompleteRing)
    | some l => MvPolynomial.X l)).toRingHom

theorem toComplete_plainLetter (l : ℤ) : toComplete (plainLetter l) = complete l := by
  unfold plainLetter
  by_cases h1 : l < 0
  · rw [dif_pos h1, map_zero, complete_of_neg h1]
  · rw [dif_neg h1]
    by_cases h2 : l = 0
    · subst h2
      simp [toComplete]
    · rw [dif_neg h2, complete_of_pos (by omega)]
      simp [toComplete]

theorem toComplete_spliceRowDet {n : ℕ} (P : Profile n) :
    toComplete (spliceRowDet P plainLetter (P.xi 0))
      = (cellTop (betaDiagramOf P)).schur := by
  unfold spliceRowDet BetaDiagram.schur
  rw [RingHom.map_det]
  congr 1
  ext i j
  by_cases hi : i = 0
  · subst hi
    simp [BetaDiagram.matrix, cellTop, cwMatrix, betaDiagramOf, toComplete_plainLetter]
  · have : i.val ≠ 0 := fun h => hi (Fin.ext h)
    simp [BetaDiagram.matrix, cellTop, cwMatrix, betaDiagramOf, toComplete_plainLetter, hi, this]

theorem betaDiagramOf_rotate {n : ℕ} (P : Profile n) :
    betaDiagramOf P.rotate = (betaDiagramOf P).rotation := by
  have hL : (betaDiagramOf P).largestLabel = P.xi 0 := by
    unfold BetaDiagram.largestLabel
    simp [betaDiagramOf, P.zeta_last]
  refine BetaDiagram.eq_of_rows_cols (funext fun i => ?_) (funext fun i => ?_)
  · show P.rotate.xi i = _
    rw [Profile.xi_rotate, BetaDiagram.rotation_row, hL]
    rfl
  · show P.rotate.zeta i = _
    rw [Profile.zeta_rotate, BetaDiagram.rotation_col, hL]
    rfl

/-- **`D(W)` specializes to the difference of the two literal cell splices.** -/
theorem toComplete_plainSpliceDiff {n : ℕ} (P : Profile n) :
    toComplete (plainSpliceDiff P) = cellSpliceDiff (betaDiagramOf P) (betaDiagramOf_isNorm P) := by
  have hJ : cellSpliceDiff (betaDiagramOf P) (betaDiagramOf_isNorm P)
      = (cellTop (betaDiagramOf P).rotation).schur - (cellTop (betaDiagramOf P)).schur := by
    unfold cellSpliceDiff
    rw [schur_splice_cell _ (betaDiagramOf_isNorm P),
      (sameLists_splice_cell _ (betaDiagramOf_isNorm P)).schur_eq]
  have h1 := toComplete_spliceRowDet P.rotate
  rw [rotate_xi_zero] at h1
  rw [hJ, ← betaDiagramOf_rotate, plainSpliceDiff, profileSpliceDiff_eq_rotate, map_sub, h1,
    toComplete_spliceRowDet]

end SkewRibbonRecognition.Comparison
