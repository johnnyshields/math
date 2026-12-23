-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Children/HeqLetters.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Children/HeqLetters.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Children/HeqLetters.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Children.KappaNeZero
import SkewRibbonRecognition.Children.DefectNeutral
import SkewRibbonRecognition.Cofaces.SqSpecialize
import SkewCoframeRigidity.Unshifted.Endpoints
import SkewRibbonRecognition.Endpoints.SplicePartA

/-!
# The neutral letters of the enlarged chart field

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:stationary-packet`: the letters
`hL k = letterAlg (cohLetters k)` of the enlarged chart field `E`, in which the coarse letters
`H_1, …, H_{M-1}` are independent, and the neutral letters `hN = update hL M t` where the top
letter `t` makes the full determinant of the coarse profile vanish.

* `hL`, `properDet_unit_hL`, `exists_hN`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open MvPolynomial SkewGluing SkewRibbonRecognition.Comparison SkewCoframeRigidity.Coframe
  SkewCofactorIndependence Matrix

variable (L : LandingData) (s : ℕ)

/-- The generic coarse letters in the enlarged chart field. -/
noncomputable def hL : ℕ → CoordField (BigCoords L) := fun k => letterAlg L s (cohLetters k)

theorem properMatrixOf_hL {n : ℕ} (D : BetaDiagram (n + 1)) :
    properMatrixOf (hL L s) D =
      (letterAlg L s : CohField →ₐ[ℚ] CoordField (BigCoords L)).toRingHom.mapMatrix
        (properMatrixOf cohLetters D) := by
  ext i j
  simp only [properMatrixOf, Matrix.of_apply, RingHom.mapMatrix_apply, Matrix.map_apply, letterOf]
  split_ifs
  · simp
  · rfl

theorem properDet_unit_hL {n : ℕ} {D : BetaDiagram (n + 1)} (hD : D.Connected) :
    IsUnit (properMatrixOf (hL L s) D).det := by
  rw [properMatrixOf_hL, ← RingHom.map_det]
  refine isUnit_iff_ne_zero.mpr ?_
  exact (map_ne_zero_iff _ (letterAlg L s).toRingHom.injective).mpr (properDet_cohLetters_ne_zero hD)

theorem properDet_unit_update {n : ℕ} {D : BetaDiagram (n + 1)} (hD : D.Connected) (t : CoordField (BigCoords L)) :
    IsUnit (properMatrixOf (Function.update (hL L s) (span D) t) D).det := by
  have : properMatrixOf (Function.update (hL L s) (span D) t) D = properMatrixOf (hL L s) D :=
    SkewCoframeRigidity.Unshifted.properMatrixOf_congr D (fun k hk => Function.update_of_ne (by omega) _ _)
  rw [this]; exact properDet_unit_hL L s hD

/-- **The neutral letters.** -/
theorem exists_hN {n : ℕ} (P : Profile n) :
    ∃ t : CoordField (BigCoords L),
      (fullMatrixOf (Function.update (hL L s) (span (betaDiagramOf P)) t) (betaDiagramOf P)).det
        = 0 :=
  neutral_letter (hL L s) (betaDiagramOf P) (properDet_unit_hL L s (Endpoints.betaDiagramOf_connected P))

end SkewRibbonRecognition
