-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Children/KappaNeZero.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Children/KappaNeZero.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Children/KappaNeZero.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Children.MixedMovingTheta

/-!
# The proper corner `κ` is nonzero in the chart field

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:stationary-packet` ("neutralize the
unique coarse top letter using its nonzero proper corner"): for a connected coarse diagram the
determinant of the proper block of its coherent matrix is a nonzero polynomial in the coarse
letters (`properDet_ne_zero`); the letter dictionary `letterAlg` is a ring map out of the field
`CohField`, hence injective, so the image of `κ` in the enlarged chart field is nonzero.

* `letterAlg_properDet_ne_zero`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open MvPolynomial SkewGluing SkewRibbonRecognition.Comparison SkewCoframeRigidity.Coframe
  SkewCofactorIndependence

variable (L : LandingData) (s : ℕ)

theorem letterAlg_properDet_ne_zero {n : ℕ} {D : BetaDiagram (n + 1)} (hD : D.Connected) :
    letterAlg L s (algebraMap CohRing CohField
      (properMatrixOf (X : ℕ → CohRing) D).det) ≠ 0 := by
  intro h
  have hinj : Function.Injective (letterAlg L s) := (letterAlg L s).toRingHom.injective
  have h1 := (map_eq_zero_iff (letterAlg L s) hinj).mp h
  have h2 := (map_eq_zero_iff (algebraMap CohRing CohField)
    (IsFractionRing.injective CohRing CohField)).mp h1
  exact properDet_ne_zero hD h2

end SkewRibbonRecognition
