-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Comparison/SplLeftCoframeConv.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Comparison/SplLeftCoframeConv.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Comparison/SplLeftCoframeConv.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Comparison.SplCoframeConv
import SkewRibbonRecognition.Endpoints.LeftCoframeBridge
import SkewRibbonRecognition.Endpoints.EndpointScalarExact

/-!
# The left coframe polynomial over the letters of `Λ`

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:endpoint-splice`: the left coframe
polynomial `leftCoframeOf fracLetters (betaDiagramOf P)` is the right coframe of the rotation
(`leftCoframe_eq_leftCoframeOf`), so its coefficient at the position `a` is `gfullK hΛK P.rotate a`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewCofactorIndependence SkewCoframeRigidity SkewCoframeRigidity.Coframe
  SkewCoframeRigidity.FixedCap
  SkewRibbonRecognition.Comparison Endpoints Polynomial

/-- **The left coframe polynomial over the letters of `Λ` is the right coframe of the rotation.** -/
theorem leftCoframeOf_fracLetters_eq {n : ℕ} (P : Profile n) :
    leftCoframeOf fracLetters (betaDiagramOf P) = coframeOf fracLetters (betaDiagramOf P.rotate) :=
  (leftCoframe_eq_leftCoframeOf fracLetters P (isUnit_properMatrix_frac P)).symm

/-- **The coefficient of the left coframe polynomial is `gfullK` of the rotation.** -/
theorem coeff_leftCoframeOf_eq_gfullK {n : ℕ} (P : Profile n) (a : ℕ) :
    (leftCoframeOf fracLetters (betaDiagramOf P)).coeff a = gfullK hΛK P.rotate (a : ℤ) := by
  rw [leftCoframeOf_fracLetters_eq]
  exact coeff_coframeOf_eq_gfullK P.rotate a

end SkewRibbonRecognition
