-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Children/SplLandingProfile.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Children/SplLandingProfile.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Children/SplLandingProfile.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.MixedCoframeSupport
import SkewRibbonRecognition.Comparison.ActualSupport
import SkewRibbonRecognition.Comparison.LandingStageC5Half

/-!
# Profile facts of the landing used by the neutral assembly

`xi0_cellProfile_eq` (`(cellProfile L.V).2.xi 0 = L.M`) and the unit properties of the proper block
at the landing letters for the connected profiles `(cellProfile L.V).2` and its half-turn
(`properUnit_landing`, `properUnit_landing_rotate`), from `span_eq_xi_zero` and
`properDet_hMix_ne_zero`.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open SkewGluing SkewCofactorIndependence SkewCoframeRigidity SkewCoframeRigidity.Coframe Endpoints

variable {L : LandingData}

theorem xi0_cellProfile_eq : (cellProfile L.V).2.xi 0 = L.M := by
  have h := span_eq_xi_zero L.connV
  have hMM : (L.M : ℤ) = span L.V := rfl
  rw [← h, hMM]

theorem properUnit_landing (s : ℕ) :
    IsUnit (properMatrixOf (hMix L s) (betaDiagramOf (cellProfile L.V).2)).det :=
  (properDet_hMix_ne_zero (L := L) s (betaDiagramOf_connected _)).isUnit

theorem properUnit_landing_rotate (s : ℕ) :
    IsUnit (properMatrixOf (hMix L s) (betaDiagramOf (cellProfile L.V).2.rotate)).det :=
  (properDet_hMix_ne_zero (L := L) s (betaDiagramOf_connected _)).isUnit

end SkewRibbonRecognition.Comparison
