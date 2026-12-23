-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Children/DefectOrder.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Children/DefectOrder.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Children/DefectOrder.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Children.SecondCutoffs
import SkewCoframeRigidity.Coframe.CoequalData

/-!
# The order of the defect at an arbitrary field of letters

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:stationary-packet` ("the coequal-data
lemma gives `ord_z D ≥ M + 1`"): over any commutative ring, if `G` and `C` have constant term `1`
and the top coefficients `[H G]_M` and `[H C]_M` agree, the clipped operator has no coefficient
through `z^M`; then `J_1 = 0`.  The coframes of two Schur-equal diagrams satisfy the top-coefficient
equality over the generic letters (`coequal_data`); at a specialization it is the equality of the
two top quotients.

* `hD0_of_top`, `jPrefix_one_eq_zero_of_top`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open Polynomial

variable {R : Type*} [CommRing R]

theorem hD0_of_top (M : ℕ) (G C : R[X]) (Hs : PowerSeries R) (hG : G.coeff 0 = 1) (hC : C.coeff 0 = 1)
    (htop : PowerSeries.coeff M (Hs * (G : PowerSeries R)) = PowerSeries.coeff M (Hs * (C : PowerSeries R))) :
    ∀ n ≤ M, (SkewCoframeRigidity.clippedOp M G C Hs).coeff n = 0 :=
  SkewCoframeRigidity.Coframe.clippedOp_coeff_eq_zero M G C Hs hG hC htop

theorem jPrefix_one_eq_zero_of_top (κ : R) (M : ℕ) (hM : 1 ≤ M) (G C : R[X])
    (hg : ∀ k, M < k → G.coeff k = 0) (hc : ∀ k, M < k → C.coeff k = 0) (Hs : PowerSeries R)
    (hG : G.coeff 0 = 1) (hC : C.coeff 0 = 1)
    (htop : PowerSeries.coeff M (Hs * (G : PowerSeries R)) = PowerSeries.coeff M (Hs * (C : PowerSeries R))) :
    jPrefix (adjDiff κ M (fun k => G.coeff k) (fun k => C.coeff k)) M
      (fun l => PowerSeries.coeff l Hs) 1 = 0 :=
  jPrefix_one_eq_zero κ M hM G C hg hc Hs (hD0_of_top M G C Hs hG hC htop)

end SkewRibbonRecognition
