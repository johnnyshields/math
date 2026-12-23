-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Comparison/PairLandingLine.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Comparison/PairLandingLine.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Comparison/PairLandingLine.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Comparison.PairWeightLine
import SkewRibbonRecognition.Comparison.LandingFirstRespShape

/-!
# The weight line of a rational `PG` entry of the landing first matrix

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:first-response` (the ordinary pair,
`ph:ordinary-pair`).

* `pair_line_landing`: if the `PG` entry of the first matrix of the actual chart is a nonzero
  rational `q`, the positions of the two letters lie on the line `p + g = s + r + δ + t`.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open PowerSeries

attribute [local instance] Classical.propDecidable

variable {L : LandingData} {s t : ℕ} {M : ℕ}

theorem pair_line_landing (hw : 0 ≤ L.μ.width) (σ : Fin (landingRows L).card)
    (d : WholeData L s t L.δ (listOf (landingRows L) (landingRows L).card)
      (listOf (landingColsOrd L t) (landingRows L).card) M)
    (p : OutsideP L.μ.E L.μ.width) (g : OutsideG L.μ.E L.μ.width) (q : ℚ) (hq0 : q ≠ 0)
    (hq : firstMatrix (landingPC L) (landingGC L) (landingF₁ L s t σ) (.inl p) (.inr g)
      = (q : CoordField (LandingCoords L))) :
    (p.val.toNat : ℤ) + g.val.toNat = s + L.μ.period.toNat + L.δ + t := by
  let _ : Algebra ℚ (CoordField (LandingCoords L)) := OreLocalization.instAlgebra
  let _ : Algebra ℚ (CoordField (FineCoords L)) := OreLocalization.instAlgebra
  rw [firstMatrix_eq_fineMap hw σ d] at hq
  have h : fineA t L.μ.period.toNat s L.δ (listOf (landingRows L) (landingRows L).card)
      (listOf (landingColsOrd L t) (landingRows L).card) (.inl p) (.inr g)
      = (q : CoordField (FineCoords L)) := by
    apply fineMap_injective L
    rw [hq, map_ratCast]
  exact pair_line_of_ne_zero d.hD p g q hq0 h

end SkewRibbonRecognition.Comparison
