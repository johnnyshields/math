/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Operators.Tied2Delta
import SkewRestorationClock.Ribbon.Homog.Tied2Rank

/-!
# The end traces of the middle windows of the initial and terminal head, without rank input

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `lem:tied`): "Thus `lem:threshold` excludes the excess, also for units.  The first and
last middle determinants and ranks agree."

`tied_hend_cross` is `lem_tied_hDelta_cross` with its rank input `hrank` supplied by
`tied_middle_rank_cross` (the unit count).  Its conclusion is the input `hend` of
`Cell.tied_mid_hDelta_of_end` for `b = M p`.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open Matrix HahnSeries PowerSeries SkewGluing SkewRestorationClock.Ribbon SkewRestorationClock.Words
  SkewRestorationClock.Operators

/-- **The end traces of the middle windows agree** (counts of every prime color and the unit
count), for the initial and the terminal head of the mate of a chart. -/
theorem tied_hend_cross {F : Diagram} {χ : Chart} {p : ℕ}
    (hchart : IsProperLegalOfPitch χ p) (hF' : χ.IsChartOf F) (hD : IsRibbon χ.D) {r r' : ℕ}
    (PF : Profile (r + 1)) (PH : Profile (r' + 1)) (v : ℤ × ℤ) (hFeq : F = translate v PF.cells)
    (hS : PF.schur = PH.schur) (hm : Prof.span PH = Prof.span PF) {t d w' : ℕ} (ht1 : 1 ≤ t)
    (ht : t < span χ.D) (hw' : χ.ω.width = 2 * d + 2 + w')
    (hnosp : ∀ t, 1 ≤ t → t < span χ.D →
      blk (hm ▸ Prof.properPaddedInverse PH) (t * p) (t * p) (χ.ω.width + 1) 0
        (Fin.last χ.ω.width) = 0 ∧
      blk (antiT (hm ▸ Prof.properPaddedInverse PH)) (t * p) (t * p) (χ.ω.width + 1) 0
        (Fin.last χ.ω.width) = 0)
    (hcutM : IsCut (hm ▸ Prof.properPaddedInverse PH) (t * p + (d + 1)) ∧
      IsCut (antiT (hm ▸ Prof.properPaddedInverse PH)) (t * p + (d + 1)))
    (hwfull : t * p + (χ.ω.width + 1) ≤ Prof.span PF + 1)
    (eF : (Finset.univ.image (Prof.properCol PF)) ≃ (Finset.univ.image (Prof.properRow PF)))
    (he : ∀ c d : (Finset.univ.image (Prof.properCol PF)),
        ((c : Fin (Prof.span PF + 1)) : ℕ) < (d : Fin (Prof.span PF + 1)) →
          ((eF c : Fin (Prof.span PF + 1)) : ℕ) < ((eF d : Fin (Prof.span PF + 1)) : ℕ))
    (hweak : ∀ c : (Finset.univ.image (Prof.properCol PF)),
        ((c : Fin (Prof.span PF + 1)) : ℕ) ≤ ((eF c : Fin (Prof.span PF + 1)) : ℕ))
    (hcross : (∀ q, t * p < q → q ≤ t * p + d → 0 < cross eF q) ∧
      (∀ q, t * p < q → q ≤ t * p + d → 0 < cross (turnPair eF) q)) :
    ∀ v, v < w' + 1 →
      Matrix.trace (shiftMat (w' + 1) v *
          blk (projOp (Prof.span PF) (hm ▸ Prof.properPaddedInverse PH) jtSeries)
            (d + 1 + span χ.D * p) (d + 1 + span χ.D * p) (w' + 1)) =
        Matrix.trace (shiftMat (w' + 1) v *
          blk (projOp (Prof.span PF) (hm ▸ Prof.properPaddedInverse PH) jtSeries)
            (d + 1) (d + 1) (w' + 1)) := by
  have h := lem_tied_hDelta_cross hchart hF' hD PF PH v hFeq hS hm ht1 ht hw' hnosp hcutM hwfull
    eF he hweak hcross
    (Homog.tied_middle_rank_cross hchart hF' hD PF PH v hFeq hS hm ht1 ht hw' hnosp hcutM hwfull
      eF he hweak hcross)
  simpa using h

end SkewRestorationClock.Cell
