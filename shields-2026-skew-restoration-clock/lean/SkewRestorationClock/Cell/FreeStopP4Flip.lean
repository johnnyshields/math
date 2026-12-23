/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Cell.FreeStopChart
import SkewRestorationClock.Grid.FreeHeadsBetweenP4

/-!
# The flipped `p = 4` pair does not have free first and last internal heads

Formalizes `shields-2026-skew-restoration-clock.tex`, «Admitting a mark on a single copy»
(`prop:admission`): "The first and reflected last internal heads are free."

The chart of the source `p4Mate` has the nonribbon outer `p4OuterM` (span `4`), whose height at `1` is not
`1` (`p4OuterM_height_one_ne`).  By `not_both_cuts_of_height_ne` (from `free_heads_heights`), no mate of `p4Mate` at this chart has both the
cut at `p + w + 1 = 6` and the cut at `(M - 1) p = 12`: the first and the last internal heads are not both
free, and `enterBoardData_of_chart` does not apply at this orientation.  (The instance of the lemma at
`p4Src` is not stated: the kernel check of that application times out on the cast
`Prof.span p4Src = Prof.span p4Mate`.)

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows
  SkewRestorationClock.Ribbon SkewRestorationClock.Words SkewRestorationClock.Strip
  SkewRestorationClock.Probes SkewRestorationClock.Grid PowerSeries

set_option synthInstance.maxHeartbeats 1000000

/-- The height of the outer of the flipped `p = 4` pair at `1` is not `1`. -/
theorem p4OuterM_height_one_ne : heightB p4FlipChart.D 1 ≠ 1 := by decide +kernel

/-- **No both cuts at `p + w + 1` and `(M - 1) p` when the outer has height `≠ 1` at `1`.** -/
theorem not_both_cuts_of_height_ne {F : Diagram} {χ : Chart} {p : ℕ} (hχ : IsProperLegalOfPitch χ p)
    (hF' : χ.IsChartOf F) {r r' : ℕ} (PF : Profile (r + 1)) (PH : Profile (r' + 1)) (v : ℤ × ℤ)
    (hFeq : F = translate v PF.cells) (hS : PF.schur = PH.schur)
    (hm : Prof.span PH = Prof.span PF) (hne : heightB χ.D 1 ≠ 1) :
    ¬ (IsCut (hm ▸ Prof.properPaddedInverse PH) (p + (χ.ω.width + 1)) ∧
      IsCut (hm ▸ Prof.properPaddedInverse PH) ((span χ.D - 1) * p)) := fun h =>
  hne (free_heads_heights hχ hF' PF PH v hFeq hS hm h.1 h.2).1

end SkewRestorationClock.Cell
