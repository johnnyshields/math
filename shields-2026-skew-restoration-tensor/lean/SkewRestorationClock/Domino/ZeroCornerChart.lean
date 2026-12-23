/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/ZeroCornerChart.lean (dependency closure of the cell admission)
import SkewRestorationClock.Domino.ZeroCornerSplit
import SkewRestorationClock.Domino.SpanningIncl

/-!
# `RibbonZeroCornerIncl` from the identities of the descent on the actual boards

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `prop:spanning`).

`RibbonSplitIds`: for a proper legal ribbon chart of positive width, a mate profile and a spanning
internal head `s₀`, every head split of the actual boards with the reference `A = B_{s₀}^+ - c E_0`
(`c` making the corner of `A` zero) satisfies the four identities of `SplitIds`.

`ribbonZeroCornerIncl_of_splitIds`: `RibbonZeroCornerIncl` from `RibbonSplitIds` (the chart data, the
spanning head and the head boards come from the chart; the inclusion at the head `i` is
`incl_zero_corner_of_split`).

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon SkewRestorationClock.Words
  PowerSeries Matrix

/-- **The four identities of the descent hold for the head split of the actual boards.** -/
def RibbonSplitIds : Prop :=
  ∀ (F : Diagram) (χ : Chart) (p : ℕ), IsProperLegalOfPitch χ p → χ.IsChartOf F → IsRibbon χ.D →
    ∀ {r : ℕ} (PF : Profile (r + 1)) (v : ℤ × ℤ), F = translate v PF.cells →
    ∀ (PH : Profile (r + 1)), PF.schur = PH.schur → 0 < χ.ω.width →
    ∀ hm : Prof.span PH = Prof.span PF, ∀ s₀ : ℕ, 1 ≤ s₀ → s₀ < span χ.D →
      blk (hm ▸ Prof.properPaddedInverse PH) (s₀ * p) (s₀ * p) (χ.ω.width + 1) 0
        (Fin.last χ.ω.width) ≠ 0 →
    let L := hm ▸ Prof.properPaddedInverse PH
    let m := Prof.span PF
    let W := jtSeries * unitU m L jtSeries * unitU m (antiT L) jtSeries
    let Bp : ℕ → Matrix (Fin (χ.ω.width + 1)) (Fin (χ.ω.width + 1)) LambdaField :=
      fun j => blk (projOp m L jtSeries) (j * p) (j * p) (χ.ω.width + 1)
    let Bm : ℕ → Matrix (Fin (χ.ω.width + 1)) (Fin (χ.ω.width + 1)) LambdaField :=
      fun j => blk (projOp m (antiT L) jtSeries) (j * p) (j * p) (χ.ω.width + 1)
    ∀ S : HeadSplit χ.ω.width W (span χ.D),
      S.A = Bp s₀ - (corner (Bp s₀) / constantCoeff W) • E0 χ.ω.width W →
      (∀ j, 1 ≤ j → j < span χ.D → S.Bp j = Bp j ∧ S.Bm j = Bm j) → SplitIds S

/-- **`RibbonZeroCornerIncl` from the identities of the descent.** -/
theorem ribbonZeroCornerIncl_of_splitIds (h : RibbonSplitIds) : RibbonZeroCornerIncl := by
  classical
  intro F χ p hχ hF hD r PF v hFeq PH hS hwpos hm hns i hi1 hi2 hz1 _ hw0 hws
  obtain ⟨hwin, hp1, hspanP, h1, h2, hsrcIncl⟩ := chart_span_data hχ hF hD PF v hFeq
  obtain ⟨s₀, hs1, hs2, hcor⟩ := spanning_head_of_not_nosp PF PH hm hspanP hns
  obtain ⟨hconjF, hconjH⟩ := conj_of_corner PF PH hS hm hwpos (hwin s₀ hs2) hcor
  obtain ⟨CH, IH, hH, i1, i3⟩ := incl_zero_corner_of_split PF PH hS hp1 hspanP h1 h2 hm hwpos hwin
    hconjF hconjH hsrcIncl hs1 hs2 hcor hi1 hi2 hz1 (h F χ p hχ hF hD PF v hFeq PH hS hwpos hm s₀
      hs1 hs2 hcor)
  obtain ⟨hc', hi'⟩ := natSet_sel_cast hm (Prof.isPaddedInverse_properPaddedInverse PH) hH
  have hwi := hwin i hi2
  exact ⟨incl_of_natSet_eq (by omega) hwi hw0 hws hc' hi' i1,
    incl_of_natSet_eq (by omega) hwi hw0 hws (natSet_map_rev_congr hm.symm _ _ hi')
      (natSet_map_rev_congr hm.symm _ _ hc') i3⟩

/-- **`RibbonSelIncl` from the identities of the descent and the nonspanning inputs.** -/
theorem ribbonSelIncl_of_alternatives_splitIds (h : RibbonSplitIds)
    (hin : RibbonNonspanningInputs) : RibbonSelIncl :=
  ribbonSelIncl_of_alternatives_zeroCorner (ribbonZeroCornerIncl_of_splitIds h) hin

end SkewRestorationClock.Domino
