/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/SwapOrientation.lean (dependency closure of the cell admission)
import SkewRestorationClock.Domino.SwapChartTurned
import SkewRestorationClock.Domino.ZeroCornerAssembly
import SkewRestorationClock.Domino.SelInclPos
import SkewRestorationClock.Windows.BordersWinOrientation

/-!
# `RibbonSwap` from the orientation of the mate

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `lem:span-head`) and «Whole components and the two end windows» (`lem:windows`).

`RibbonOrientation`: for a proper legal ribbon chart of pitch `p` and span at least `3`, the source
and every Schur mate satisfy `OrientationAgree p PF PH`, that is `UAgreeBelow p PF PH` or
`UAgreeBelow p PF PH.rotate`.  `ribbonSwap_of_orientation`: `RibbonSwap` from `RibbonOrientation`;
the plain disjunct gives the alternative `F_1^+` (`hswap_plain_of_uAgree`) and the turned disjunct
the alternative `F_1^-` (`hswap_turned_of_uAgree`).

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon
  SkewRestorationClock.Windows

/-- **The inputs of the source agree with those of every mate of a chart of span at least `3`, in
one of the two orientations.** -/
def RibbonOrientation : Prop :=
  ∀ (F : Diagram) (χ : Chart) (p : ℕ), IsProperLegalOfPitch χ p → χ.IsChartOf F → IsRibbon χ.D →
    ∀ {r : ℕ} (PF : Profile (r + 1)) (v : ℤ × ℤ), F = translate v PF.cells →
    ∀ (PH : Profile (r + 1)), PF.schur = PH.schur → 0 < χ.ω.width → 3 ≤ span χ.D →
      OrientationAgree p PF PH

/-- **`RibbonSwap` from the orientation of the mate.** -/
theorem ribbonSwap_of_orientation (h : RibbonOrientation) : RibbonSwap := by
  intro F χ p hχ hF hD r PF v hFeq PH hS hwpos hm s₀ hs1 hs2 hcor h3
  obtain ⟨hwin, hp1, hspanP, h1, h2, hsrcIncl⟩ := chart_span_data hχ hF hD PF v hFeq
  obtain ⟨-, -, -, -, hwp⟩ := hχ.span_data hF
  obtain ⟨hconjF, hconjH⟩ := conj_of_corner PF PH hS hm hwpos (hwin s₀ hs2) hcor
  intro L LF m W Bp Fp Fm
  rcases h F χ p hχ hF hD PF v hFeq PH hS hwpos h3 with hU | hU
  · exact Or.inl (hswap_plain_of_uAgree PF PH hS hp1 hspanP h1 h2 hm hwpos hwin hconjF hconjH
      hsrcIncl hs1 hs2 hcor hU hwp)
  · exact Or.inr (hswap_turned_of_uAgree PF PH hS hp1 hspanP h1 h2 hm hwpos hwin hconjF hconjH
      hsrcIncl hs1 hs2 hcor hU hwp)

/-- **`RibbonSelIncl` from the orientation of the mate, the rest of the identities and the
nonspanning inputs.** -/
theorem ribbonSelIncl_of_orientation_pos (ho : RibbonOrientation) (hr : RibbonSplitRest)
    (hin : RibbonNonspanningInputsPos) : RibbonSelIncl :=
  ribbonSelIncl_of_swap_pos (ribbonSwap_of_orientation ho) hr hin

end SkewRestorationClock.Domino
