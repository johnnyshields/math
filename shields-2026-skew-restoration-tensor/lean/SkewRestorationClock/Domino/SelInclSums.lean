/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/SelInclSums.lean (spanning ribbon head inclusions (prop:spanning chain))
import SkewRestorationClock.Domino.ZeroCornerSums
import SkewRestorationClock.Domino.SwapFinal

/-!
# `RibbonSelIncl` from the sum comparison, without `RibbonSwap` and `RibbonOrientation`

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`prop:ribbon-outer`, `prop:spanning`, `lem:transverse`).

`ribbonSplitIds_of_sums`: the four identities of the descent (`RibbonSplitIds`) from
`RibbonSplitRest` alone.  The first of them, `eq:transverse` at `(j, 1, j + 1)`, is `htr_of_sums`
(`Domino/ZeroCornerSums`); `ribbonSplitIds_of_swap` obtains it from `RibbonSwap` instead.  Every
input of `htr_of_sums` is produced from the chart: the source inclusions and heights by
`chart_span_data`, the agreement of `W` by `hW_of_schur_eq`, the conjugacy and the first-row forms
of the reference head by `conj_of_corner` and the spanning-head inclusion
(`lem_span_head_incl_of_heights`, `lem_span_head_incl_minus_of_heights`), the variations by
`exists_variation_series`.

`ribbonSelInclSpanning_of_sums`, `ribbonSelIncl_of_sums_final`: the spanning case of `RibbonSelIncl`
and `RibbonSelIncl` from `RibbonSplitRest` alone.

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon
  SkewRestorationClock.Words PowerSeries Matrix

/-- **The four identities of the descent from `RibbonSplitRest`, without `RibbonSwap`.** -/
theorem ribbonSplitIds_of_sums (hr : RibbonSplitRest) : RibbonSplitIds := by
  intro F χ p hχ hF hD r PF v hFeq PH hS hwpos hm s₀ hs1 hs2 hcor L m W Bp Bm S hSA hSB
  obtain ⟨hwin, hp1, hspanP, h1, h2, hsrcIncl⟩ := chart_span_data hχ hF hD PF v hFeq
  obtain ⟨hm', hWs⟩ := hW_of_schur_eq PF PH hS
  have hWag : ∀ n ≤ χ.ω.width,
      coeff n (jtSeries * unitU m (Prof.properPaddedInverse PF) jtSeries *
        unitU m (antiT (Prof.properPaddedInverse PF)) jtSeries) = coeff n W := by
    intro n hn
    have := hWs n (by omega)
    simp only [W, L, m]
    simpa [mul_assoc] using this
  obtain ⟨hboth, hselfAll, hself⟩ := hr F χ p hχ hF hD PF v hFeq PH hS hwpos hm s₀ hs1 hs2 hcor
    S hSA hSB
  refine ⟨fun u hu j hj1 hjM => ?_, hboth, hselfAll, hself⟩
  exact htr_of_sums PF PH hS hp1 hspanP h1 h2 hm hwpos hwin hsrcIncl (s₀ := s₀) hs1 hs2 hcor hWag
    S hSA hSB u hu j hj1 hjM

/-- **The spanning case of `RibbonSelIncl` from `RibbonSplitRest` alone.** -/
theorem ribbonSelInclSpanning_of_sums (hr : RibbonSplitRest) : RibbonSelInclSpanning :=
  ribbonSelInclSpanning_of_zeroCorner
    (ribbonZeroCornerIncl_of_splitIds (ribbonSplitIds_of_sums hr))

/-- **`RibbonSelIncl` from `RibbonSplitRest` alone.** -/
theorem ribbonSelIncl_of_sums_final (hr : RibbonSplitRest) : RibbonSelIncl :=
  ribbonSelIncl_of_alternatives_final ribbonSelInclWidthZero (ribbonSelInclSpanning_of_sums hr)

end SkewRestorationClock.Domino
