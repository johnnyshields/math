/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Domino.PaperNeighbors
import SkewRestorationClock.Operators.RibbonJoinChart
import SkewRestorationClock.Probes.Pitch
import SkewRestorationClock.Probes.SingleRow

/-!
# `prop:spanning` and `prop:ribbon-outer` as theorems

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `prop:spanning`, `prop:ribbon-outer`).

* `ribbonSelInclSpanning_final : RibbonSelInclSpanning`: for a proper legal chart over a ribbon
  outer of positive width and a Schur mate `PH` of the source, if some internal head of the mate
  spans, then at every internal head the two inclusions hold in the plain and the turned reading
  (`SelInclConcl`).
* `propRibbonOuter_final : PropRibbonOuter`: for a proper legal chart `F = D ∘_ω E` of pitch `p`
  over a ribbon outer and every connected Schur mate `H` of `F`, exactly two labeled residues of
  the words of `H` vary modulo `p`, and `H` has a proper legal chart of pitch `p` with the same
  width and outer span.  A parent in one row is `singleRowPitch`; any other parent has a profile of
  at least two rows and is `propRibbonOuterRows_of_selIncl` with `ribbonSelIncl_final`.

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon
  SkewRestorationClock.Words

/-- **`prop:spanning`: the spanning case of the head inclusions, with no hypothesis left.** -/
theorem ribbonSelInclSpanning_final : RibbonSelInclSpanning :=
  ribbonSelInclSpanning_of_zeroCorner (ribbonZeroCornerIncl_of_splitIdsW ribbonSplitIdsW_final)

/-- **`prop:ribbon-outer`.** -/
theorem propRibbonOuter_final : PropRibbonOuter := by
  intro F χ p hχ hF hD H hH hS
  by_cases h1 : numRows F = 1
  · exact singleRowPitch F χ p hχ hF h1 H hH hS
  · have hFc : IsConnectedSkew F := by
      obtain ⟨t, ht⟩ := hF
      rw [ht]; exact isConnectedSkew_translate t (parentConnected hχ.1)
    obtain ⟨m, P, v, hFeq⟩ := hFc.exists_profile
    have hm : numRows F = m + 1 := by rw [hFeq]; exact numRows_translate_cells P v
    obtain ⟨r, rfl⟩ : ∃ r, m = r + 1 := ⟨m - 1, by omega⟩
    exact propRibbonOuterRows_of_selIncl ribbonSelIncl_final F χ p hχ hF hD ⟨r, P, v, hFeq⟩ H hH hS

end SkewRestorationClock.Domino
