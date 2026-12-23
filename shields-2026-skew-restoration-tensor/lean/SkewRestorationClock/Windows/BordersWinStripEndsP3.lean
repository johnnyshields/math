/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Windows/BordersWinStripEndsP3.lean (spanning ribbon head inclusions (prop:spanning chain))
import SkewRestorationClock.Windows.BordersWinStripEndsComposite
import SkewRestorationClock.Strip.WordsPairP3Setting

/-!
# `lem:windows` at the `Setting` of the `p = 3`, `w = 1`, span `22` pair

Formalizes `shields-2026-skew-restoration-clock.tex`, «Whole components and the two end windows»
(`lem:windows`): "Their first and last `p`-diagonal windows agree in order with those of `H`."

`p3_stripEnds_lh`, `p3_sourceEnds_lh`, `p3_chainSource_lh`: the ends of the source below `p = 3`
have the strip shape for every `Setting 3 1 4 f p3Src p3Mate`, by `stripEnds_of_largeHeights`.
`p3_windows`: with `p3_parentCuts`, `WindowsAgree 3 (S.cellOf k) p3Mate.cells` for every `k ≤ r`.

Sorry-free.
-/

namespace SkewRestorationClock.Windows

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Strip

theorem p3_stripEnds_lh {f : Lambda} (S : Setting 3 1 4 f p3Src p3Mate) {R : Diagram}
    (hR : IsConnectedSkew R) : S.StripEnds (markP3W1.compose R) := by
  obtain ⟨v, hv⟩ := p3Src_hv
  exact S.stripEnds_of_largeHeights markP3W1_legal markP3W1_period (by norm_num)
    outers_connected.2.2.1 hR (eq_translate_symm hv) (t := 1)
    (by rw [p3Src_span, markP3W1_width]; exact p3w1_src_largeHeights) le_rfl
    (by rw [markP3W1_width])

theorem p3_sourceEnds_lh {f : Lambda} (S : Setting 3 1 4 f p3Src p3Mate) : S.SourceEnds :=
  S.sourceEnds_of_strips (p3_stripEnds_lh S outers_connected.2.2.1)

theorem p3_chainSource_lh {f : Lambda} (S : Setting 3 1 4 f p3Src p3Mate) : S.ChainSource :=
  S.chainSource_of_ends (by norm_num) (p3_sourceEnds_lh S)

/-- `lem:windows`, second clause, at the `Setting` of the `p = 3` pair. -/
theorem p3_windows :
    ∃ S : Setting 3 1 4 (compProfile p3Mate_comp).schur p3Src p3Mate,
      ∀ k ≤ S.O₂.r, WindowsAgree 3 (S.cellOf k) p3Mate.cells := by
  obtain ⟨S, h1, -⟩ := p3_setting
  exact ⟨S, S.windows_of_ends (p3_parentCuts S h1) (p3_sourceEnds_lh S)⟩

end SkewRestorationClock.Windows
