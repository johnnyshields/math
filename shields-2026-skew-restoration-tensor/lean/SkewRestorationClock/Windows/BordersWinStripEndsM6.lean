/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Windows/BordersWinStripEndsM6.lean (spanning ribbon head inclusions (prop:spanning chain))
import SkewRestorationClock.Windows.BordersWinStripEndsComposite
import SkewRestorationClock.Strip.WordsPairP4M6Setting

/-!
# `StripEnds` at the `Setting` of the `p = 4`, `w = 1`, span `25` pair

Formalizes `shields-2026-skew-restoration-clock.tex`, «Whole components and the two end windows»
(`lem:windows`): "Every such source product is `U_E U_{E^*}` to this order by the extreme windows
of the composition."

`m6_stripEnds_lh`: every `Setting 4 1 5 f m6Src m6Mate` has `StripEnds` over `markP4W1 ∘ m6MateOuter`
and over `markP4W1 ∘ m6SrcOuter`, hence `SourceEnds` (`sourceEnds_of_strips`) and, with
`chainSource_of_ends`, `ChainSource`.

Sorry-free.
-/

namespace SkewRestorationClock.Windows

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Strip

theorem m6_stripEnds_lh {f : Lambda} (S : Setting 4 1 5 f m6Src m6Mate) {R : Diagram}
    (hR : IsConnectedSkew R) : S.StripEnds (markP4W1.compose R) := by
  obtain ⟨v, hv⟩ := m6Src_hv
  exact S.stripEnds_of_largeHeights markP4W1_legal markP4W1_period (by norm_num)
    (m6_outers.1) hR (eq_translate_symm hv) (t := 1)
    (by rw [m6Src_span, markP4W1_width]; exact m6_largeHeights_src) le_rfl
    (by rw [markP4W1_width])

theorem m6_sourceEnds_lh {f : Lambda} (S : Setting 4 1 5 f m6Src m6Mate) : S.SourceEnds :=
  S.sourceEnds_of_strips (m6_stripEnds_lh S m6_outers.1)

theorem m6_chainSource_lh {f : Lambda} (S : Setting 4 1 5 f m6Src m6Mate) : S.ChainSource :=
  S.chainSource_of_ends (by have := S.hs; omega) (m6_sourceEnds_lh S)

end SkewRestorationClock.Windows
