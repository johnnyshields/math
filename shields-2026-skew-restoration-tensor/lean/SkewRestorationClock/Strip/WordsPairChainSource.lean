/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Strip/WordsPairChainSource.lean (spanning ribbon head inclusions (prop:spanning chain))
import SkewRestorationClock.Strip.WordsPairP4W2M6
import SkewRestorationClock.Strip.WordsPairP4Check
import SkewRestorationClock.Windows.BordersWinStripEndsComposite
import SkewRestorationClock.Windows.BordersWinSrc

/-!
# `ChainSource` at the `p = 4`, `w = 2` Settings and at the `N = 17` Setting

Formalizes `shields-2026-skew-restoration-clock.tex`, «Whole components and the two end windows»
(`lem:windows`).

`Setting.stripEnds_of_largeHeights` needs the source profile to be a translate of `ω ∘ A` with
`LargeHeights`: no strip formula and no non-vanishing of the signal.  It applies to the Settings
of the `(p, w) = (4, 2)` pairs of span `18` and `26` (`q4`, `n6`: `markP4W2`) and to the Setting of
the `N = 17` pair of `Cell.PairP4W1` (`p4Mark'`).  With `sourceEnds_of_strips` and
`chainSource_of_ends`: `ChainSource` for every such `Setting`.

Sorry-free.
-/

namespace SkewRestorationClock.Strip

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Windows SkewRestorationClock.Cell

theorem row1_connected : IsConnectedSkew (skewOf [1] []) := by decide +kernel

/-- `ChainSource` for every `Setting 4 2 6 f q4Src q4Mate`. -/
theorem q4_chainSource {f : Lambda} (S : Windows.Setting 4 2 6 f q4Src q4Mate) : S.ChainSource := by
  obtain ⟨v, hv⟩ := q4Src_hv
  have hst := S.stripEnds_of_largeHeights markP4W2_legal markP4W2_period (by norm_num)
    outers_connected.1 row1_connected (eq_translate_symm hv) (t := 1)
    (by rw [q4Src_span, markP4W2_width]; exact p4w2_src_largeHeights) le_rfl
    (by rw [markP4W2_width])
  exact S.chainSource_of_ends (by norm_num) (S.sourceEnds_of_strips hst)

/-- `ChainSource` for every `Setting 4 2 6 f n6Src n6Mate`. -/
theorem n6_chainSource {f : Lambda} (S : Windows.Setting 4 2 6 f n6Src n6Mate) : S.ChainSource := by
  obtain ⟨v, hv⟩ := n6Src_hv
  have hst := S.stripEnds_of_largeHeights markP4W2_legal markP4W2_period (by norm_num)
    (m6_outers.1) row1_connected (eq_translate_symm hv) (t := 1)
    (by rw [n6Src_span, markP4W2_width]; exact n6_largeHeights_src) le_rfl
    (by rw [markP4W2_width])
  exact S.chainSource_of_ends (by norm_num) (S.sourceEnds_of_strips hst)

/-- `ChainSource` for every `Setting 4 1 5 f p4Src p4Mate` (the `N = 17` pair). -/
theorem p4_chainSource {f : Lambda} (S : Windows.Setting 4 1 5 f p4Src p4Mate) :
    S.ChainSource := by
  have hst := S.stripEnds_of_largeHeights p4Mark'_legal p4Mark'_period (by norm_num)
    (A := p4OuterS) (v := 0) p4OuterS_connected
    row1_connected
    (by rw [translate_zero]; exact p4Src_cells) (t := 1)
    (by rw [p4Src_span, p4Mark'_width]; exact p4Src_largeHeights) le_rfl
    (by rw [p4Mark'_width])
  exact S.chainSource_of_ends (by norm_num) (S.sourceEnds_of_strips hst)

end SkewRestorationClock.Strip
