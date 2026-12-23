/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Strip/WordsPairP4Flip.lean (spanning ribbon head inclusions (prop:spanning chain))
import SkewRestorationClock.Strip.WordsPairChainSource

/-!
# The `N = 17` pair with the roles exchanged: `Setting` and `ChainSource`

Formalizes `shields-2026-skew-restoration-clock.tex`, «Whole components and the two end windows»
(`lem:windows`).

`Cell.p4_setting` takes the source `p4Src` and the mate `p4Mate`.  Here the source is `p4Mate`
(the composite `p4Mark' ∘ p4OuterM`) and the mate is `p4Src`: `p4Flip_setting` is a
`Windows.Setting 4 1 5` for the prime of the component `[8, 13]` of `p4Src`; `hsrc` is
`hsrc_of_largeHeights` for the composite `p4Mark' ∘ p4OuterM`.  `p4Flip_chainSource` is
`ChainSource` for every such `Setting` (`stripEnds_of_largeHeights`, `chainSource_of_ends`).

Sorry-free.
-/

namespace SkewRestorationClock.Strip

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators
  SkewRestorationClock.Ribbon SkewRestorationClock.Windows SkewRestorationClock.Grid
  SkewRestorationClock.Cell

/-- Every occurrence of span `5` of `p4Mate` satisfies the divisibility of a `Setting` for
`p = 4`, `w = 1` (from `LargeHeights`; no `GridBase`). -/
theorem p4Mate_hsrc (O : ProfileOcc p4Mate (compProfile p4Src_comp).schur 5) :
    ∀ j, j ≤ O.r → ((4 : ℕ) : ℤ) ∣ ((O.e j : ℤ) - O.a j - 1) :=
  hsrc_of_largeHeights (w := 1) (M := 4) (A := p4OuterM) p4Mark'_legal p4Mark'_period
    p4Mark'_width (by norm_num) p4OuterM_connected (by decide +kernel)
    ⟨0, by rw [translate_zero]; exact p4Mate_cells.symm⟩
    (by rw [p4Mate_span]; exact p4Mate_largeHeights) (by norm_num) (by norm_num) O

/-- **The `Setting` of the pair with the roles exchanged**: source `p4Mate`, mate `p4Src`, prime the
Schur function of the component `[8, 13]` of `p4Src`. -/
theorem p4Flip_setting :
    ∃ S : Windows.Setting 4 1 5 (compProfile p4Src_comp).schur p4Mate p4Src,
      (∃ i, i < S.O₂.r ∧ S.O₂.a (i + 1) = 8) ∧
      ∀ A', IsPosComp (profRows p4Src, profCols p4Src) A' (A' + 5) →
        bd toep (window (profRows p4Src) A' (A' + 5 + 1))
          (window (profCols p4Src) A' (A' + 5 + 1)) = (compProfile p4Src_comp).schur →
        ∃ i, i < S.O₂.r ∧ S.O₂.a (i + 1) = A' :=
  Grid.setting_of_component (by norm_num) p4Schur.symm
    (properDet_eq_of_schur_eq p4Schur.symm p4_xi_zero.symm) p4Src_comp (by norm_num)
    (by norm_num) p4Mate_hsrc

/-- `ChainSource` for every `Setting 4 1 5 f p4Mate p4Src`. -/
theorem p4Flip_chainSource {f : Lambda} (S : Windows.Setting 4 1 5 f p4Mate p4Src) :
    S.ChainSource := by
  have hst := S.stripEnds_of_largeHeights p4Mark'_legal p4Mark'_period (by norm_num)
    (A := p4OuterM) (v := 0) p4OuterM_connected row1_connected
    (by rw [translate_zero]; exact p4Mate_cells) (t := 1)
    (by rw [p4Mate_span, p4Mark'_width]; exact p4Mate_largeHeights) le_rfl
    (by rw [p4Mark'_width])
  exact S.chainSource_of_ends (by norm_num) (S.sourceEnds_of_strips hst)

end SkewRestorationClock.Strip
