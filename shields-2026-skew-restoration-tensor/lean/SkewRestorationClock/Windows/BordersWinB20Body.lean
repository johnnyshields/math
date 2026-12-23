/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Windows/BordersWinB20Body.lean (spanning ribbon head inclusions (prop:spanning chain))
import SkewRestorationClock.Windows.BordersWinB20

/-!
# `NonribbonHeadLayout` at the `N = 20` pair with a cell

`b20_body`: at the source chart `(b20OuterP, pairMark)` of the pair, `F = pairMark ∘ b20OuterP`,
`H = b20Mate.cells`, the hypotheses of the body of `NonribbonHeadLayout` hold (proper legal chart of
pitch `3`, nonribbon outer, connected `H`, equal `cellSchur`) and the conclusion is
`HeadLayoutG H 3 χ.ω.width (span χ.D)`.  The induction hypothesis `∀ m < n, ThmPitchAt m` and
`F.card = n` of `NonribbonHeadLayout` are not used (`nonribbonHeadLayout_iff_body`: it quantifies
over them, and the body does not depend on them).

Sorry-free.
-/

namespace SkewRestorationClock.Windows

open SkewGluing SkewRestorationClock.Ribbon SkewRestorationClock.Words SkewRestorationClock.Strip
  SkewRestorationClock.Cell

theorem b20_body : ∃ (F : Diagram) (χ : Chart), IsProperLegalOfPitch χ 3 ∧ χ.IsChartOf F ∧
    ¬ IsRibbon χ.D ∧ IsConnectedSkew b20Mate.cells ∧ cellSchur b20Mate.cells = cellSchur F ∧
    HeadLayoutG b20Mate.cells 3 χ.ω.width (span χ.D) :=
  pairBody b20Partner b20Mate pairMark_legal pairMark_period b20OuterP_connected
    (by decide +kernel) (by decide +kernel) (notRibbon_of_exists _ (by decide +kernel))
    b20Partner_hv b20Schur.symm
    (by rw [pairMark_width, b20OuterP_span]; exact b20_headLayout)

end SkewRestorationClock.Windows
