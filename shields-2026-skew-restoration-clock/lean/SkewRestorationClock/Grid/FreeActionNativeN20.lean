/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Grid.FreeActionNativeAll
import SkewRestorationClock.Grid.FreeActionNativeClosed
import SkewRestorationClock.Grid.FreeActionCellN20
import SkewRestorationClock.Compensation.Comp2HeadDev
import SkewRestorationClock.Cell.Pair20MateGram

/-!
# `lem:free-action`, second sentence, at the `N = 20` pair: the instance of `lem_free_action_native_all`

Formalizes `shields-2026-skew-restoration-clock.tex`, «Compensated inputs and the last column»
(`lem:free-action`, `a = t = 1`).

`n20_free_native` is `lem_free_action_native_all` for the chart source `pairMark' ∘ srcOuter`
(`p = 3`, `w = 2`, `M = 6`, span `20`), the mate `pairMate`, its positive component `[6, 11]`
(`B - A = 5 = p + w`) and the free head `1`.  Every hypothesis is a theorem: the Schur functions
agree, the chart, the induction hypothesis and the windows of the mark (as in `n20_free_action_cell`),
the cuts of the board at `3` and `6` (`pairMate_cut3`, `pairG_cut6`) and the vanishing of the
row-deleted deviation (`pairMate_headDev_one`).  It is the non-vacuity witness of the chain
`FreeHeadAction` to `FreeNative`.

`n20_free_native_closed` is `lem_free_action_native_closed` at the same pair: `a < M` and the cuts are derived, and
the only input beyond the first sentence is `pairMate_headDev_one`.

Sorry-free.
-/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows
  SkewRestorationClock.Ribbon SkewRestorationClock.Words SkewRestorationClock.Strip
  SkewRestorationClock.Probes SkewRestorationClock.Cell PowerSeries Matrix

theorem n20_free_native :
    (WindowsAgree 3 pairChart.ω.E pairMate.cells ∧ FreeNative pairMate pairChart.ω 3 6 1) ∨
      (WindowsAgree 3 pairChart.ω.rotate.E pairMate.cells ∧
        FreeNative pairMate pairChart.ω.rotate 3 6 1) :=
  lem_free_action_native_all (r := 8) (p := 3) (w := 2) (M := 6) (a := 1) (P₁ := pairSrc)
    (P₂ := pairMate) pairSchur pairChart_proper pairChart_chartOf pairChart_facts.1
    pairChart_facts.2.1 pairChart_facts.2.2 (A := 6) (B := 11) pairMate_comp1 (by norm_num)
    (Or.inl rfl) pair_hIH (Or.inl pair_hKwin) pairMate_head1_free (by norm_num)
    (by simpa using pairMate_cut3) (by simpa using pairG_cut6) pairMate_headDev_one

theorem n20_free_native_closed :
    (WindowsAgree 3 pairChart.ω.E pairMate.cells ∧ FreeNative pairMate pairChart.ω 3 6 1) ∨
      (WindowsAgree 3 pairChart.ω.rotate.E pairMate.cells ∧
        FreeNative pairMate pairChart.ω.rotate 3 6 1) :=
  lem_free_action_native_closed (r := 8) (p := 3) (w := 2) (M := 6) (a := 1) (P₁ := pairSrc)
    (P₂ := pairMate) pairSchur pairChart_proper pairChart_chartOf pairChart_facts.1
    pairChart_facts.2.1 pairChart_facts.2.2 (A := 6) (B := 11) pairMate_comp1 (by norm_num)
    (Or.inl rfl) pair_hIH (Or.inl pair_hKwin) pairMate_head1_free pairMate_headDev_one

end SkewRestorationClock.Grid
