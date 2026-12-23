/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Grid.PrivateReturnChartSource
import SkewRestorationClock.Grid.ChartSourceWitnessCuts

/-!
# `lem:private-return` at `w + 1 = p`: the `N = 20` pair and the pair with `t = 2`

Formalizes `shields-2026-skew-restoration-clock.tex`, «Calibration on the pitch grid»
(`lem:private-return`) at the chart sources of the `N = 20` pair and of the pair `t2Src`, `t2Mate`
(`p = 3`, `w = 2`): the private interval is empty, so the conclusion is `PrivateReturnFinalW`
(`privateReturnFinalW_chart_source_wp1`).

Sorry-free.
-/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows
  SkewRestorationClock.Ribbon SkewRestorationClock.Words SkewRestorationClock.Strip
  SkewRestorationClock.Probes SkewRestorationClock.Cell PowerSeries

theorem n20_privateReturnFinalW :
    ∃ (t : ℕ) (LT : Matrix (Fin (Prof.span pairMate + 1)) (Fin (Prof.span pairMate + 1)) LambdaField)
      (R R' : LambdaField⟦X⟧), 1 ≤ t ∧ (∀ a l, LargeComp pairMate 3 2 a l → l ≤ t) ∧
      GriddedBelow 3 (t * 3 + 1) R ∧ GriddedBelow 3 (t * 3 + 1) R' ∧
      PrivateReturnFinalW pairMate pairMark'.E LT R R' 3 2 6 (LargeComp pairMate 3 2) :=
  privateReturnFinalW_chart_source_wp1 (r := 8) (p := 3) (w := 2) (M := 6) (P₁ := pairSrc)
    (P₂ := pairMate) pairSchur pairChart_proper pairChart_chartOf pairChart_facts.1
    pairChart_facts.2.1 pairChart_facts.2.2 ⟨6, 11, pairMate_comp1, by norm_num⟩ pair_hIH
    pairMark'_legal pairMark'_period pairMark'_span_E pair_hKwin rfl

theorem t2_privateReturnFinalW :
    ∃ (t : ℕ) (LT : Matrix (Fin (Prof.span t2Mate + 1)) (Fin (Prof.span t2Mate + 1)) LambdaField)
      (R R' : LambdaField⟦X⟧), 1 ≤ t ∧ (∀ a l, LargeComp t2Mate 3 2 a l → l ≤ t) ∧
      GriddedBelow 3 (t * 3 + 1) R ∧ GriddedBelow 3 (t * 3 + 1) R' ∧
      PrivateReturnFinalW t2Mate pairMark.E LT R R' 3 2 5 (LargeComp t2Mate 3 2) :=
  privateReturnFinalW_chart_source_wp1 (r := 7) (p := 3) (w := 2) (M := 5) (P₁ := t2Src)
    (P₂ := t2Mate) t2Schur.symm t2Chart_proper t2Chart_chartOf t2Chart_facts.1 t2Chart_facts.2.1
    t2Chart_facts.2.2 ⟨3, 11, t2Mate_comp, by norm_num⟩ t2_hIH pairMark_legal pairMark_period
    pairMark_span_E t2_hKwin rfl

end SkewRestorationClock.Grid
