/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Grid.PrivateReturnChartSource
import SkewRestorationClock.Grid.UpperWitnessP4

/-!
# `lem:private-return` at the `p = 4`, `w = 1` pair from the calibration inputs

Formalizes `shields-2026-skew-restoration-clock.tex`, «Calibration on the pitch grid»
(`lem:private-return`) at the chart source `p4Mark' ∘ p4OuterS` and its mate `p4Mate` (`M = 4`, the single
large component `[4, 9]` at `a = 1`, `l = 1`).

Sorry-free.
-/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows
  SkewRestorationClock.Ribbon SkewRestorationClock.Words SkewRestorationClock.Strip
  SkewRestorationClock.Probes SkewRestorationClock.Cell PowerSeries

/-- **Every conclusion of `lem:private-return` at the `p = 4`, `w = 1` pair**, from `hIH` (proved at the pair),
a large component and the mark. -/
theorem p4_privateReturnFinal :
    ∃ (t : ℕ) (LT : Matrix (Fin (Prof.span p4Mate + 1)) (Fin (Prof.span p4Mate + 1)) LambdaField)
      (R R' : LambdaField⟦X⟧), 1 ≤ t ∧ (∀ a l, LargeComp p4Mate 4 1 a l → l ≤ t) ∧
      GriddedBelow 4 (t * 4 + 1) R ∧ GriddedBelow 4 (t * 4 + 1) R' ∧
      PrivateReturnFinal p4Mate p4Mark'.E LT R R' 4 1 4 (LargeComp p4Mate 4 1) := by
  obtain ⟨hχ, hper⟩ := p4Chart_properLegal
  obtain ⟨-, -, -, hspD, -⟩ := p4_outerS_data
  refine privateReturnFinal_chart_source (r := 10) (P₁ := p4Src) (P₂ := p4Mate) p4Schur hχ
    p4Chart_isChartOf hper p4Mark'_width hspD ⟨4, 9, p4Mate_comp, by norm_num⟩ p4_hIH
    p4Mark'_legal p4Mark'_period p4Mark'_span_E p4_hKwin (by norm_num) p4Chart_not_ribbon

end SkewRestorationClock.Grid
