/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Probes.ParentCutsRows
import SkewRestorationClock.Probes.ParentCutsWitness

/-!
# Non-vacuity of `windows_of_chart_source_rows`

Formalizes `shields-2026-skew-restoration-clock.tex`, «Whole components and the two end windows»
(`lem:windows`).

`w0_windows_rows` re-derives the second clause of `lem:windows` at every `Setting` of the width-zero
pair from `windows_of_chart_source_rows`: no `LargeHeights` input, and profiles of arbitrary
indices.

Sorry-free.
-/

namespace SkewRestorationClock.Probes

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators SkewRestorationClock.Strip
  SkewRestorationClock.Windows SkewRestorationClock.Ribbon SkewRestorationClock.Domino
  SkewRestorationClock.Grid PowerSeries

section Abstract

variable {n₁ n₂ : ℕ} {P₁ : Profile n₁} {P₂ : Profile n₂}
  (h₁ : cellProfile w0S = ⟨n₁, P₁⟩)

include h₁ in
/-- **`lem:windows`, second clause, at every `Setting` of the width-zero pair.** -/
theorem w0_windows_rows {f : Lambda} (S : Windows.Setting 2 0 (4 - 2) f P₁ P₂) :
    ∀ k ≤ S.O₂.r, WindowsAgree 2 (S.cellOf k) P₂.cells := by
  have e1 := w0_n1 h₁
  obtain ⟨v, hv⟩ := w0_hv1 h₁
  have hs1 := w0_span1 h₁
  have hchart : w0Chart.IsChartOf P₁.cells := ⟨-v, by
    change P₁.cells = translate (-v) (w0Mark.compose srcP4)
    have hv' : w0Mark.compose srcP4 = translate v P₁.cells := hv
    rw [hv', translate_translate]; simp [translate_zero]⟩
  have hpr : w0Chart.IsProperLegal :=
    ⟨w0Chart_data.1, w0Chart_data.2.1, w0Chart_data.2.2, w0Mark_legal⟩
  exact windows_of_chart_source_rows (M := 4) (t := 1) S hpr hchart w0Mark_period
    w0Mark_width (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by rw [Prof.span_cells]; exact hs1) (by norm_num) (by simp [w0Chart, w0Mark_width])

end Abstract

end SkewRestorationClock.Probes
