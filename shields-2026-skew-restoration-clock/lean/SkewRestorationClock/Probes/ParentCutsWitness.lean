/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Probes.ParentCutsGeneric
import SkewRestorationClock.Probes.W0Setting

/-!
# `parentCuts_of_source_heights` at the width-zero pair

Formalizes `shields-2026-skew-restoration-clock.tex`, «Whole components and the two end windows» (`lem:windows`).

At the source `w0Mark ∘ srcP4` of the width-zero pair (heights `1,1,1,1,2,2,1,1`) the first and last outer diagonals
have height one, so every `Setting` of the pair has `ParentCuts` (`w0_parentCuts`), without any use of the mate's flags.

Sorry-free.
-/

namespace SkewRestorationClock.Probes

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators SkewRestorationClock.Strip
  SkewRestorationClock.Windows SkewRestorationClock.Ribbon SkewRestorationClock.Domino
  SkewRestorationClock.Grid PowerSeries

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
theorem w0S_heights : heightB w0S 1 = 1 ∧ heightB w0S 6 = 1 := by decide +kernel

section Abstract

variable {n₁ n₂ : ℕ} {P₁ : Profile n₁} {P₂ : Profile n₂}
  (h₁ : cellProfile w0S = ⟨n₁, P₁⟩) (h₂ : cellProfile w0B = ⟨n₂, P₂⟩)

include h₁ h₂ in
/-- **`ParentCuts` of every `Setting` of the width-zero pair.** -/
theorem w0_parentCuts {f : Lambda} (S : Windows.Setting 2 0 (4 - 2) f P₁ P₂) : S.ParentCuts := by
  have e1 := w0_n1 h₁
  have e2 := w0_n2 h₂
  subst e1 e2
  have hs1 := w0_span1 h₁
  have hH : ∀ k, k < 8 → heightB P₁.cells k = heightB w0S k := by
    intro k hk
    obtain ⟨v, hv⟩ := w0_hv1 h₁
    rw [hv, heightB_translate P₁.isConnectedSkew_cells v (by
      have hc : span P₁.cells = Prof.span P₁ := Prof.span_cells
      omega)]
  exact parentCuts_of_source_heights S (by norm_num) (by norm_num)
    (by rw [hH 1 (by omega)]; exact w0S_heights.1)
    (by rw [hs1, hH 6 (by omega)]; exact w0S_heights.2)

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
theorem w0Chart_data : IsConnectedSkew srcP4 ∧ 2 ≤ srcP4.card ∧ 2 ≤ w0Mark.E.card := by
  decide +kernel

/-- The chart of the source of the width-zero pair. -/
def w0Chart : Chart := ⟨srcP4, w0Mark⟩

include h₁ h₂ in
/-- **`lem:windows`, second clause, at every `Setting` of the width-zero pair**, through `windows_of_chart_source`. -/
theorem w0_windows {f : Lambda} (S : Windows.Setting 2 0 (4 - 2) f P₁ P₂) :
    ∀ k ≤ S.O₂.r, WindowsAgree 2 (S.cellOf k) P₂.cells := by
  have e1 := w0_n1 h₁
  have e2 := w0_n2 h₂
  subst e1 e2
  obtain ⟨v, hv⟩ := w0_hv1 h₁
  have hs1 := w0_span1 h₁
  have hchart : w0Chart.IsChartOf P₁.cells := ⟨-v, by
    show P₁.cells = translate (-v) (w0Mark.compose srcP4)
    have hv' : w0Mark.compose srcP4 = translate v P₁.cells := hv
    rw [hv', translate_translate]; simp [translate_zero]⟩
  have hpr : w0Chart.IsProperLegal := ⟨w0Chart_data.1, w0Chart_data.2.1, w0Chart_data.2.2, w0Mark_legal⟩
  exact windows_of_chart_source (M := 4) (t := 1) S hpr hchart w0Mark_period w0Mark_width (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (by rw [Prof.span_cells]; exact hs1)
    (by rw [hs1]; exact largeHeights_of_key w0_largeKey) (by norm_num) (by simp [w0Chart, w0Mark_width])

end Abstract

end SkewRestorationClock.Probes
