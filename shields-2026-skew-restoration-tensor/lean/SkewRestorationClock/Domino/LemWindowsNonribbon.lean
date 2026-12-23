/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/LemWindowsNonribbon.lean (full module, needed by a sibling lane in addition to `freeHeadIsNative_twoMark`)
import SkewRestorationClock.Domino.RibbonInterior
import SkewRestorationClock.Windows.BordersWinClosing

/-!
# `lem:windows` for the source of a chart with a nonribbon outer, with no component hypothesis

Formalizes `shields-2026-skew-restoration-clock.tex`, «Whole components and the two end windows»
(`lem:windows`, tex l. 235-236 and l. 521-541): "Assume there is a large component."

`lem_windows_of_nonribbon_chart`: for the source `P₁` of a proper legal chart `χ` of pitch `p`
whose outer is not a ribbon and every Schur mate `P₂` (same number of rows), the three clauses of
`lem_windows_chart_source` hold for a large positive component `[A, B]` of the mate.  The component
is produced, not assumed: `chart_mate_posComp_of_not_ribbon` (a child of the source corner is a
positive component of every mate) with `¬ IsRibbon χ.D` giving a component of the interior of the
outer (`interior_nonempty_of_not_ribbon`).  The remaining hypothesis `hIH` is the induction
hypothesis of the paper for the matched components, stated for every positive component of span at
least `p` of the mate.

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open SkewGluing SkewRestorationClock SkewRestorationClock.Operators SkewRestorationClock.Ribbon
  SkewRestorationClock.Windows SkewRestorationClock.Grid

/-- **`lem:windows` for a chart source with a nonribbon outer and any Schur mate.**  The mate has a
large positive component, and the conclusion of `lem_windows_chart_source` holds for all of them. -/
theorem lem_windows_of_nonribbon_chart {r₁ r₂ p w : ℕ} {P₁ : Profile (r₁ + 1)}
    {P₂ : Profile (r₂ + 1)} (hS : P₁.schur = P₂.schur) {χ : Chart} (hχ : χ.IsProperLegal)
    (hch : χ.IsChartOf P₁.cells) (hper : χ.period = p) (hwid : χ.ω.width = w)
    (hD : ¬ IsRibbon χ.D)
    (hIH : ∀ (A B : ℕ) (h0 : IsPosComp (profRows P₂, profCols P₂) A B), p ≤ B - A →
      ∀ (S : Setting p w (B - A) (compProfile h0).schur P₁ P₂) (k : ℕ), 1 ≤ k →
      k ≤ S.O₂.r → p + w < span (S.cellOf k) →
      ∃ χ' : Chart, χ'.IsProperLegal ∧ χ'.period = p ∧ χ'.ω.width = w ∧
        χ'.IsChartOf (S.cellOf k)) :
    (∃ (A B : ℕ) (_ : IsPosComp (profRows P₂, profCols P₂) A B), p ≤ B - A) ∧
    ∃ K : Diagram, IsConnectedSkew K ∧ span K = p + w ∧
      ∀ (A B : ℕ) (h0 : IsPosComp (profRows P₂, profCols P₂) A B), p ≤ B - A →
        ∃ S : Setting p w (B - A) (compProfile h0).schur P₁ P₂,
          (∀ k ≤ S.O₂.r, OpensOnGridClosesAtPhase p w P₂.cells (S.placedCell k)) ∧
          (∀ k ≤ S.O₂.r, WindowsAgree p (S.cellOf k) P₂.cells) ∧
          ∀ k, 1 ≤ k → k ≤ S.O₂.r →
            (span (S.cellOf k) = p + w → ∃ u, S.cellOf k = translate u K) ∧
            ∀ χ' : Chart, χ'.IsProperLegal → χ'.period = p → χ'.ω.width = w →
              χ'.IsChartOf (S.cellOf k) → ∃ u, χ'.ω.E = translate u K := by
  have hχp : IsProperLegalOfPitch χ p := ⟨hχ, hper⟩
  obtain ⟨u, hu⟩ := hch
  have hrows : r₁ = r₂ := by
    have h1 := numRows_translate_cells P₁ 0
    have h2 := numRows_translate_cells P₂ 0
    rw [translate_zero] at h1 h2
    have := numRows_eq_of_cellSchur_eq P₁.isConnectedSkew_cells P₂.isConnectedSkew_cells
      (by rw [cellSchur_cells, cellSchur_cells]; exact hS)
    omega
  subst hrows
  obtain ⟨A, B, h0, -, -, -, -, hlarge⟩ := chart_mate_posComp_of_not_ribbon hχp hu hS hD
  obtain ⟨-, -, hM, hp, hw⟩ := hχp.span_data ⟨u, hu⟩
  rw [hwid] at hw
  exact ⟨⟨A, B, h0, hlarge⟩,
    lem_windows_chart_source hS hχ ⟨u, hu⟩ hper hwid hp hM hw rfl hIH⟩

end SkewRestorationClock.Domino
