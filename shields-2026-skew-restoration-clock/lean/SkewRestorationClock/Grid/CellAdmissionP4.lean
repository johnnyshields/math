/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Grid.NonribbonPrivateInduction
import SkewRestorationClock.Probes.P4Setting
import SkewRestorationClock.Probes.LayoutTInstance

/-!
# `prop:admission` for the cells of the mate at the `p = 4`, `w = 1` pair

Formalizes `shields-2026-skew-restoration-clock.tex`, «Admitting a mark on a single copy»
(`prop:admission`) at the mate `p4Mate`: its only large component is `[4, 9]`, of span `p + w = 5`, so every
large component is a cell (`p4_all_cells`), and every occurrence cell is a translate of the inner of the mark
`p4Mark'` (`p4_cells_admit`).  This is the instance of the hypothesis `CellOnlyAdmission` at the chart source
`p4Mark' ∘ p4OuterS`.

Sorry-free.
-/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows
  SkewRestorationClock.Ribbon SkewRestorationClock.Words SkewRestorationClock.Strip
  SkewRestorationClock.Probes SkewRestorationClock.Cell

/-- Every large component of `p4Mate` has span `p + w`. -/
theorem p4_all_cells : ∀ (A B : ℕ) (_ : IsPosComp (profRows p4Mate, profCols p4Mate) A B),
    4 ≤ B - A → B - A = 4 + 1 := by
  intro A B h0 hl
  obtain ⟨rfl, rfl⟩ := p4_classify h0 hl
  rfl

theorem p4Mark'_compose_cellD : p4Mark'.compose cellD = p4Mark'.E := by
  decide +kernel

/-- **`prop:admission` at the pair**: every occurrence cell of the mate admits a legal mark of pitch `4`,
width `1`. -/
theorem p4_cells_admit : ∀ (A B : ℕ) (h0 : IsPosComp (profRows p4Mate, profCols p4Mate) A B),
    4 ≤ B - A → ∀ (S : Setting 4 1 (B - A) (compProfile h0).schur p4Src p4Mate) (k : ℕ),
      1 ≤ k → k ≤ S.O₂.r → AdmitsLegalMark 4 1 (S.cellOf k) := by
  intro A B h0 hl S k hk1 hk2
  obtain ⟨rfl, rfl⟩ := p4_classify h0 hl
  have hr0 : 0 < S.O₂.r := S.O₂.r_pos
  have ha : S.O₂.a (0 + 1) = 4 := by
    have hc := S.O₂.flags.comp 0 hr0
    rw [S.O₂.e_eq 0 hr0] at hc
    exact p4Mate_span5 _ hc
  obtain ⟨hr, h1⟩ := p4_setting_facts S ⟨0, hr0, ha⟩
  obtain rfl : k = 1 := by omega
  obtain ⟨v, hv⟩ := p4_chart S hr h1 0 (by omega)
  refine ⟨p4Mark', p4Mark'_legal, p4Mark'_period, p4Mark'_width, -v, ?_⟩
  rw [p4Mark'_compose_cellD] at hv
  exact eq_translate_symm hv

end SkewRestorationClock.Grid
