/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Windows.BordersWinClosing
import SkewRestorationClock.Domino.MateLargeComponent
import SkewRestorationClock.Windows.BordersWinIH

/-!
# `lem:windows` for a chart source: the thin pair `(rowFive, thinOuter)`

The second instance of `lem_windows_chart_source`: the chart `(thinOuter, rowFive)` of pitch `4`
and width `1` over the nonribbon outer `(2, 2, 2, 1)/(1)` of span `5`, with the composite
`thinParentProfile` (rows `5, 13, 17`, columns `4, 8, 16`, span `21`) as its own mate.  Its
only large positive component is `[8, 13]`, of span `5 = p + w`, so the induction hypothesis is
a statement about components of span above `p + w` and holds because there are none.  The
component exists (`thinParent_large_exists`), so the conclusion is not vacuous.  The heads `2, 3` of
that cell component are `CoveredHeadAtP` (`thin_coveredHeadAtP_one`, the `l = 1` case, with the
support inclusion of the component checked by `decide`).

Sorry-free.
-/

namespace SkewRestorationClock.Windows

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon
  SkewRestorationClock.Words SkewRestorationClock.Strip SkewRestorationClock.Cell
  SkewRestorationClock SkewRestorationClock.Grid

theorem thinParent_rows : profRows thinParentProfile = {5, 13, 17} := by decide +kernel

theorem thinParent_cols : profCols thinParentProfile = {4, 8, 16} := by decide +kernel

/-- The positive component `[8, 13]` of `thinParentProfile` is large for `p = 4`. -/
theorem thinParent_large_exists :
    IsPosComp (profRows thinParentProfile, profCols thinParentProfile) 8 13 ∧ 4 ≤ 13 - 8 := by
  refine ⟨?_, by norm_num⟩
  rw [thinParent_rows, thinParent_cols, Cell.isPosComp_iff_bdd]
  decide +kernel

set_option synthInstance.maxHeartbeats 200000 in
set_option synthInstance.maxSize 1000 in
/-- The only positive component of `thinParentProfile` of span at least `4` is `[8, 13]`. -/
theorem thinParent_large (A B : ℕ) (h : IsPosComp (profRows thinParentProfile,
    profCols thinParentProfile) A B) (hl : 4 ≤ B - A) : A = 8 ∧ B = 13 := by
  have hb := rows_lt_span thinParentProfile (posComp_b h).1
  rw [thinParent_span] at hb
  rw [thinParent_rows, thinParent_cols, Cell.isPosComp_iff_bdd] at h
  have key : ∀ a < 22, ∀ b < 22, (a < b ∧ hAt (({5, 13, 17} : Finset ℕ),
      ({4, 8, 16} : Finset ℕ)) a = 0 ∧
      (∀ j < b, a ≤ j → 0 < hAt (({5, 13, 17} : Finset ℕ), ({4, 8, 16} : Finset ℕ)) (j + 1)) ∧
      hAt (({5, 13, 17} : Finset ℕ), ({4, 8, 16} : Finset ℕ)) (b + 1) = 0) → 4 ≤ b - a →
      a = 8 ∧ b = 13 := by
    decide +kernel
  exact key A (by omega) B (by omega) h hl

/-- **`lem:windows` at the thin pair, all large primes at once**, every hypothesis discharged. -/
theorem thin_lem_windows :
    ∃ K : Diagram, IsConnectedSkew K ∧ span K = 4 + 1 ∧
      ∀ (A B : ℕ) (h0 : IsPosComp (profRows thinParentProfile, profCols thinParentProfile) A B),
        4 ≤ B - A →
        ∃ S : Setting 4 1 (B - A) (compProfile h0).schur thinParentProfile thinParentProfile,
          (∀ k ≤ S.O₂.r, OpensOnGridClosesAtPhase 4 1 thinParentProfile.cells (S.placedCell k)) ∧
          (∀ k ≤ S.O₂.r, WindowsAgree 4 (S.cellOf k) thinParentProfile.cells) ∧
          ∀ k, 1 ≤ k → k ≤ S.O₂.r →
            (span (S.cellOf k) = 4 + 1 → ∃ u, S.cellOf k = translate u K) ∧
            ∀ χ' : Chart, χ'.IsProperLegal → χ'.period = 4 → χ'.ω.width = 1 →
              χ'.IsChartOf (S.cellOf k) → ∃ u, χ'.ω.E = translate u K := by
  have hχ : IsProperLegalOfPitch (Chart.mk thinOuter rowFive) 4 :=
    ⟨⟨thinOuter_connected, by decide +kernel, by decide +kernel, rowFive_legal⟩, rowFive_period⟩
  have hF : thinParentProfile.cells = translate (0, 12) (Chart.mk thinOuter rowFive).parent :=
    Windows.eq_translate_symm thinParent_eq
  refine lem_windows_chart_source (P₁ := thinParentProfile) (P₂ := thinParentProfile) rfl
    (χ := Chart.mk thinOuter rowFive) hχ.1 ⟨_, hF⟩ rowFive_period (by decide +kernel)
    (by norm_num) (by norm_num)
    (by norm_num) thinOuter_span ?_
  intro A B h0 hl S k hk1 hk2 hsp
  obtain ⟨rfl, rfl⟩ := thinParent_large A B h0 hl
  obtain ⟨i, rfl⟩ : ∃ i, k = i + 1 := ⟨k - 1, by omega⟩
  have hi : i < S.O₂.r := by omega
  have hc := S.O₂.flags.comp i hi
  have he := S.O₂.e_eq i hi
  have hsc : span (S.cellOf (i + 1)) = 13 - 8 := by
    have hcell : S.cellOf (i + 1) = (compProfile hc).cells := by
      simp only [Setting.cellOf, hi, dite_true]
    rw [hcell, Prof.span_cells]
    have h1 := span_compProfile hc
    unfold Prof.span at h1
    omega
  omega

set_option maxRecDepth 100000 in
/-- The cell component `[8, 13]` of `thinParentProfile` satisfies the admission support
inclusion. -/
theorem thinParent_cell_terminal :
    Cell.TerminalInInitial 4 1 (compProfile thinParent_large_exists.1).cells := by
  unfold Cell.TerminalInInitial
  decide +kernel

/-- **`coveredHeadAtP_of_chart_one` at the thin pair**, every hypothesis discharged: the heads
`2, 3` of the cell component `[8, 13]` are `CoveredHeadAtP`. -/
theorem thin_coveredHeadAtP_one :
    ∃ a : ℕ, 8 = a * 4 ∧ ∀ j, a ≤ j → j ≤ a + 1 →
      CoveredHeadAtP thinParentProfile.cells.card rowFive.E thinParentProfile.cells 4 1 j := by
  have hχ : IsProperLegalOfPitch (Chart.mk thinOuter rowFive) 4 :=
    ⟨⟨thinOuter_connected, by decide +kernel, by decide +kernel, rowFive_legal⟩, rowFive_period⟩
  have hF : thinParentProfile.cells = translate (0, 12) (Chart.mk thinOuter rowFive).parent :=
    Windows.eq_translate_symm thinParent_eq
  exact coveredHeadAtP_of_chart_one (P₁ := thinParentProfile) (P₂ := thinParentProfile) rfl hχ hF
    (by decide +kernel) thinParent_large_exists.1 (by norm_num) (by norm_num)
    thinParent_cell_terminal

end SkewRestorationClock.Windows
