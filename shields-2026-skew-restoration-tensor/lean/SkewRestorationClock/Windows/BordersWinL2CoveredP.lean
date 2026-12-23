/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Windows/BordersWinL2CoveredP.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Windows.BordersWinL2Pitch
import SkewRestorationClock.Windows.BordersWinProperRestriction
import SkewRestorationClock.Windows.BordersWinSchur
import SkewRestorationClock.Grid.CoveredHeadRepair
import SkewRestorationClock.Cell.CompHeights

/-!
# `CoveredHeadAtP` at the `l = 2` pair

Formalizes `shields-2026-skew-restoration-clock.tex`, «Whole components and the two end windows»
(`lem:windows`, first paragraph): a large component of span `l p + w`, `l ≥ 2`, has a source
component of the same function with a proper chart of occupied area less than `n`.

At the pair `l2Src`, `l2Mate` (`p = 3`, `w = 2`, span `17`; source chart `(l2OuterS, pairMark)`),
the mate component `[3, 11]` and the source component `[6, 14]` have the same relative flags, so
equal Schur functions (`l2_comp_schur_eq`).  The source component is a composite of `pairMark`
over a restriction `D` of the source outer (`exists_proper_composite_comp`), a proper legal chart of
pitch `3`, of area `10` less than the `29` of the source (`l2_coveredHeadsP`: `CoveredHeadAtP` at
the heads `1, 2, 3` with the matched component of the mate, `a = 1`, `l = 2`).

Sorry-free.
-/

namespace SkewRestorationClock.Windows

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon
  SkewRestorationClock.Words SkewRestorationClock.Strip SkewRestorationClock.Cell
  SkewRestorationClock

theorem l2Mate_win_rows : window (profRows l2Mate) 3 (3 + 8 + 1) = {5, 6, 8, 9, 11} := by
  rw [l2Mate_rows]; decide +kernel
theorem l2Mate_win_cols : window (profCols l2Mate) 3 (3 + 8 + 1) = {3, 4, 6, 7, 9} := by
  rw [l2Mate_cols]; decide +kernel
theorem l2Src_win_rows : window (profRows l2Src) 6 (6 + 8 + 1) = {8, 9, 11, 12, 14} := by
  rw [l2Src_rows]; decide +kernel
theorem l2Src_win_cols : window (profCols l2Src) 6 (6 + 8 + 1) = {6, 7, 9, 10, 12} := by
  rw [l2Src_cols]; decide +kernel

theorem l2_minor_mate : bd toep (window (profRows l2Mate) 3 (3 + 8 + 1))
    (window (profCols l2Mate) 3 (3 + 8 + 1)) =
      bd toep ({2, 3, 5, 6, 8} : Finset ℕ) {0, 1, 3, 4, 6} := by
  rw [l2Mate_win_rows, l2Mate_win_cols]
  have := Grid.bd_toep_shift ({2, 3, 5, 6, 8} : Finset ℕ) {0, 1, 3, 4, 6} (by decide) 3
  rw [← this]; congr 1

theorem l2_minor_src : bd toep (window (profRows l2Src) 6 (6 + 8 + 1))
    (window (profCols l2Src) 6 (6 + 8 + 1)) =
      bd toep ({2, 3, 5, 6, 8} : Finset ℕ) {0, 1, 3, 4, 6} := by
  rw [l2Src_win_rows, l2Src_win_cols]
  have := Grid.bd_toep_shift ({2, 3, 5, 6, 8} : Finset ℕ) {0, 1, 3, 4, 6} (by decide) 6
  rw [← this]; congr 1

/-- **The components `[6, 14]` of the source and `[3, 11]` of the mate have the same Schur
function.** -/
theorem l2_comp_schur_eq : (compProfile l2Src_comp).schur = (compProfile l2Mate_comp).schur := by
  rw [compProfile_schur, compProfile_schur, show (14 : ℕ) + 1 = 6 + 8 + 1 from rfl,
    show (11 : ℕ) + 1 = 3 + 8 + 1 from rfl, l2_minor_src, l2_minor_mate]

/-- The source chart of the `l = 2` pair is proper and legal of pitch `3`. -/
theorem l2ChartS_proper : IsProperLegalOfPitch (Chart.mk l2OuterS pairMark) 3 :=
  ⟨⟨l2OuterS_connected, by decide +kernel, by decide +kernel, pairMark_legal⟩, pairMark_period⟩

/-- **`CoveredHeadAtP` at the heads `1, 2, 3` of the `l = 2` pair**, with the component `[3, 11]`
of the mate as the matched component and the chart of the source component `[6, 14]`. -/
theorem l2_coveredHeadsP : ∀ j, 1 ≤ j → j ≤ 3 →
    Ribbon.CoveredHeadAtP (Chart.mk l2OuterS pairMark).parent.card pairMark.E l2Mate.cells 3 2
      j := by
  intro j hj1 hj3
  obtain ⟨v, hv⟩ := exists_translate_of_normalize_eq l2Src_composite
  obtain ⟨D, u, hD, hu⟩ := exists_proper_composite_comp l2Src pairMark_legal pairMark_period
    (by norm_num) (A := l2OuterS) (a := 2) (l := 2) (d := 6) (b := 14) l2OuterS_connected
    l2ChartS_proper.1 hv (by norm_num) (by norm_num) (by rw [l2OuterS_span]; norm_num) l2Src_comp
    (by norm_num) (by rw [pairMark_width])
  have h1 : IsPosComp (profRows l2Mate, profCols l2Mate) (1 * 3) 11 := l2Mate_comp
  have hb : 11 - 1 * 3 = 2 * 3 + 2 := by norm_num
  have hFc : IsConnectedSkew (Chart.mk D pairMark).parent := by
    have := isConnectedSkew_compProfile l2Src_comp
    rw [hu] at this
    exact (isConnectedSkew_translate_iff u).mp this
  refine ⟨(compProfile l2Mate_comp).cells, 1, 2, by omega, by omega, by norm_num,
    isConnectedSkew_compProfile _, ?_, l2_windowsAgree_comp, ?_,
    Or.inr ⟨le_rfl, (Chart.mk D pairMark).parent, Chart.mk D pairMark, hD,
      ⟨0, SkewGluing.translate_zero.symm⟩, ?_, ?_⟩⟩
  · rw [Prof.span_cells]; exact (span_compProfile l2Mate_comp).trans hb
  · exact headSupp_covered_eq l2Mate h1 hb (by omega) (by omega)
  · have hcard : (Chart.mk D pairMark).parent.card = (compProfile l2Src_comp).cells.card := by
      rw [hu, card_translate]
    have hsum : ((compProfile l2Src_comp).cells.card : ℤ) = 10 := by
      have hs : span (compProfile l2Src_comp).cells = 14 - 6 := by
        rw [Prof.span_cells]; exact span_compProfile l2Src_comp
      rw [card_eq_sum_heightB (isConnectedSkew_compProfile l2Src_comp), hs]
      have : ∀ k ∈ Finset.range (14 - 6), heightB (compProfile l2Src_comp).cells k =
          heightB l2Src.cells (6 + k) - 1 := fun k hk =>
        Cell.heightB_compProfile l2Src l2Src_comp (by rw [l2Src_span]; norm_num)
          (Finset.mem_range.mp hk)
      rw [Finset.sum_congr rfl this]
      decide +kernel
    have hn : (Chart.mk l2OuterS pairMark).parent.card = 29 := by decide +kernel
    rw [hn, hcard]
    omega
  · calc cellSchur (compProfile l2Mate_comp).cells = (compProfile l2Mate_comp).schur :=
        cellSchur_cells _
      _ = (compProfile l2Src_comp).schur := l2_comp_schur_eq.symm
      _ = cellSchur (compProfile l2Src_comp).cells := (cellSchur_cells _).symm
      _ = cellSchur (translate u (Chart.mk D pairMark).parent) := by rw [hu]
      _ = cellSchur (Chart.mk D pairMark).parent := cellSchur_translate _ _

end SkewRestorationClock.Windows
