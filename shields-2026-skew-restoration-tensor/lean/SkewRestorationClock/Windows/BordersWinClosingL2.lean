/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Windows/BordersWinClosingL2.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Windows.BordersWinClosing
import SkewRestorationClock.Windows.BordersWinL2CoveredP
import SkewRestorationClock.Windows.BordersWinIH

/-!
# `lem:windows` for a chart source: the `l = 2` pair

The hypotheses of `lem_windows_chart_source` (and of the per-prime `lem_windows_prime`) at the pair `l2Src`, `l2Mate` (`p = 3`, `w = 2`,
`N = 17`; source chart `(l2OuterS, pairMark)`, mate component `[3, 11]` of span `8 = 2 p + w`),
including the induction hypothesis for the noncell component: its chart of pitch `3` and width `2`
comes from `exists_proper_composite_comp'` for the mate, a composite of `pairMark` over
`l2OuterM`.

Sorry-free.
-/

namespace SkewRestorationClock.Windows

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon
  SkewRestorationClock.Words SkewRestorationClock.Strip SkewRestorationClock.Cell
  SkewRestorationClock

theorem l2ChartM_proper : IsProperLegalOfPitch (Chart.mk l2OuterM pairMark) 3 :=
  ⟨⟨l2OuterM_connected, by decide +kernel, by decide +kernel, pairMark_legal⟩, pairMark_period⟩

/-- The only positive component of span `8` of `l2Mate` starts at `3`. -/
theorem l2Mate_span8 (a : ℕ) (h : IsPosComp (profRows l2Mate, profCols l2Mate) a (a + 8)) :
    a = 3 := by
  have hb := rows_lt_span l2Mate (posComp_b h).1
  rw [l2Mate_span] at hb
  rw [l2Mate_rows, l2Mate_cols, Cell.isPosComp_iff_bdd] at h
  have key : ∀ a < 17, (a < a + 8 ∧ hAt (({2, 5, 6, 8, 9, 11, 12, 14, 15} : Finset ℕ),
      ({1, 3, 4, 6, 7, 9, 12, 13, 15} : Finset ℕ)) a = 0 ∧
      (∀ j < a + 8, a ≤ j → 0 < hAt (({2, 5, 6, 8, 9, 11, 12, 14, 15} : Finset ℕ),
        ({1, 3, 4, 6, 7, 9, 12, 13, 15} : Finset ℕ)) (j + 1)) ∧
      hAt (({2, 5, 6, 8, 9, 11, 12, 14, 15} : Finset ℕ),
        ({1, 3, 4, 6, 7, 9, 12, 13, 15} : Finset ℕ)) (a + 8 + 1) = 0) → a = 3 := by
    decide +kernel
  exact key a (by omega) h

/-- The induction hypothesis of `lem:windows` (tex l. 521) at the prime `[3, 11]` of `l2Mate`. -/
theorem l2_hIH (S : Setting 3 2 (11 - 3) (compProfile l2Mate_comp).schur l2Src l2Mate) (k : ℕ)
    (hk1 : 1 ≤ k) (hk2 : k ≤ S.O₂.r) (_ : 3 + 2 < span (S.cellOf k)) :
    ∃ χ' : Chart, χ'.IsProperLegal ∧ χ'.period = 3 ∧ χ'.ω.width = 2 ∧
      χ'.IsChartOf (S.cellOf k) := by
  obtain ⟨vM, hvM⟩ := exists_translate_of_normalize_eq l2Mate_composite
  obtain ⟨i, rfl⟩ : ∃ i, k = i + 1 := ⟨k - 1, by omega⟩
  have hi : i < S.O₂.r := by omega
  have hc := S.O₂.flags.comp i hi
  have he := S.O₂.e_eq i hi
  have h8 : IsPosComp (profRows l2Mate, profCols l2Mate) (S.O₂.a (i + 1))
      (S.O₂.a (i + 1) + 8) := by
    have := hc
    rw [he] at this
    simpa using this
  have ha : S.O₂.a (i + 1) = 3 := l2Mate_span8 _ h8
  have hc3 : IsPosComp (profRows l2Mate, profCols l2Mate) (1 * 3) 11 := l2Mate_comp
  obtain ⟨D, u, hD, hu⟩ := exists_proper_composite_comp' l2Mate pairMark_legal pairMark_period
    (by norm_num) (A := l2OuterM) l2OuterM_connected l2ChartM_proper.1 hvM (a := 1) (l := 2)
    (by norm_num) hc3 (by norm_num) (by rw [pairMark_width])
  refine ⟨Chart.mk D pairMark, hD.1, hD.2, pairMark_width, ⟨u, ?_⟩⟩
  have hcell : S.cellOf (i + 1) = (compProfile hc).cells := by
    simp only [Setting.cellOf, hi, dite_true]
  rw [hcell, ← hu]
  exact compProfile_cells_congr hc ha (by omega) hc3

set_option synthInstance.maxHeartbeats 200000 in
set_option synthInstance.maxSize 1000 in
/-- The only positive component of `l2Mate` of span at least `3` is `[3, 11]`. -/
theorem l2Mate_large (A B : ℕ) (h : IsPosComp (profRows l2Mate, profCols l2Mate) A B)
    (hl : 3 ≤ B - A) : A = 3 ∧ B = 11 := by
  have hb := rows_lt_span l2Mate (posComp_b h).1
  rw [l2Mate_span] at hb
  rw [l2Mate_rows, l2Mate_cols, Cell.isPosComp_iff_bdd] at h
  have key : ∀ a < 17, ∀ b < 17, (a < b ∧ hAt (({2, 5, 6, 8, 9, 11, 12, 14, 15} : Finset ℕ),
      ({1, 3, 4, 6, 7, 9, 12, 13, 15} : Finset ℕ)) a = 0 ∧
      (∀ j < b, a ≤ j → 0 < hAt (({2, 5, 6, 8, 9, 11, 12, 14, 15} : Finset ℕ),
        ({1, 3, 4, 6, 7, 9, 12, 13, 15} : Finset ℕ)) (j + 1)) ∧
      hAt (({2, 5, 6, 8, 9, 11, 12, 14, 15} : Finset ℕ),
        ({1, 3, 4, 6, 7, 9, 12, 13, 15} : Finset ℕ)) (b + 1) = 0) → 3 ≤ b - a →
      a = 3 ∧ b = 11 := by
    decide +kernel
  exact key A (by omega) B hb h hl

/-- **`lem:windows` at the `l = 2` pair, one prime**, every hypothesis discharged. -/
theorem l2_lem_windows_prime :
    ∃ S : Setting 3 2 (11 - 3) (compProfile l2Mate_comp).schur l2Src l2Mate,
      (∀ k ≤ S.O₂.r, OpensOnGridClosesAtPhase 3 2 l2Mate.cells (S.placedCell k)) ∧
      (∀ k ≤ S.O₂.r, WindowsAgree 3 (S.cellOf k) l2Mate.cells) ∧
      ∃ K : Diagram, IsConnectedSkew K ∧ span K = 3 + 2 ∧ WindowsAgree 3 K l2Mate.cells ∧
        ∀ k, 1 ≤ k → k ≤ S.O₂.r →
        (span (S.cellOf k) = 3 + 2 → ∃ u, S.cellOf k = translate u K) ∧
        ∀ χ' : Chart, χ'.IsProperLegal → χ'.period = 3 → χ'.ω.width = 2 →
          χ'.IsChartOf (S.cellOf k) → ∃ u, χ'.ω.E = translate u K := by
  obtain ⟨v, hv⟩ := exists_translate_of_normalize_eq l2Src_composite
  exact lem_windows_prime (P₁ := l2Src) (P₂ := l2Mate) l2Schur.symm
    (χ := Chart.mk l2OuterS pairMark) l2ChartS_proper.1 ⟨v, hv⟩ pairMark_period.symm.symm
    pairMark_width (by norm_num) (by norm_num) (by norm_num) l2OuterS_span l2Mate_comp
    (by norm_num) l2_hIH

/-- **`lem:windows` at the `l = 2` pair, all large primes at once**, every hypothesis discharged:
`[3, 11]` is the only large positive component of `l2Mate`. -/
theorem l2_lem_windows :
    ∃ K : Diagram, IsConnectedSkew K ∧ span K = 3 + 2 ∧
      ∀ (A B : ℕ) (h0 : IsPosComp (profRows l2Mate, profCols l2Mate) A B), 3 ≤ B - A →
        ∃ S : Setting 3 2 (B - A) (compProfile h0).schur l2Src l2Mate,
          (∀ k ≤ S.O₂.r, OpensOnGridClosesAtPhase 3 2 l2Mate.cells (S.placedCell k)) ∧
          (∀ k ≤ S.O₂.r, WindowsAgree 3 (S.cellOf k) l2Mate.cells) ∧
          ∀ k, 1 ≤ k → k ≤ S.O₂.r →
            (span (S.cellOf k) = 3 + 2 → ∃ u, S.cellOf k = translate u K) ∧
            ∀ χ' : Chart, χ'.IsProperLegal → χ'.period = 3 → χ'.ω.width = 2 →
              χ'.IsChartOf (S.cellOf k) → ∃ u, χ'.ω.E = translate u K := by
  obtain ⟨v, hv⟩ := exists_translate_of_normalize_eq l2Src_composite
  refine lem_windows_chart_source (P₁ := l2Src) (P₂ := l2Mate) l2Schur.symm
    (χ := Chart.mk l2OuterS pairMark) l2ChartS_proper.1 ⟨v, hv⟩ pairMark_period.symm.symm
    pairMark_width (by norm_num) (by norm_num) (by norm_num) l2OuterS_span ?_
  intro A B h0 hl S k hk1 hk2 hsp
  obtain ⟨rfl, rfl⟩ := l2Mate_large A B h0 hl
  exact l2_hIH S k hk1 hk2 hsp

/-- **`coveredHeadAtP_of_chart` at the `l = 2` pair**, every hypothesis discharged: the heads
`1, 2, 3` of the component `[3, 11]` of `l2Mate` are `CoveredHeadAtP`. -/
theorem l2_coveredHeadAtP_of_chart :
    ∃ a : ℕ, 1 * 3 = a * 3 ∧ ∀ j, a ≤ j → j ≤ a + 2 →
      CoveredHeadAtP l2Src.cells.card pairMark.E l2Mate.cells 3 2 j := by
  obtain ⟨v, hv⟩ := exists_translate_of_normalize_eq l2Src_composite
  exact coveredHeadAtP_of_chart (P₁ := l2Src) (P₂ := l2Mate) l2Schur.symm
    (χ := Chart.mk l2OuterS pairMark) l2ChartS_proper hv pairMark_width l2Mate_comp
    (by norm_num) (l := 2) (by norm_num) (by norm_num)

end SkewRestorationClock.Windows
