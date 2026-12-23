/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Cell.TwoStartsPaper
import SkewRestorationClock.Cell.TwoStartsChartInst

/-!
# `lem_two_starts_paper` at the pair `tsA`, `tsB`

Formalizes `shields-2026-skew-restoration-clock.tex`, «Admitting a mark on a single copy»
(`lem:two-starts`).

The diagram `K` of `lem:windows` at this pair is `tsCol` (span `4 = p + w`, `p = 3`, `w = 1`): the
cells `[3, 7]` and `[15, 19]` of `tsA` have its flags.  `tsA_two_starts_paper` is
`lem_two_starts_paper` with every hypothesis discharged: the word identifications of the two
windows,
the two components and their flags, the cuts of `K`.

Sorry-free.
-/

namespace SkewRestorationClock.Strip

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows
  SkewRestorationClock.Ribbon SkewRestorationClock.Words SkewRestorationClock.Cell Matrix
  PowerSeries

theorem tsCol_span : Prof.span tsCol = 4 := by decide +kernel
theorem tsCol_cols : profCols tsCol = {1, 2, 3} := by decide +kernel
theorem tsCol_rows : profRows tsCol = {1, 2, 3} := by decide +kernel

theorem tsCol_cuts : IsCut (Prof.properPaddedInverse tsCol) (1 + 1) ∧
    IsCut (Prof.properPaddedInverse tsCol) 3 := by
  have hh : ∀ d ∈ ({2, 3} : Finset ℕ), hAt (profRows tsCol, profCols tsCol) d = 0 := by
    rw [tsCol_rows, tsCol_cols]; decide +kernel
  have c : ∀ d ∈ ({2, 3} : Finset ℕ), IsCut (Prof.properPaddedInverse tsCol) d := fun d hd =>
    isCut_of_hAt_zero tsCol (by simp at hd; omega) (by rw [tsCol_span]; simp at hd; omega) (hh d hd)
  exact ⟨c 2 (by simp), c 3 (by simp)⟩

theorem tsA_two_starts_paper : ∀ x, rhoRow 1 (boardW (Prof.span tsCol)
    (Prof.properPaddedInverse tsCol) jtSeries) ⬝ᵥ x = 0 →
    InKe 1 ((headA (Prof.span tsCol) 1 (Prof.properPaddedInverse tsCol) jtSeries -
      headT (Prof.span tsCol) 1 3 (Prof.properPaddedInverse tsCol) jtSeries) *ᵥ x) := by
  refine lem_two_starts_paper tsChartB_proper tsB_chartOf (w := 1) rfl tsB tsA tsCol 0
    (by rw [SkewGluing.translate_zero]) tsSchur.symm tsB_span_eq
    (by rw [tsCol_span]) tsCol_cuts.1 tsCol_cuts.2 ?_ ?_ 15 (by rw [tsA_span]) ?_ ?_ ?_ ?_ ?_ ?_
  · intro j hj
    interval_cases j <;> decide +kernel
  · intro c hc
    rw [tsA_span]
    interval_cases c <;> decide +kernel
  · simpa using tsA_comp1
  · simpa using tsA_comp2
  · intro x h1 h2
    rw [tsA_cols, tsCol_cols]
    interval_cases x <;> decide
  · intro x h
    rw [tsA_rows, tsCol_rows]
    interval_cases x <;> decide
  · intro x h1 h2
    rw [tsA_cols, tsCol_cols]
    interval_cases x <;> decide
  · intro x h
    rw [tsA_rows, tsCol_rows]
    interval_cases x <;> decide

end SkewRestorationClock.Strip
