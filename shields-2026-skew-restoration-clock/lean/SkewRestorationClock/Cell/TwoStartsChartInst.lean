/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Cell.TwoStartsChart
import SkewRestorationClock.Cell.TwoStartsGenInst
import SkewRestorationClock.Cell.TwoStartsEdgeInst
import SkewRestorationClock.Strip.WordsPairP3Setting

/-!
# `lem:two-starts` on the boards of a chart source: the pair `tsA`, `tsB`

Formalizes `shields-2026-skew-restoration-clock.tex`, «Admitting a mark on a single copy»
(`sec:cell`, `lem:two-starts`).

`tsB` is the composite of `markP3W1` (`p = 3`, `w = 1`) with the outer `tsO1` of span `7`, a source
with no cut at the window `6`; `tsA` is a Schur mate whose two reads start the cells `[3, 7]` and
`[15, 19]` at the first internal head.  `tsA_two_starts_chart` is `lem_two_starts_chart_mate` at
this pair: the chart `tsChartB`, the mate `tsA`, the cell reads and end heads of `tsA`
(`tsA_cellRead1`, `tsA_cellRead2`, `tsE`), and the first-window flags of the two components.  Every
hypothesis of the chart theorem is discharged, so the statement is non-vacuous; the source cuts at
`3` and `8`, the source's fixed rows and the cuts of the two cells are not supplied (they are
derived inside).

Sorry-free.
-/

namespace SkewRestorationClock.Strip

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows
  SkewRestorationClock.Ribbon SkewRestorationClock.Words SkewRestorationClock.Cell Matrix
  PowerSeries

/-- The chart of the source `tsB`. -/
def tsChartB : Chart := ⟨tsO1.cells, markP3W1⟩

theorem tsChartB_proper : IsProperLegalOfPitch tsChartB 3 :=
  ⟨⟨tsO1_connected, by decide +kernel, by decide +kernel, markP3W1_legal⟩, by
    change markP3W1.period = ((3 : ℕ) : ℤ)
    exact markP3W1_period⟩

theorem tsB_chartOf : tsChartB.IsChartOf tsB.cells := by
  obtain ⟨v, hv⟩ := exists_translate_of_normalize_eq tsB_composite
  exact ⟨v, hv⟩

/-- **`lem:two-starts` at `tsA`, from the boards of the chart source `tsB`.** -/
theorem tsA_two_starts_chart : ∀ x, rhoRow 1 tsW ⬝ᵥ x = 0 → InKe 1 (tsE.Δ 1 *ᵥ x) := by
  have hs1 : (tsG1 : ℕ) + 1 < Prof.span tsA + 1 := by
    change 3 + 1 < Prof.span tsA + 1; rw [tsA_span]; norm_num
  have hs2 : (tsG1 : ℕ) + 3 + 1 < Prof.span tsA + 1 := by
    change 3 + 3 + 1 < Prof.span tsA + 1; rw [tsA_span]; norm_num
  have hs1' : (Fin.rev tsY2 : ℕ) + 1 < Prof.span tsA + 1 := by
    rw [tsY2_rev, tsA_span]; norm_num
  have hs2' : (Fin.rev tsY2 : ℕ) + 3 + 1 < Prof.span tsA + 1 := by
    rw [tsY2_rev, tsA_span]; norm_num
  obtain ⟨f1A, f1T, f1r, f1rT, -⟩ := tsA_facts1 hs1 hs2
  obtain ⟨f2A, f2T, f2r, f2rT⟩ := tsA_facts2 hs1' hs2'
  have hs : Prof.span tsA = 22 := tsA_span
  have hmC : ∀ c, c ≤ 22 → (c ∈ posSet tsAC ↔ c ∈ profCols tsA) := fun c hc =>
    mem_posSet_properCol tsA (by rw [tsA_span]; exact hc)
  have hmI : ∀ c, c ≤ 22 → (c ∈ posSet tsAI ↔ c ∈ profRows tsA) := fun c hc =>
    mem_posSet_properRow tsA (by rw [tsA_span]; exact hc)
  refine lem_two_starts_chart_mate tsChartB_proper tsB_chartOf tsB tsA 0
    (by rw [SkewGluing.translate_zero]) tsSchur.symm tsB_span_eq rfl (w := 1) rfl
    tsA_cellRead1 tsA_cellRead2 tsE hs1 hs2 hs1' hs2'
    f1A.symm f1T.symm f2A.symm f2T.symm
    (fun x => tsA_hCY x (by have := x.2; omega) (by have := x.2; omega))
    (fun x => tsA_hIY x (by have := x.2; omega) (by have := x.2; omega))
    (fun x => tsA_hCYt x (by have := x.2; simp only [Fin.val_rev]; omega)
      (by have := x.2; simp only [Fin.val_rev]; omega))
    (fun x => tsA_hIYt x (by have := x.2; simp only [Fin.val_rev]; omega)
      (by have := x.2; simp only [Fin.val_rev]; omega))
    rfl tsY2_rev ?_ ?_ ?_ ?_
  · intro c h1 h2
    change c ∈ posSet tsAC ↔ 3 + c ∈ posSet tsAC
    rw [hmC c (by omega), hmC (3 + c) (by omega), tsA_cols]
    interval_cases c <;> decide
  · intro c h2
    change c ∈ posSet tsAI ↔ 3 + c ∈ posSet tsAI
    rw [hmI c (by omega), hmI (3 + c) (by omega), tsA_rows]
    interval_cases c <;> decide
  · intro c h1 h2
    rw [tsY2_rev, mem_posSet_map_rev (by rw [tsA_span]; omega),
      mem_posSet_map_rev (by rw [tsA_span]; omega), hmI _ (by omega), hmI _ (by omega), tsA_rows]
    rw [tsA_span]
    interval_cases c <;> decide
  · intro c h2
    rw [tsY2_rev, mem_posSet_map_rev (by rw [tsA_span]; omega),
      mem_posSet_map_rev (by rw [tsA_span]; omega), hmC _ (by omega), hmC _ (by omega), tsA_cols]
    rw [tsA_span]
    interval_cases c <;> decide

end SkewRestorationClock.Strip
