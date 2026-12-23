/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Cell.TwoStartRead
import SkewRestorationClock.Cell.CellFive

/-!
# The heads of the two cells of the two-starts pair

Formalizes `shields-2026-skew-restoration-clock.tex`, «Admitting a mark on a single copy»
(`lem:cell-blocks`, `lem:two-starts`).

At `tsA` (`p = 3`, `w = 1`) the proper heads of the first cell in the plain read and of the second
cell in the turned read are `N0 = [[0, 0], [0, 1]]` (start) and `Np = [[1, 0], [h_1, 0]]` (at
`g + 3`), the second rows of the heads of `bigP` at the start and at `g + 3` are `(0, 1)`, and
`W = 1 - h_1 z + …` (`tsA_facts1`, `tsA_facts2`).

Sorry-free.
-/

namespace SkewRestorationClock.Strip

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows
  SkewRestorationClock.Ribbon SkewRestorationClock.Words SkewRestorationClock.Cell Matrix
  PowerSeries

/-- The series `W = H U U'` of the proper board of `tsA`. -/
noncomputable abbrev tsW : LambdaField⟦X⟧ :=
  jtSeries * uSer jtSeries tsAL * uSer jtSeries (antiT tsAL)

theorem tsA_hm4 : 4 < Prof.span tsA + 1 := by rw [tsA_span]; norm_num

theorem tsA_units_plain : coeff 0 (uSer jtSeries tsAL) = 1 ∧
    coeff 1 (uSer jtSeries tsAL) = -coeff 1 jtSeries ∧
    coeff 2 (uSer jtSeries tsAL) = coeff 1 jtSeries ^ 2 - coeff 2 jtSeries := by
  have := tsA_pre_plain.unit tsA_h0 tsA_inv
  simpa only [uSer_eq_unitU] using this

theorem tsA_units_turn : coeff 0 (uSer jtSeries (antiT tsAL)) = 1 ∧
    coeff 1 (uSer jtSeries (antiT tsAL)) = -coeff 1 jtSeries ∧
    coeff 2 (uSer jtSeries (antiT tsAL)) = coeff 1 jtSeries ^ 2 - coeff 2 jtSeries := by
  have := tsA_pre_turn.unit tsA_h0 (isPaddedInverse_antiT tsA_inv)
  simpa only [uSer_eq_unitU] using this

theorem tsA_row4 : (⟨4, tsA_hm4⟩ : Fin (Prof.span tsA + 1)) ∈ tsAI := by
  rw [tsA_memR]; change 4 ∈ profRows tsA; rw [tsA_rows]; decide

theorem tsA_row4_turn :
    (⟨4, tsA_hm4⟩ : Fin (Prof.span tsA + 1)) ∈ tsAC.map Fin.revPerm.toEmbedding := by
  rw [tsA_memCt]; change Prof.span tsA + 1 - (4 + 1) ∈ profCols tsA
  rw [tsA_span, tsA_cols]; decide

theorem tsG1_rev : (Fin.rev tsG1 : ℕ) = 19 := by simp only [Fin.val_rev, tsG1]; rw [tsA_span]
theorem tsY1_rev : (Fin.rev tsY1 : ℕ) = 15 := by simp only [Fin.val_rev, tsY1]; rw [tsA_span]
theorem tsG2_rev : (Fin.rev tsG2 : ℕ) = 7 := by simp only [Fin.val_rev, tsG2]; rw [tsA_span]
theorem tsY2_rev : (Fin.rev tsY2 : ℕ) = 3 := by simp only [Fin.val_rev, tsY2]; rw [tsA_span]

/-- The heads of the first cell `[3, 7]` in the plain read. -/
theorem tsA_facts1 (hs1 : (tsG1 : ℕ) + 1 < Prof.span tsA + 1)
    (hs2 : (tsG1 : ℕ) + 3 + 1 < Prof.span tsA + 1) :
    SkewRestorationClock.Cell.blk (w := 1) (properP jtSeries tsAL tsG1 tsY1) tsG1 hs1 =
        !![0, 0; 0, 1] ∧
      SkewRestorationClock.Cell.blk (w := 1) (properP jtSeries tsAL tsG1 tsY1) (tsG1 + 3) hs2 =
        !![1, 0; coeff 1 jtSeries, 0] ∧
      SkewRestorationClock.Cell.blk (w := 1) (bigP jtSeries tsAL) tsG1 hs1 1 = ![0, 1] ∧
      SkewRestorationClock.Cell.blk (w := 1) (bigP jtSeries tsAL) (tsG1 + 3) hs2 1 = ![0, 1] ∧
      coeff 0 tsW = 1 ∧ coeff 1 tsW = -coeff 1 jtSeries :=
  cell_facts tsA_cellRead1 tsA_hm4 tsA_h0 tsA_units_plain ⟨tsA_units_turn.1, tsA_units_turn.2.1⟩
    tsA_row4 (by rw [tsA_memR]; change 7 ∈ profRows tsA; rw [tsA_rows]; decide)
    (tsA_win_plain 3 (Or.inl rfl) (tsA_cuts.1 3 (by simp)) (tsA_cuts.1 8 (by simp))) hs1 hs2

theorem tsA_win_turn3 : WinShape (antiT tsAL) (tsAI.map Fin.revPerm.toEmbedding)
    (tsAC.map Fin.revPerm.toEmbedding) (Fin.rev tsY2 : ℕ) := by
  rw [tsY2_rev]
  exact tsA_win_turn 3 (Or.inl rfl) (tsA_cuts.2 3 (by simp)) (tsA_cuts.2 8 (by simp))

/-- The heads of the second cell `[15, 19]` in the turned read, a cell `[3, 7]` of the turned
board. -/
theorem tsA_facts2 (hs1 : (Fin.rev tsY2 : ℕ) + 1 < Prof.span tsA + 1)
    (hs2 : (Fin.rev tsY2 : ℕ) + 3 + 1 < Prof.span tsA + 1) :
    SkewRestorationClock.Cell.blk (w := 1) (properP jtSeries (antiT tsAL) (Fin.rev tsY2)
        (Fin.rev tsG2)) (Fin.rev tsY2) hs1 = !![0, 0; 0, 1] ∧
      SkewRestorationClock.Cell.blk (w := 1) (properP jtSeries (antiT tsAL) (Fin.rev tsY2)
        (Fin.rev tsG2)) (Fin.rev tsY2 + 3) hs2 = !![1, 0; coeff 1 jtSeries, 0] ∧
      SkewRestorationClock.Cell.blk (w := 1) (bigP jtSeries (antiT tsAL)) (Fin.rev tsY2) hs1 1 =
        ![0, 1] ∧
      SkewRestorationClock.Cell.blk (w := 1) (bigP jtSeries (antiT tsAL)) (Fin.rev tsY2 + 3) hs2 1 =
        ![0, 1] := by
  have h := cell_facts tsA_cellRead2.turn tsA_hm4 tsA_h0 tsA_units_turn
    (by rw [antiT_antiT]; exact ⟨tsA_units_plain.1, tsA_units_plain.2.1⟩)
    tsA_row4_turn
    ((mem_map_rev _ _).2 (by
      rw [Fin.rev_rev]; rw [tsA_memC]; change 15 ∈ profCols tsA; rw [tsA_cols]; decide))
    tsA_win_turn3 hs1 hs2
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩

end SkewRestorationClock.Strip
