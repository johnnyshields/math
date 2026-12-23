/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Grid/N20LineChartCuts.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Grid.HeadFlags
import SkewRestorationClock.Grid.N20LineGeneral
import SkewRestorationClock.Grid.FreeActionDriver
import SkewRestorationClock.Cell.FreeFirstGenOneInst

/-!
# `nativeLineData_of_chart_cuts` at the `N = 20` head `1`

Formalizes `shields-2026-skew-restoration-clock.tex`, the proof of `thm:pitch` (the line condition of a free head)
at the window `[3, 5]` of the `N = 20` mate (`w = 2`, `p = 3`, `w + 1 = p`), through the end-window form of the
line data: the initial boards are the blocks of the proper padded inverse at `0` and `18` (not chosen matrices), the
caps are those of `n20_line_structural`, and the cuts at `3 = w + 1` and `18 = M p` are those of the explicit board.
This instance does not use `w + 2 ≤ p`: that hypothesis enters only through `Probes.chart_source_end_cuts` for a
general chart source, and the case `w + 1 = p` takes the cuts from the board itself.

Sorry-free.
-/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows
  SkewRestorationClock.Ribbon SkewRestorationClock.Words SkewRestorationClock.Strip
  SkewRestorationClock.Probes SkewRestorationClock.Compensation SkewRestorationClock.Cell
  PowerSeries Matrix

theorem fin_mem_image_val_iff {w : ℕ} (S : Finset (Fin (w + 1))) (x : Fin (w + 1)) :
    (x : ℕ) ∈ S.image Fin.val ↔ x ∈ S := by
  constructor
  · rintro h
    obtain ⟨a, ha, h⟩ := Finset.mem_image.mp h
    rwa [← Fin.ext h]
  · exact fun h => Finset.mem_image.mpr ⟨x, h, rfl⟩

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 1000000

/-- The initial block of the proper padded inverse of the `N = 20` mate is `n20LA`. -/
theorem n20_blk_zero :
    Operators.blk (Prof.properPaddedInverse pairMate) 0 0 (2 + 1) = n20LA (PowerSeries.coeff 1 jtSeries) := by
  have c0 : PowerSeries.coeff 0 jtSeries = (1 : LambdaField) := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply]; exact constantCoeff_jtSeries
  have hw0 : 0 + (2 + 1) ≤ Prof.span pairMate + 1 := by rw [pairMate_span]; norm_num
  have hlt : 2 < Prof.span pairMate := by rw [pairMate_span]; norm_num
  obtain ⟨-, hI, -, -⟩ := n20_native
  obtain ⟨h01, -, -, -⟩ := capTable_VV (s := 1) (t := 0) (R := {2}) (C := {0}) (by decide) (by decide)
  have z := headLists_zero_flags pairMate (p := 3) hw0 hlt
  rw [hI, h01] at z
  have hB := isPaddedInverse_blk (Prof.isPaddedInverse_properPaddedInverse pairMate) hw0
    (Cell.isCut_zero _) (by simpa using pairMate_cut3)
  have hz0 := zero_notMem_winSel_cols pairMate hw0
  have hrows : winSel 0 2 hw0 (Finset.univ.image (Prof.properRow pairMate)) = ({2} : Finset (Fin 3)) := by
    ext x
    have h1 := congrArg Prod.fst z
    simp only at h1
    rw [← fin_mem_image_val_iff, ← h1]
    fin_cases x <;> simp
  have hcols : winSel 0 2 hw0 (Finset.univ.image (Prof.properCol pairMate)) = ({1} : Finset (Fin 3)) := by
    ext x
    have h2 := congrArg Prod.snd z
    simp only at h2
    have hx := congrArg (fun S : Finset ℕ => (x : ℕ) ∈ S) h2
    simp only [Finset.mem_insert, Finset.mem_singleton, fin_mem_image_val_iff] at hx
    fin_cases x
    · simp [hz0]
    · simpa using hx
    · simpa using hx
  unfold winSel at hrows hcols
  rw [hrows, hcols] at hB
  exact hB.unique (n20LA_padded (H := jtSeries) c0 (a := PowerSeries.coeff 1 jtSeries)
    (b := PowerSeries.coeff 2 jtSeries) rfl rfl coeff_one_jt_ne_zero)

/-- The turn of the terminal block of the proper padded inverse of the `N = 20` mate is `n20LJ`. -/
theorem n20_blk_last :
    antiT (Operators.blk (Prof.properPaddedInverse pairMate) (6 * 3) (6 * 3) (2 + 1)) = n20LJ := by
  have c0 : PowerSeries.coeff 0 jtSeries = (1 : LambdaField) := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply]; exact constantCoeff_jtSeries
  have hwM : 6 * 3 + (2 + 1) ≤ Prof.span pairMate + 1 := by norm_num [pairMate_span]
  obtain ⟨-, -, hT, -⟩ := n20_native
  obtain ⟨-, -, -, h10⟩ := capTable_VV (s := 1) (t := 0) (R := {2}) (C := {0}) (by decide) (by decide)
  obtain ⟨f1, f2, f3⟩ := headLists_last_flags pairMate (p := 3) (w := 2) (M := 6) hwM
    (by rw [pairMate_span]) (by norm_num)
  rw [hT, h10] at f1 f2
  have hB := isPaddedInverse_blk (Prof.isPaddedInverse_properPaddedInverse pairMate) hwM
    pairMate_cut18 (by rw [show 6 * 3 + (2 + 1) = Prof.span pairMate + 1 by rw [pairMate_span]]; exact Cell.isCut_top _)
  have hJ := hB.antiT
  rw [antiT_mulMat] at hJ
  have hr : (winSel (6 * 3) 2 hwM (Finset.univ.image (Prof.properRow pairMate))).map
      Fin.revPerm.toEmbedding = ({2} : Finset (Fin 3)) := by
    have e : (winSel (6 * 3) 2 hwM (Finset.univ.image (Prof.properRow pairMate))).map
        Fin.revPerm.toEmbedding =
        (insert 0 ((winSel (6 * 3) 2 hwM (Finset.univ.image (Prof.properRow pairMate))).map
          Fin.revPerm.toEmbedding)).erase 0 := (Finset.erase_insert f3).symm
    rw [e, ← f1]
    decide
  have hc : (winSel (6 * 3) 2 hwM (Finset.univ.image (Prof.properCol pairMate))).map
      Fin.revPerm.toEmbedding = ({2} : Finset (Fin 3)) := by
    rw [← f2]
    decide
  unfold winSel at hr hc
  rw [hr, hc] at hJ
  exact hJ.unique (n20LJ_padded (H := jtSeries) c0)

/-- **`NativeLineData` at the head `1` of the `N = 20` mate from the end-window form** (`w + 1 = p`). -/
theorem n20_nativeLineData_chart_cuts :
    ∃ (W U : LambdaField⟦X⟧) (I T : Matrix (Fin (2 + 1)) (Fin (2 + 1)) LambdaField),
      constantCoeff W ≠ 0 ∧ constantCoeff U ≠ 0 ∧ constantCoeff (jtSeries * U) ≠ 0 ∧
      NativeLineData (p := 3) pairMate 1 W U I T (slotHead .b 1 0 {2} {0} 0 0)
        (slotHead .b 1 0 {2} {0} 1 1) := by
  obtain ⟨hb, hI, hT, -⟩ := n20_native
  exact nativeLineData_of_chart_cuts (M := 6) (j := 1) pairMate hb (by rw [pairMate_span])
    (by norm_num) pairMate_cut3 pairMate_cut18 hI hT (fun L₀ L₁ h₀ h₁ => by
      rw [n20_blk_zero, n20_blk_last]
      exact n20_hline L₀ L₁ h₀ h₁)

end SkewRestorationClock.Grid
