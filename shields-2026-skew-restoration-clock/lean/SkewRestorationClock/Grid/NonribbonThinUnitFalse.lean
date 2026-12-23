/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Domino.ThinUnit
import SkewRestorationClock.Compensation.Comp2B20Diff

/-!
# `NonribbonThinUnit` is false

Formalizes `shields-2026-skew-restoration-clock.tex`, «The window inclusions at the thin heads»
(`sec:heads`), the unit data at the thin heads of a nonribbon outer.

`NonribbonThinUnit` (`Domino/ThinUnit`) asserts `UnitWindowData` at every thin head `j` of every
nonribbon chart and every mate `H` with the Schur function of the parent, with no hypothesis that
the head has no positive signature.  The first rows of the head boards at the window then vanish off
the diagonal in the turned reading.  At the nonribbon chart `b20ChartP` (pitch `3`, width `2`, `D`
of span `6` with a thick diagonal `2`, so `j = 1` is thin) and the mate `b20Mate`, the entry
`L[16, 17]` of the proper board is nonzero (`b20Mate_ext_1617_ne`), and it is the entry `(0, 1)` of
the window block `[3, 6)` of the turned board.  Consequently `nonribbonThinIncl_of_unit` has an
unsatisfiable hypothesis.

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open SkewGluing SkewRestorationClock SkewRestorationClock.Operators SkewRestorationClock.Cell
  SkewRestorationClock.Ribbon SkewRestorationClock.Words

/-- The entry of the turn of a matrix. -/
theorem ext_antiT_eq {K : Type*} [Field K] {m : ℕ} (X : Matrix (Fin (m + 1)) (Fin (m + 1)) K)
    (i j : ℕ) (hi : i < m + 1) (hj : j < m + 1) :
    Operators.ext (antiT X) i j = Operators.ext X (m - j) (m - i) := by
  unfold Operators.ext
  rw [dif_pos ⟨hi, hj⟩, dif_pos ⟨by omega, by omega⟩]
  rw [antiT_apply]
  congr 1 <;> ext <;> simp [Fin.rev] <;> omega

set_option maxRecDepth 100000 in
/-- **`NonribbonThinUnit` fails at `b20ChartP` with the mate `b20Mate`, `j = 1`.** -/
theorem not_nonribbonThinUnit : ¬ NonribbonThinUnit := by
  intro h
  have hrib : ¬ IsRibbon b20ChartP.D := by
    intro hr
    exact absurd hr.2 (by decide +kernel)
  have hthin : ThinAt b20ChartP.D 1 := by
    unfold ThinAt
    refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel
  have hM' : span b20ChartP.D = 5 + 1 := by decide +kernel
  have hw : b20ChartP.ω.width = 2 := by decide +kernel
  have hS : cellSchur b20Mate.cells = cellSchur b20Partner.cells := by
    rw [cellSchur_cells, cellSchur_cells]; exact b20Schur
  have hL := Prof.isPaddedInverse_properPaddedInverse b20Mate
  have hu := h b20Partner.cells b20ChartP 3 b20ChartP_proper b20Partner_chartOf hrib b20Mate.cells
    b20Mate.isConnectedSkew_cells hS b20Mate 0 (SkewGluing.translate_zero (D := b20Mate.cells)).symm hM' 1 le_rfl
    (by omega) hthin hL (Prof.properPadded_zero_notMem b20Mate)
    (Prof.properPadded_last_notMem b20Mate)
  have hu1 := hu.1
  unfold UnitWindowData at hu1
  rw [hw] at hu1
  obtain ⟨c3, c4, c6, c18, t3, t5, t6⟩ := b20Mate_cuts
  obtain ⟨e, he⟩ := SkewRestorationClock.Ribbon.exists_sorted_pairing (padded_card_eq hL)
  obtain ⟨-, hturn, -⟩ := hu1 e he (padded_col_le_row hL e he) hL
    (Prof.properPadded_zero_notMem b20Mate) (Prof.properPadded_last_notMem b20Mate)
    (by rw [b20Mate_span]; norm_num) (by simpa using c3) (by simpa using c6) (by simpa using t3)
    (by simpa using t6)
  have h1 := hturn ⟨1, by omega⟩ (by simp)
  have key : Operators.ext (Prof.properPaddedInverse b20Mate) 16 17 =
      Operators.blk (antiT (Prof.properPaddedInverse b20Mate)) 3 3 (2 + 1) 0 ⟨1, by omega⟩ := by
    simp only [Operators.blk, Matrix.of_apply]
    have hsp : Prof.span b20Mate = 20 := b20Mate_span
    rw [ext_antiT_eq _ _ _ (by omega) (by omega)]
    simp [hsp]
  exact b20Mate_ext_1617_ne (key.trans h1)

end SkewRestorationClock.Domino
