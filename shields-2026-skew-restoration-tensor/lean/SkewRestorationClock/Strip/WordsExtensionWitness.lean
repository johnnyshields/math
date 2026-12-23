/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Strip/WordsExtensionWitness.lean (private return on a chart source (privateReturnFinal_chart_source), N3 adapter)
import SkewRestorationClock.Strip.WordsExtension
import SkewRestorationClock.Strip.WordsStripLemma
import SkewRestorationClock.Strip.WordsPrivP3Child

/-!
# An instance of `lem:extension` in which every hypothesis holds

Formalizes `shields-2026-skew-restoration-clock.tex`, «Calibration on the pitch grid»
(`lem:extension`).

`lem_extension_w4` applies `lem_extension_of_independent` to the mark `rowInnerFour` (period `3`,
width `2`) over the row `(5)` and the outer `(2, 2)` of span `3`, with the coarse child at `a = 1`,
`l = 1` (the cell `cellD`) and the trial input `lc = l`, the unit of the coarse square of `A`.  The
independence is `w4_coarseIndependent`, the ratio below `a p` is `1` by the strip formula
(`lem_strip_of_independent`), the child profile is `cellProfile cellD`.

Sorry-free.
-/

namespace SkewRestorationClock.Strip

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators SkewRestorationClock.Grid
  SkewRestorationClock.Probes PowerSeries

theorem w4_outerB_facts : IsConnectedSkew (skewOf [2, 2] []) ∧ span (skewOf [2, 2] []) = 3 ∧
    heightB (skewOf [2, 2] []) 2 = 1 ∧
    ∀ j ≤ 1, ((wordY cellD j = 1 ↔ wordY (skewOf [2, 2] []) (1 + j) = 1) ∧
      (wordX cellD j = 1 ↔ wordX (skewOf [2, 2] []) (1 + j) = 1)) := by
  decide +kernel

theorem lem_extension_w4 : ∃ lc : LambdaField⟦X⟧, constantCoeff lc = 1 ∧
    GriddedBelow 3 ((1 + 1) * 3 + rowInnerFour.width + 1)
      (diagU (rowInnerFour.compose (skewOf [2, 2] [])) *
        (diagU (rowInnerFour.compose (skewOf [5] [])) * gridExpand 3 lc)⁻¹) := by
  obtain ⟨hB, hsp, hh, hw⟩ := w4_outerB_facts
  obtain ⟨l, l', c, h0, h0', hstrip, -⟩ := lem_strip_of_independent (ω := rowInnerFour)
    (R := skewOf [5] []) (A := skewOf [2, 2] []) (p := 3) (M := 3) (N := 5) w4_legal
    (by decide) (by norm_num) hB w4_rowOuter.1 hsp w4_rowOuter.2.1 (by norm_num)
    w4_rowOuter.2.2 w4_coarseIndependent.1 w4_coarseIndependent.2
  refine ⟨l, by rw [← coeff_zero_eq_constantCoeff_apply]; exact h0, ?_⟩
  have hcd : span cellD = 1 := cellD_span
  have hP : Prof.span (cellProfile cellD).2 = 1 := by
    rw [Domino.span_cellProfile cellD_connected]; exact hcd
  refine lem_extension_of_independent (a := 1) (l := 1) w4_legal (by decide) (by norm_num) hB
    w4_rowOuter.1 hsp w4_rowOuter.2.1 (by norm_num) (by norm_num) (by norm_num) w4_rowOuter.2.2
    w4_coarseIndependent.1 (by rw [← coeff_zero_eq_constantCoeff_apply]; exact h0) hh
    (cellProfile cellD).2 hP ?_ ?_ ?_
  · intro j hj
    rw [← Domino.wordY_cellProfile cellD_connected]; exact (hw j hj).1
  · intro j hj
    rw [← Domino.wordX_cellProfile cellD_connected]; exact (hw j hj).2
  · have hU0 : constantCoeff (diagU (rowInnerFour.compose (skewOf [5] [])) *
        gridExpand 3 l) ≠ 0 := by
      rw [map_mul, constantCoeff_diagU, one_mul]
      have : constantCoeff (gridExpand 3 l) = coeff 0 l := by
        rw [← coeff_zero_eq_constantCoeff_apply]
        simpa using coeff_gridExpand_mul_left (by norm_num : 0 < 3) l 0
      rw [this, h0]; exact one_ne_zero
    have hag : AgreeBelow 3 (diagU (rowInnerFour.compose (skewOf [2, 2] [])) *
        (diagU (rowInnerFour.compose (skewOf [5] [])) * gridExpand 3 l)⁻¹) 1 := by
      have := AgreeBelow.mul (n := 3) (fun k hk => hstrip k (by omega))
        (AgreeBelow.refl 3 (diagU (rowInnerFour.compose (skewOf [5] [])) * gridExpand 3 l)⁻¹)
      rw [PowerSeries.mul_inv_cancel _ hU0] at this
      exact this
    intro k hk hnd
    rw [hag k (by omega)]
    have : k ≠ 0 := fun h => hnd (by rw [h]; exact dvd_zero _)
    simp [coeff_one, this]

end SkewRestorationClock.Strip
