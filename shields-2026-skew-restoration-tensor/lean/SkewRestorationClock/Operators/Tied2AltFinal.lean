/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Operators/Tied2AltFinal.lean (nonspanning ribbon head inclusions (ribbonSelInclNonspanning))
import SkewRestorationClock.Operators.Tied2Alternatives
import SkewRestorationClock.Operators.Tied2CasesGen4

/-!
# The nonspanning case of `RibbonSelIncl`, proved

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`prop:ribbon-outer`, `sec:heads`).  `ribbonSelInclNonspanning`: for every ribbon chart of positive width and
every mate with no spanning internal head, `RibbonSelIncl` holds (`ribbonSelIncl_of_cases_gen4`: the case
split at the head `1`, the owner of the mate removed by its half-turn, the other signature colors by their
own loss path).  `ribbonSelIncl_of_alternatives_final`: `RibbonSelIncl` from the width-zero and the spanning
alternatives alone.

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open SkewGluing SkewRestorationClock SkewRestorationClock.Ribbon SkewRestorationClock.Domino
  PowerSeries Matrix

theorem ribbonSelInclNonspanning : RibbonSelInclNonspanning := by
  classical
  intro F χ p hχ hF hD r PF v hFeq PH hS M' hM' hw0 hwpos hm hns
  obtain ⟨CF, IF, CH, IH, hF0, hH0, -⟩ := span_head_boards PF PH hS hm
  obtain ⟨eF, heF⟩ := exists_sorted_pairing (padded_card_eq hF0)
  obtain ⟨eH, heH⟩ := exists_sorted_pairing (padded_card_eq hH0)
  exact ribbonSelIncl_of_cases_gen4 hχ hF hD PF PH v hFeq hS hm hwpos hM' hw0 hns hF0 hH0 eF eH heF
    (padded_col_le_row hF0 eF heF) heH (padded_col_le_row hH0 eH heH) (t := 1) le_rfl
    (by have := hχ.span_data hF; omega)

/-- **`RibbonSelIncl` from the width-zero and the spanning alternatives alone.** -/
theorem ribbonSelIncl_of_alternatives_final (h0 : RibbonSelInclWidthZero)
    (hsp : RibbonSelInclSpanning) : RibbonSelIncl := by
  classical
  intro F χ p hχ hF hD r PF v hFeq PH hS M' hM' hw0
  by_cases hw : χ.ω.width = 0
  · exact h0 F χ p hχ hF hD PF v hFeq PH hS hM' hw0 hw
  have hwpos : 0 < χ.ω.width := Nat.pos_of_ne_zero hw
  have hm : Prof.span PH = Prof.span PF := by
    have hsp' : SkewGluing.span PF.cells = SkewGluing.span PH.cells :=
      span_eq_of_cellSchur_eq PF.isConnectedSkew_cells PH.isConnectedSkew_cells
        (by rw [cellSchur_cells, cellSchur_cells]; exact hS)
    have h1 := Prof.span_cells (P := PF)
    have h2 := Prof.span_cells (P := PH)
    unfold Prof.span
    omega
  by_cases hns : NoSpanMate PF PH hm p χ.ω.width (span χ.D)
  swap
  · exact hsp F χ p hχ hF hD PF v hFeq PH hS hM' hw0 hwpos hm hns
  exact ribbonSelInclNonspanning F χ p hχ hF hD PF v hFeq PH hS hM' hw0 hwpos hm hns

end SkewRestorationClock.Operators
