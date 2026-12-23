/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/SelInclFree.lean (dependency closure of the cell admission)
import SkewRestorationClock.Domino.ZeroCornerAssembly
import SkewRestorationClock.Domino.SelInclWidthZero
import SkewRestorationClock.Operators.Tied2CasesFree2

/-!
# `RibbonSelIncl` with the owner inputs removed

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`prop:ribbon-outer`, `sec:heads`).

**`RibbonOne` is false** (`Domino.not_ribbonOne`, `Grid/RibbonOneFalse`, counterexample
`twoChart`), so
`ribbonSelIncl_of_alternatives_free` and `ribbonSelIncl_of_swap_free` below have an unsatisfiable
hypothesis and are vacuous; the replacement is `SelInclGen2` (`RibbonLargestOnceInputs`).

`RibbonOne`: in the largest-once branch at the head `1` (no internal head of the mate spans), the
largest signature span is not carried by both source reads.  `ribbonSelIncl_of_alternatives_free`:
`RibbonSelIncl` from width zero, the spanning alternative and `RibbonOne`; the nonspanning case
split is `ribbonSelIncl_of_cases_free2`.  `ribbonSelIncl_of_swap_free`: `RibbonSelIncl` from
`RibbonSwap`, `RibbonSplitRest` and `RibbonOne`.

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon
  SkewRestorationClock.Words PowerSeries Matrix

/-- **The largest signature is not carried by both source reads** (the input `hone` of the
largest-once branch, at the head `1`).  False: `Domino.not_ribbonOne`. -/
def RibbonOne : Prop :=
  ∀ (F : Diagram) (χ : Chart) (p : ℕ), IsProperLegalOfPitch χ p → χ.IsChartOf F → IsRibbon χ.D →
    ∀ {r : ℕ} (PF : Profile (r + 1)) (v : ℤ × ℤ), F = translate v PF.cells →
    ∀ (PH : Profile (r + 1)), PF.schur = PH.schur → 0 < χ.ω.width →
    ∀ hm : Prof.span PH = Prof.span PF, NoSpanMate PF PH hm p χ.ω.width (span χ.D) →
    ∀ d : ℕ, 0 < d → d ≤ χ.ω.width →
      (∀ d', d < d' → d' ≤ χ.ω.width →
        ¬ ReadSig (Prof.properPaddedInverse PF) (1 * p) d' ∧
          ¬ ReadSig (antiT (Prof.properPaddedInverse PF)) (1 * p) d') →
      ¬ (ReadSig (Prof.properPaddedInverse PF) (1 * p) d ∧
        ReadSig (antiT (Prof.properPaddedInverse PF)) (1 * p) d)

/-- **`RibbonSelIncl` from width zero, the spanning alternative and `RibbonOne`.**  Vacuous:
`RibbonOne` is false (`Domino.not_ribbonOne`). -/
theorem ribbonSelIncl_of_alternatives_free (h0 : RibbonSelInclWidthZero)
    (hsp : RibbonSelInclSpanning) (hone : RibbonOne) : RibbonSelIncl := by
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
  obtain ⟨-, -, hM2, -, -⟩ := chart_loss_data hχ hF PF PH v hFeq hS hm
  obtain ⟨CF, IF, CH, IH, hF0, hH0, -⟩ := span_head_boards PF PH hS hm
  obtain ⟨eF, heF⟩ := exists_sorted_pairing (padded_card_eq hF0)
  obtain ⟨eH, heH⟩ := exists_sorted_pairing (padded_card_eq hH0)
  exact ribbonSelIncl_of_cases_free2 hχ hF hD PF PH v hFeq hS hm hwpos hM' hw0 hns hF0 hH0 eF eH
    heF (padded_col_le_row hF0 eF heF) heH (padded_col_le_row hH0 eH heH) (t := 1) le_rfl
    (by omega) (hone F χ p hχ hF hD PF v hFeq PH hS hwpos hm hns)

/-- **`RibbonSelIncl` from the matching of the reference, the rest of the identities and
`RibbonOne`.**  Vacuous: `RibbonOne` is false (`Domino.not_ribbonOne`); use
`ribbonSelIncl_of_swap_gen2`. -/
theorem ribbonSelIncl_of_swap_free (hs : RibbonSwap) (hr : RibbonSplitRest) (hone : RibbonOne) :
    RibbonSelIncl :=
  ribbonSelIncl_of_alternatives_free ribbonSelInclWidthZero
    (ribbonSelInclSpanning_of_zeroCorner (ribbonZeroCornerIncl_of_splitIds
      (ribbonSplitIds_of_swap hs hr))) hone

end SkewRestorationClock.Domino
