/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/SelInclGen2.lean (dependency closure of the cell admission)
import SkewRestorationClock.Domino.SelInclFree
import SkewRestorationClock.Operators.Tied2CasesGen2

/-!
# `RibbonSelIncl` with the largest-once branch input of `ribbonSelIncl_of_cases_gen2`

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`prop:ribbon-outer`, `sec:heads`, `lem:unique-end`).

`RibbonOne` of `SelInclFree` is false (`Domino.not_ribbonOne`, at `twoChart`), so
`ribbonSelIncl_of_alternatives_free` and `ribbonSelIncl_of_swap_free` carry an unsatisfiable
hypothesis.
The replacement is the input `hU` of `ribbonSelIncl_of_cases_gen2` at the head `1`, stated here as
`RibbonLargestOnceInputs`: for the color `s` of the largest signature, the other colors of span `d`
that start at a nonzero local position of an internal head have constant start indicators
(`OtherColorStartsPos`), on the mate boards or on the half-turn.

* `ribbonSelIncl_of_alternatives_gen2`: `RibbonSelIncl` from width zero, the spanning alternative
and
  `RibbonLargestOnceInputs`;
* `ribbonSelIncl_of_swap_gen2`: from `RibbonSwap`, `RibbonSplitRest` and `RibbonLargestOnceInputs`.

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon
  SkewRestorationClock.Words PowerSeries Matrix

/-- **The input `hU` of the largest-once branch at the head `1`**, on the boards of the chart. -/
def RibbonLargestOnceInputs : Prop :=
  ∀ (F : Diagram) (χ : Chart) (p : ℕ), IsProperLegalOfPitch χ p → χ.IsChartOf F → IsRibbon χ.D →
    ∀ {r : ℕ} (PF : Profile (r + 1)) (v : ℤ × ℤ), F = translate v PF.cells →
    ∀ (PH : Profile (r + 1)), PF.schur = PH.schur → 0 < χ.ω.width →
    ∀ hm : Prof.span PH = Prof.span PF, NoSpanMate PF PH hm p χ.ω.width (span χ.D) →
    ∀ {CF IF CH IH : Finset (Fin (Prof.span PF + 1))}
      (_ : IsPaddedInverse (mulMat (Prof.span PF) jtSeries) (Prof.properPaddedInverse PF) CF IF)
      (_ : IsPaddedInverse (mulMat (Prof.span PF) jtSeries) (hm ▸ Prof.properPaddedInverse PH) CH
        IH) (eF : CF ≃ IF) (eH : CH ≃ IH),
    ∀ (s : Lambda) (d : ℕ), Prime s → 0 < d → d ≤ χ.ω.width → ColorSpan s d →
      (∀ d', d < d' → d' ≤ χ.ω.width →
        ¬ ReadSig (Prof.properPaddedInverse PF) (1 * p) d' ∧
          ¬ ReadSig (antiT (Prof.properPaddedInverse PF)) (1 * p) d') →
      (∀ j, 1 ≤ j → j < span χ.D →
        startInd (startsColor eF s) p j 0 + startInd (startsColor (turnPair eF) s) p j 0 = 1) →
      (1 * p ∉ startsColor eF s → OtherColorStartsPos eF eH s p χ.ω.width (span χ.D) d) ∧
      (1 * p ∈ startsColor eF s → ∀ R : RotBoards PF PH hm,
        OtherColorStartsPos R.eF R.eH s p χ.ω.width (span χ.D) d)

/-- **`RibbonSelIncl` from width zero, the spanning alternative and `RibbonLargestOnceInputs`.** -/
theorem ribbonSelIncl_of_alternatives_gen2 (h0 : RibbonSelInclWidthZero)
    (hsp : RibbonSelInclSpanning) (hin : RibbonLargestOnceInputs) : RibbonSelIncl := by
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
  exact ribbonSelIncl_of_cases_gen2 hχ hF hD PF PH v hFeq hS hm hwpos hM' hw0 hns hF0 hH0 eF eH
    heF (padded_col_le_row hF0 eF heF) heH (padded_col_le_row hH0 eH heH) (t := 1) le_rfl
    (by omega) (hin F χ p hχ hF hD PF v hFeq PH hS hwpos hm hns hF0 hH0 eF eH)

/-- **`RibbonSelIncl` from the matching of the reference, the rest of the identities and
`RibbonLargestOnceInputs`.** -/
theorem ribbonSelIncl_of_swap_gen2 (hs : RibbonSwap) (hr : RibbonSplitRest)
    (hin : RibbonLargestOnceInputs) : RibbonSelIncl :=
  ribbonSelIncl_of_alternatives_gen2 ribbonSelInclWidthZero
    (ribbonSelInclSpanning_of_zeroCorner (ribbonZeroCornerIncl_of_splitIds
      (ribbonSplitIds_of_swap hs hr))) hin

end SkewRestorationClock.Domino
