/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Operators/Tied2Alternatives.lean (nonspanning ribbon head inclusions (ribbonSelInclNonspanning))
import SkewRestorationClock.Domino.SelInclAssembly
import SkewRestorationClock.Operators.Tied2CasesGen2
import SkewRestorationClock.Operators.Tied2InstUnitWit

/-!
# `RibbonNonspanningInputs` is unsatisfiable; the replacement `RibbonNonspanningInputsPos`

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`prop:ribbon-outer`, `sec:heads`, `lem:unique-end`).

`Domino.RibbonNonspanningInputs` asks, for EVERY chart, mate and boards with no spanning internal head of
the mate, the owner of the terminal copy (`hown`), the owner of the terminal unit (`UnitInputs`) and the
equal start indicators at every local position (`UniqueEndInputs`).  The owners are orientations of the
mate: the half-turn of a mate is a mate, with the same source, and has the other owner.  So the statement is
refuted by the unit chart with the half-turn of its source as the mate (`not_ribbonNonspanningInputs`), and
the four theorems that take it as a hypothesis (`ribbonSelIncl_of_alternatives`, in `SelInclAssembly`,
`SpanningIncl`, `ZeroCornerChart`, `ZeroCornerAssembly`) have an inconsistent hypothesis.

`RibbonNonspanningInputsPos` asks only `OtherColorStartsPos` (the start indicators at `l != 0` of the other
colors of span `d`, in both readings of the mate, on the boards of the mate or of its half-turn): invariant
under the half-turn of the mate, satisfied at `twoChart` (`two_selfMate_witness`, `two_selIncl`), and for
the mate equal to the source (`otherPos_selfMate`).  `ribbonSelInclNonspanning_of_pos` is the nonspanning
case of `RibbonSelIncl` from it, with no owner input; `ribbonSelIncl_of_alternatives_pos` replaces
`ribbonSelIncl_of_alternatives`.

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open SkewGluing SkewRestorationClock SkewRestorationClock.Ribbon SkewRestorationClock.Domino
  PowerSeries Matrix

/-- **The inputs of the nonspanning case split at the head `1`, in the form that does not fix the owner**:
`OtherColorStartsPos` for the other colors of span `d`, on the boards of the mate (the signature in the turned
read) or of the half-turn (the signature in the plain read). -/
def RibbonNonspanningInputsPos : Prop :=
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

/-- **`RibbonSelIncl` when no internal head of the mate spans** (positive width). -/
def RibbonSelInclNonspanning : Prop :=
  ∀ (F : Diagram) (χ : Chart) (p : ℕ), IsProperLegalOfPitch χ p → χ.IsChartOf F → IsRibbon χ.D →
    ∀ {r : ℕ} (PF : Profile (r + 1)) (v : ℤ × ℤ), F = translate v PF.cells →
    ∀ (PH : Profile (r + 1)), PF.schur = PH.schur → ∀ {M' : ℕ}, span χ.D = M' + 1 →
    ∀ hw0 : 0 + (χ.ω.width + 1) ≤ Prof.span PH + 1, 0 < χ.ω.width →
    ∀ hm : Prof.span PH = Prof.span PF, NoSpanMate PF PH hm p χ.ω.width (span χ.D) →
      SelInclConcl PH χ.ω.width p M' hw0

theorem ribbonSelInclNonspanning_of_pos (hin : RibbonNonspanningInputsPos) :
    RibbonSelInclNonspanning := by
  classical
  intro F χ p hχ hF hD r PF v hFeq PH hS M' hM' hw0 hwpos hm hns
  obtain ⟨CF, IF, CH, IH, hF0, hH0, -⟩ := span_head_boards PF PH hS hm
  obtain ⟨eF, heF⟩ := exists_sorted_pairing (padded_card_eq hF0)
  obtain ⟨eH, heH⟩ := exists_sorted_pairing (padded_card_eq hH0)
  have hU := hin F χ p hχ hF hD PF v hFeq PH hS hwpos hm hns hF0 hH0 eF eH
  exact ribbonSelIncl_of_cases_gen2 hχ hF hD PF PH v hFeq hS hm hwpos hM' hw0 hns hF0 hH0 eF eH heF
    (padded_col_le_row hF0 eF heF) heH (padded_col_le_row hH0 eH heH) (t := 1) le_rfl
    (by have := hχ.span_data hF; omega) hU

/-- **`RibbonSelIncl` from the alternatives, with `RibbonNonspanningInputsPos`.** -/
theorem ribbonSelIncl_of_alternatives_pos (h0 : RibbonSelInclWidthZero) (hsp : RibbonSelInclSpanning)
    (hin : RibbonNonspanningInputsPos) : RibbonSelIncl := by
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
  exact ribbonSelInclNonspanning_of_pos hin F χ p hχ hF hD PF v hFeq PH hS hM' hw0 hwpos hm hns

end SkewRestorationClock.Operators
