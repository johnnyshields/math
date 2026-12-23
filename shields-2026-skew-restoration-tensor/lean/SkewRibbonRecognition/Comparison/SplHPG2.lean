-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Comparison/SplHPG2.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Comparison/SplHPG2.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Comparison/SplHPG2.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Comparison.SplHPG
import SkewRibbonRecognition.Comparison.SplHNonzero
import SkewRibbonRecognition.Comparison.SplPureBlocks2
import SkewRibbonRecognition.Comparison.SplPureBlocks
import SkewRibbonRecognition.Completion.LineDeckRotData
import SkewRibbonRecognition.Completion.LineDeckWaveCur
import SkewRibbonRecognition.Comparison.ClippedWaveLanding

/-!
# `RowValueInputsMin` from the landing alone

In the half-turn branch the grade `μ`, the wave currents, the empty baseline, the denominator
currents, the whole data, the killing relations and the pure `PP`/`GG` blocks are all produced from
the branch context and the landing (`exists_first_grade`, `landingWaveCurrents_of_first`,
`emptyBaselineHyp_of_current`, `denWaveCurrent_of_empty`, `wholeData_ordinary_landing`,
`fineKilling_ordinary_landing`, `fineA_PP_zero_ordinary`, `fineA_GG_zero_ordinary`).  `LandingHNonzero` follows from the half-turn pair (`landingHNonzero_of_halfTurn`).  No row index is used.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonRecognition.Comparison Endpoints

variable {n : ℕ} {F H : Diagram} {χ ψ : Chart} {L : LandingData}

/-- **`RowValueInputsMin` in the half-turn branch**, from the branch context, the case-(a) facts,
the contact phases, `L.w < v`, and nothing else. -/
theorem rowValueInputsMin_of_landing_halfTurn' (hb : BranchCtx n F H χ ψ L) (hcurE : CurrentEq L)
    (hc : L.μ.case = .a) (hW : L.μ.W.Nonempty)
    (hph : L.μ.IsPhases (L.μ.width : ℤ) 0) (hwv : L.w < L.μ.width) (hHT : HalfTurnPair L) :
    RowValueInputsMin L := by
  classical
  have hph' : L.μ.HasPhases (L.μ.width : ℤ) ((0 : ℕ) : ℤ) := Or.inr ⟨hW, hph⟩
  obtain ⟨μ, hμ, hfirst⟩ := exists_first_grade L
  have Hb := emptyBaselineHyp_of_current (originalMark_of_branch hb) hcurE
    hc hph'
  have hcur : LandingWaveCurrents L L.μ.width 0 μ := landingWaveCurrents_of_first Hb μ hfirst
  have o := originalMark_of_branch hb
  have d := wholeData_ordinary_landing o hc hph' μ hμ hfirst hcur
  have hk := fineKilling_ordinary_landing o hc hph' μ hμ hfirst hcur
  obtain ⟨hPP, hGG⟩ := fineA_PPGG_zero_ordinary Hb d hk (landingHNonzero_of_halfTurn hHT _)
  exact rowValueInputsMin_of_landing_halfTurn hb hcurE hc hW hph hwv hHT μ hμ hfirst hcur hPP hGG

end SkewRibbonRecognition
