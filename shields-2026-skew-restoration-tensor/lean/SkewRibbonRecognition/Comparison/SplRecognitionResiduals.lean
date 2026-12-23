-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Comparison/SplRecognitionResiduals.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Comparison/SplRecognitionResiduals.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Comparison/SplRecognitionResiduals.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Comparison.SplEndpointChain
import SkewRibbonRecognition.Children.RecognitionCurK
import SkewRibbonRecognition.Completion.HnzNonHalf
import SkewRibbonRecognition.Completion.LineDeckHalf

/-!
# `thm:recognition` with the endpoint splice scalar derived

`RecognitionResiduals` collects the hypotheses of the endpoint chain that are not yet theorems:
at every endpoint landing the current equality holds, and when the landing is not a half-turn pair
the row-value inputs hold.  `endpointSpliceScalar_of_residuals` derives `EndpointSpliceScalar` from
them and `LandingHNonzeroInputK`; `recognition_combined_curL` replaces the hypothesis
`EndpointSpliceScalar` of `recognition_combined_curK`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonRecognition.Comparison Endpoints

structure RecognitionResiduals : Prop where
  currentEq : ∀ (n : ℕ) (F H : Diagram) (χ ψ : Chart) (L : LandingData),
    BranchCtx n F H χ ψ L → EndpointHyp L → CurrentEq L
  nonHalfRowValue : ∀ (n : ℕ) (F H : Diagram) (χ ψ : Chart) (L : LandingData),
    BranchCtx n F H χ ψ L → EndpointHyp L → ¬ HalfTurnPair L → 0 < L.w → RowValueInputs L

theorem endpointSpliceScalar_of_residuals (R : RecognitionResiduals)
    (hH : LandingHNonzeroInputK) : EndpointSpliceScalar :=
  endpointSpliceScalar_of_chain
    (fun n F H χ ψ L hb hy hw => by
      by_cases hHT : HalfTurnPair L
      · exact (rowValueInputsMin_of_landing_halfTurn' hb (R.currentEq n F H χ ψ L hb hy)
          (endpoint_case_a L hy) (endpoint_nonempty L hy) hy.contacts hy.w_lt hHT).toInputs
          (endpoint_case_a L hy) (endpoint_nonempty L hy) hy.contacts hy.w_lt
      · exact R.nonHalfRowValue n F H χ ψ L hb hy hHT hw)
    (fun n F H χ ψ L hb hy => R.currentEq n F H χ ψ L hb hy)
    (fun n F H χ ψ L hb hy => by
      by_cases hHT : HalfTurnPair L
      · exact landingHNonzero_of_halfTurn hHT _
      · have hph' : L.μ.HasPhases (L.μ.width : ℤ) ((0 : ℕ) : ℤ) :=
          Or.inr ⟨endpoint_nonempty L hy, hy.contacts⟩
        exact hH n F H χ ψ L hb (R.currentEq n F H χ ψ L hb hy)
          L.μ.width 0 (endpoint_case_a L hy) hph' (LineTail.not_allKZero_of_nonHalf _ hHT))

theorem recognition_combined_curL (hΨ : OrdinaryMarkCofactorEq)
    (hAW : OrdinaryActiveWeight) (hTP : OrdinaryTerminalPair)
    (hH : LandingHNonzeroInputK) (R : RecognitionResiduals)
    (hM : MixedUpperEndpoint) (hPS : PrincipalStar)
    (hMFA : MixedFirstResponseA) (hMCA : MixedPrivateChildrenA) : Recognition :=
  recognition_combined_curK hΨ hAW hTP hH (endpointSpliceScalar_of_residuals R hH) hM hPS hMFA
    hMCA

end SkewRibbonRecognition
