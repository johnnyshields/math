-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Comparison/SplEndpointChain.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Comparison/SplEndpointChain.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Comparison/SplEndpointChain.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Comparison.SplEndpointL1
import SkewRibbonRecognition.Comparison.SplHPG2
import SkewRibbonRecognition.Comparison.SplHNonzero

/-!
# The endpoint splice scalar from the row-value inputs

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:endpoint-splice`: at every endpoint
landing, the four coefficient identities (`endpointS_of_chart`, `endpointL1_of_mates`,
`endpointLv_of_inputs`, `endpointL2_of_mates`) form `EndpointParts`, hence the skew zero equation,
the tail identity, and with the returned low equation `EndpointSpliceScalar`
(`endpointSpliceScalar_of_chain`).

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonRecognition.Comparison Endpoints

/-- **`EndpointParts` at an endpoint landing.** -/
theorem endpointParts_of_inputs {n : ℕ} {F H : Diagram} {χ ψ : Chart} {L : LandingData}
    (hy : EndpointHyp L) (hCE : CurrentEq L) (hI : 0 < L.w → RowValueInputs L)
    (hH : LandingHNonzero L L.μ.width) : EndpointParts L := by
  obtain ⟨O, -⟩ := hy.upper
  have hc := endpoint_case_a L hy
  have hW := endpoint_nonempty L hy
  exact ⟨endpointS_of_chart O hCE hc hW hy.contacts hy.w_lt hH,
    endpointL1_of_mates O hc hW hy.contacts hy.w_lt,
    endpointLv_of_inputs hc hW hy.contacts hI hy.w_lt,
    endpointL2_of_mates O hc hW hy.contacts hy.w_lt⟩

/-- **`EndpointSpliceScalar` from the row-value inputs, the current equality and
`LandingHNonzero`.** -/
theorem endpointSpliceScalar_of_chain
    (hI : ∀ (n : ℕ) (F H : Diagram) (χ ψ : Chart) (L : LandingData), BranchCtx n F H χ ψ L →
      EndpointHyp L → 0 < L.w → RowValueInputs L)
    (hCE : ∀ (n : ℕ) (F H : Diagram) (χ ψ : Chart) (L : LandingData), BranchCtx n F H χ ψ L →
      EndpointHyp L → CurrentEq L)
    (hH : ∀ (n : ℕ) (F H : Diagram) (χ ψ : Chart) (L : LandingData), BranchCtx n F H χ ψ L →
      EndpointHyp L → LandingHNonzero L L.μ.width) : EndpointSpliceScalar :=
  endpointSpliceScalar_of_inputs
    (endpointTailIdentity_of_skewZero
      (endpointSkewZero_of_parts fun n F H χ ψ L hb hy =>
        endpointParts_of_inputs (n := n) (F := F) (H := H) (χ := χ) (ψ := ψ) hy
          (hCE n F H χ ψ L hb hy) (fun hw => hI n F H χ ψ L hb hy hw)
          (hH n F H χ ψ L hb hy)))
    (endpointLowEquation_of_inputs hI)

/-- **`EndpointSpliceScalar` where every endpoint landing is a half-turn pair in a branch whose
current equality holds.**  The remaining inputs are `hCE` and `hHT`. -/
theorem endpointSpliceScalar_of_halfTurn
    (hCE : ∀ (n : ℕ) (F H : Diagram) (χ ψ : Chart) (L : LandingData), BranchCtx n F H χ ψ L →
      EndpointHyp L → CurrentEq L)
    (hHT : ∀ (n : ℕ) (F H : Diagram) (χ ψ : Chart) (L : LandingData), BranchCtx n F H χ ψ L →
      EndpointHyp L → HalfTurnPair L) : EndpointSpliceScalar :=
  endpointSpliceScalar_of_chain
    (fun n F H χ ψ L hb hy hw =>
      (rowValueInputsMin_of_landing_halfTurn' hb (hCE n F H χ ψ L hb hy) (endpoint_case_a L hy)
        (endpoint_nonempty L hy) hy.contacts hy.w_lt (hHT n F H χ ψ L hb hy)).toInputs
        (endpoint_case_a L hy) (endpoint_nonempty L hy) hy.contacts hy.w_lt)
    hCE
    (fun n F H χ ψ L hb hy => landingHNonzero_of_halfTurn (hHT n F H χ ψ L hb hy) _)

end SkewRibbonRecognition
