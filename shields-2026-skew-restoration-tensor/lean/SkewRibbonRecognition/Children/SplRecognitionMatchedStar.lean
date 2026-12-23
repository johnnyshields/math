-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Children/SplRecognitionMatchedStar.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Children/SplRecognitionMatchedStar.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Children/SplRecognitionMatchedStar.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Children.SplRecognitionMatched
import SkewRibbonRecognition.Completion.GlobalScalarBranch

/-!
# The endpoint residuals from the principal star and the matched upper pair

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:gradient` and `rt:principal-star`:
the paper reduces to `V' = V*` by the principal star before the response calculation, so a
non-half pair never reaches the row-value inputs.

At an endpoint landing of a branch context off the main fiber whose original upper is empty or
ordinary, `globalScalar_of_branch` gives equal global contractions; `PrincipalStar` then gives `V'`
a translate of `V` or of its half-turn, the first is excluded by `L.ne`, so the landing is a
half-turn pair, and `CurrentEq` follows from the global scalars.

* `EndpointUpperOrd`: the two facts about an endpoint landing that the tree does not derive: the
  prescribed fiber fails, and the original upper `χ.ω` is empty or ordinary.
* `halfTurnPair_of_branch_star`: `HalfTurnPair L` from it and `PrincipalStar`.
* `recognition_residuals_of_star`: `RecognitionResiduals`; `nonHalfRowValue` holds because the
  hypothesis `¬ HalfTurnPair L` is contradictory.
* `recognition_combined_curLM'`: the headline with `R` replaced by `hPS` and `EndpointUpperOrd`.
* `upper_unmixed_of_endpoint`: `χ.ω` is unmixed at an endpoint landing, from `MixedUpperEndpoint`.
* `endpointUpperOrd_of`, `recognition_combined_curLM''`: `EndpointUpperOrd` from `MixedUpperEndpoint` and
  `EndpointOffMain`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonRecognition.Comparison Endpoints

/-- At every endpoint landing of a branch context the prescribed fiber fails and the original
upper mark is empty or ordinary.  The case of `χ.ω` is a field of `MarkedInner` tied to the finer
only through legality, so this is not derived from `EndpointHyp.upper`, which names an unmixed
upper mark that need not be `χ.ω`. -/
def EndpointUpperOrd : Prop :=
  ∀ (n : ℕ) (F H : Diagram) (χ ψ : Chart) (L : LandingData), BranchCtx n F H χ ψ L →
    EndpointHyp L → ¬ MainFiber H χ ∧ (χ.ω.W = ∅ ∨ (χ.ω.W.Nonempty ∧ ¬ χ.ω.case.IsMixed))

/-- **An endpoint landing has an unmixed chart upper**, from the endpoint clause of
`ph:mixed-upper-sign` (`MixedUpperEndpoint`): a mixed `χ.ω` at `s = v`, `t = 0`, `δ > 0` is
impossible. -/
theorem upper_unmixed_of_endpoint (hM : MixedUpperEndpoint) {n : ℕ} {F H : Diagram}
    {χ ψ : Chart} {L : LandingData} (hb : BranchCtx n F H χ ψ L) (hy : EndpointHyp L) :
    ¬ χ.ω.case.IsMixed := fun hmix =>
  hM n F H χ ψ L hb (endpoint_nonempty L hy) (endpoint_case_a L hy) hy.contacts
    (by have : L.δ = (L.μ.width : ℤ) - L.w := rfl; have := hy.w_lt; omega) hmix

/-- The empty-or-ordinary clause of `EndpointUpperOrd` from `¬ χ.ω.case.IsMixed`. -/
theorem upper_ordinary_of_unmixed {χ : Chart} (h : ¬ χ.ω.case.IsMixed) :
    χ.ω.W = ∅ ∨ (χ.ω.W.Nonempty ∧ ¬ χ.ω.case.IsMixed) := by
  by_cases hW : χ.ω.W = ∅
  · exact Or.inl hW
  · exact Or.inr ⟨Finset.nonempty_iff_ne_empty.mpr hW, h⟩

/-- At an endpoint landing the prescribed fiber fails.  This is not part of `BranchCtx`: it is the
other branch of the `rt:preprocessing` dichotomy `MainFiber H χ ∨ ∃ L, …`, so it is available
wherever a landing is taken from that dichotomy, but not from `BranchCtx` and `EndpointHyp`. -/
def EndpointOffMain : Prop :=
  ∀ (n : ℕ) (F H : Diagram) (χ ψ : Chart) (L : LandingData), BranchCtx n F H χ ψ L →
    EndpointHyp L → ¬ MainFiber H χ

/-- **`EndpointUpperOrd` from `MixedUpperEndpoint` and the off-main-fiber clause.** -/
theorem endpointUpperOrd_of (hM : MixedUpperEndpoint) (hO : EndpointOffMain) :
    EndpointUpperOrd := fun n F H χ ψ L hb hy =>
  ⟨hO n F H χ ψ L hb hy, upper_ordinary_of_unmixed (upper_unmixed_of_endpoint hM hb hy)⟩

/-- **An endpoint landing off the main fiber with an empty or ordinary upper is a half-turn pair**,
from the principal star. -/
theorem halfTurnPair_of_branch_star (hPS : PrincipalStar) {n : ℕ} {F H : Diagram} {χ ψ : Chart}
    {L : LandingData} (hb : BranchCtx n F H χ ψ L) (hy : EndpointHyp L) (hmf : ¬ MainFiber H χ)
    (hup : χ.ω.W = ∅ ∨ (χ.ω.W.Nonempty ∧ ¬ χ.ω.case.IsMixed)) : HalfTurnPair L := by
  have hG := globalScalar_of_branch hb hmf hup
  rcases hPS L (endpoint_nonempty L hy) (endpoint_case_a L hy) hy.w_lt hG with ⟨t, ht⟩ | h2
  · exact absurd ht (L.ne t)
  · exact h2

theorem recognition_residuals_of_star (hPS : PrincipalStar) (hU : EndpointUpperOrd) :
    RecognitionResiduals where
  currentEq := fun n F H χ ψ L hb hy =>
    currentEq_of_globalScalar_eq L
      (globalScalar_of_branch hb (hU n F H χ ψ L hb hy).1 (hU n F H χ ψ L hb hy).2)
  nonHalfRowValue := fun n F H χ ψ L hb hy hnh _ =>
    absurd (halfTurnPair_of_branch_star hPS hb hy (hU n F H χ ψ L hb hy).1
      (hU n F H χ ψ L hb hy).2) hnh

theorem recognition_combined_curLM' (hΨ : OrdinaryMarkCofactorEq)
    (hAW : OrdinaryActiveWeight) (hTP : OrdinaryTerminalPair)
    (hH : LandingHNonzeroInputK) (hU : EndpointUpperOrd)
    (hM : MixedUpperEndpoint) (hPS : PrincipalStar)
    (hMFA : MixedFirstResponseA) (hHT : MixedPrivateChildrenHT) (hMU : MatchedBranch) :
    Recognition :=
  recognition_combined_curLM hΨ hAW hTP hH (recognition_residuals_of_star hPS hU) hM hPS
    hMFA hHT hMU

/-- The headline with the chart upper discharged by `hM`; the only input left from
`EndpointUpperOrd` is `EndpointOffMain`. -/
theorem recognition_combined_curLM'' (hΨ : OrdinaryMarkCofactorEq)
    (hAW : OrdinaryActiveWeight) (hTP : OrdinaryTerminalPair)
    (hH : LandingHNonzeroInputK) (hO : EndpointOffMain)
    (hM : MixedUpperEndpoint) (hPS : PrincipalStar)
    (hMFA : MixedFirstResponseA) (hHT : MixedPrivateChildrenHT) (hMU : MatchedBranch) :
    Recognition :=
  recognition_combined_curLM' hΨ hAW hTP hH (endpointUpperOrd_of hM hO) hM hPS hMFA hHT hMU

end SkewRibbonRecognition
