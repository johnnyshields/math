-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/MixedFiniteBlockBranch.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/MixedFiniteBlockBranch.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/MixedFiniteBlockBranch.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.MixedShapeBranch

/-!
# The mixed finite block at a branch context

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:finite-block`, `ph:killing`: at a mixed
landing of a branch context with `CurrentEq`, the fine mixed responses `F_{n,i}` on the native
lists satisfy `F_M = 0`, `∂_x F_n = 0` for `2 ≤ n < M`, `F_1 = A x + b` with `A` skew and outside
constant.  The hypotheses are the mates of the branch context, the first grade, the effective
currents derived from `CurrentEq`, and the units `mixed_landing_units`.

* `mixedFiniteBlock_of_current`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonRecognition.Comparison

variable {n : ℕ} {F H : Diagram} {χ ψ : Chart} {L : LandingData} {s t : ℕ}

theorem mixedFiniteBlock_of_current (hb : BranchCtx n F H χ ψ L) (hcurE : CurrentEq L)
    (hc : L.μ.case = .d) (hph : L.μ.HasPhases (s : ℤ) (t : ℤ)) (σ : Fin (landingRows L).card)
    (hσ : listOf (landingColsMix L s t) (landingRows L).card σ = s) :
    (∀ i, fineMixedF L t L.μ.period.toNat L.δ (fun b => (natRows L b : ℤ))
      (fun c => (natColsMix L s t c : ℤ)) σ L.M i = 0) ∧
    (∀ m : ℤ, 2 ≤ m → m < L.M → ∀ i j, partialField (inFine L j)
      (fineMixedF L t L.μ.period.toNat L.δ (fun b => (natRows L b : ℤ))
        (fun c => (natColsMix L s t c : ℤ)) σ m i) = 0) ∧
    (∀ i j, partialField (inFine L j)
        (fineMixedF L t L.μ.period.toNat L.δ (fun b => (natRows L b : ℤ))
          (fun c => (natColsMix L s t c : ℤ)) σ 1 i)
      = -partialField (inFine L i)
        (fineMixedF L t L.μ.period.toNat L.δ (fun b => (natRows L b : ℤ))
          (fun c => (natColsMix L s t c : ℤ)) σ 1 j)) ∧
    (∀ i j k, partialField (inFine L k) (partialField (inFine L j)
      (fineMixedF L t L.μ.period.toNat L.δ (fun b => (natRows L b : ℤ))
        (fun c => (natColsMix L s t c : ℤ)) σ 1 i)) = 0) ∧
    (∀ i k, partialField (inFine L k)
      (fineMixedF L t L.μ.period.toNat L.δ (fun b => (natRows L b : ℤ))
          (fun c => (natColsMix L s t c : ℤ)) σ 1 i -
        ∑ j, partialField (inFine L j)
          (fineMixedF L t L.μ.period.toNat L.δ (fun b => (natRows L b : ℤ))
            (fun c => (natColsMix L s t c : ℤ)) σ 1 i) * coordElt (inFine L j)) = 0) := by
  obtain ⟨μ, hμ, hfirst⟩ := exists_first_grade L
  have hM : Mates L.E L.w L.Q := mates_of_ctx hb
  obtain ⟨hDu₀, hD₀⟩ := mixed_landing_units hc hph
  exact finiteBlock_mixed_landing hM hc hph σ hσ μ hμ hfirst hDu₀ hD₀
    (landingMixedWaveCurrents_of_first hM hc hph hcurE σ hσ μ hfirst)

end SkewRibbonRecognition
