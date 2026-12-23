-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Children/SplThetaF1.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Children/SplThetaF1.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Children/SplThetaF1.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.MixedE2Decomp

/-!
# The order-one denominator response is minus the order-one residual coefficient

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:finite-block`: `F_{G_j} = -Θ_{j-δ}`.
For an outside `G` input `g` the fine response of order one is
`fineMixedF … 1 (inr g) = - [u^1] Θ_{g-δ}` (`fineMixedF_one_inr`), and, when `β = g - δ`, the
derivative `∂_j` of it is minus `∂_j [u^{0+1}] Θ_β` (`partial_fineMixedF_one_inr`), the
`τ₀ = 0` entry `e₀` of `Q1Entries` up to the sign.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open PowerSeries

variable {L : LandingData}

theorem fineMixedF_one_inr (t r : ℕ) (δ : ℤ) {k : ℕ} (B₀ C₀ : Fin k → ℤ) (σ : Fin k)
    (g : OutsideG L.μ.E L.μ.width) :
    fineMixedF L t r δ B₀ C₀ σ 1 (Sum.inr g) =
      -PowerSeries.coeff 1 (mixedTheta (alphabet (fineH L t)) r B₀ C₀ σ
        ((inPos L (Sum.inr g) : ℤ) - δ)) := by
  unfold fineMixedF coeffZ mixedKindF
  simp [inKind, mixedFG]

theorem partial_fineMixedF_one_inr (t r : ℕ) (δ : ℤ) {k : ℕ} (B₀ C₀ : Fin k → ℤ) (σ : Fin k)
    (g : OutsideG L.μ.E L.μ.width) (β : ℕ) (hβ : (β : ℤ) = (inPos L (Sum.inr g) : ℤ) - δ)
    (j : OutIn L) :
    partialField (inFine L j) (fineMixedF L t r δ B₀ C₀ σ 1 (Sum.inr g)) =
      -partialField (inFine L j) (PowerSeries.coeff (0 + 1)
        (mixedTheta (alphabet (fineH L t)) r B₀ C₀ σ (β : ℤ))) := by
  rw [fineMixedF_one_inr, ← hβ, map_neg]

end SkewRibbonRecognition.Comparison
