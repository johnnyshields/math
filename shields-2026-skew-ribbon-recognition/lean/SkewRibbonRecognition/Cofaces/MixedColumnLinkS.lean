/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonRecognition.Cofaces.ResponseCoface

/-!
# The mixed column link, restricted to the range where the column equation holds

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:zero-matrix`.  At a mixed landing with
Q-index `N + δ - g` in `(v, N)` and absent column `d = g - δ`, the identity `-[u¹]Θ_d = η Q_{N-d}` holds when `t = 0` or
`d > v`, and the response is not independent of the outside coordinates when `t > 0` and `d ≤ v`.

* `MixedColumnLinkS`: the column equations in the range `t = 0 ∨ d > v`.
* `MixedColumnLinkW`: an outside-constant response with `t > 0` and `d ≤ v` does not occur.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing Comparison SkewCoframeRigidity SkewCoframeRigidity.Coframe
open SkewCoframeRigidity.FixedCap

/-- **`ph:zero-matrix`, strong case.**  The column equation, for `t = 0` or a column above the
width. -/
def MixedColumnLinkS : Prop :=
  ∀ (n : ℕ) (F H : Diagram) (χ ψ : Chart) (L : LandingData), BranchCtx n F H χ ψ L →
    L.μ.case = .d → 0 < L.w → ∀ s t : ℤ, L.μ.IsPhases s t →
    ∀ σ : Fin (landingRows L).card,
      listOf (landingColsMix L s.toNat t.toNat) (landingRows L).card σ = s →
      ∀ g : OutsideG L.μ.E L.μ.width, (L.μ.width : ℤ) < (span L.μ.E : ℤ) + L.δ - g.val →
        (span L.μ.E : ℤ) + L.δ - g.val < span L.μ.E →
        (t = 0 ∨ (L.μ.width : ℤ) < g.val - L.δ) →
        OutsideConstant L s.toNat t.toNat σ (.inr g) →
        ZeroMatrixEquation (cellProfile L.μ.E).2 L.μ.width L.δ g.val

/-- **`ph:zero-matrix`, weak case.**  At `t > 0` and a column `d = g - δ ≤ v` the response depends on an
outside coordinate. -/
def MixedColumnLinkW : Prop :=
  ∀ (n : ℕ) (F H : Diagram) (χ ψ : Chart) (L : LandingData), BranchCtx n F H χ ψ L →
    L.μ.case = .d → 0 < L.w → ∀ s t : ℤ, L.μ.IsPhases s t → 0 < t →
    ∀ σ : Fin (landingRows L).card,
      listOf (landingColsMix L s.toNat t.toNat) (landingRows L).card σ = s →
      ∀ g : OutsideG L.μ.E L.μ.width, (L.μ.width : ℤ) < (span L.μ.E : ℤ) + L.δ - g.val →
        (span L.μ.E : ℤ) + L.δ - g.val < span L.μ.E →
        g.val - L.δ ≤ (L.μ.width : ℤ) →
        ¬ OutsideConstant L s.toNat t.toNat σ (.inr g)

end SkewRibbonRecognition
