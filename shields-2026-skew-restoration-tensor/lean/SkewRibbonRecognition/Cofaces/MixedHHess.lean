-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/MixedHHess.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/MixedHHess.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/MixedHHess.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.MixedFiniteBlockBranch

/-!
# The mixed first response is affine in the outside coordinates

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:killing`: at a mixed landing of a branch
context with `CurrentEq`, every second outside derivative of the first fine mixed response
`F_{1,o}` on the native lists vanishes.  This is the form `hHess` takes in the clock-freeness
statements; it is the Killing equation of `F_1` with its three cyclic versions.

* `hHess_mixed`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonRecognition.Comparison

variable {n : ℕ} {F H : Diagram} {χ ψ : Chart} {L : LandingData} {s t : ℕ}

theorem hHess_mixed (hb : BranchCtx n F H χ ψ L) (hcurE : CurrentEq L)
    (hc : L.μ.case = .d) (hph : L.μ.HasPhases (s : ℤ) (t : ℤ)) (σ : Fin (landingRows L).card)
    (hσ : listOf (landingColsMix L s t) (landingRows L).card σ = s) (o j : OutIn L) :
    ∀ j', partialField (inFine L j') (partialField (inFine L j)
      (fineMixedF L t L.μ.period.toNat L.δ (fun b => (natRows L b : ℤ))
        (fun c => (natColsMix L s t c : ℤ)) σ 1 o)) = 0 := fun j' =>
  (mixedFiniteBlock_of_current hb hcurE hc hph σ hσ).2.2.2.1 o j j'

end SkewRibbonRecognition
