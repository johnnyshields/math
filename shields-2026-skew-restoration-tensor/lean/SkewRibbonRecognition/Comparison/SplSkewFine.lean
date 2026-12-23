-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Comparison/SplSkewFine.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Comparison/SplSkewFine.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Comparison/SplSkewFine.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Comparison.SplSkew
import SkewRibbonRecognition.Comparison.SplEndpointLow

/-!
# The first-response sum of the fine block

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:endpoint-splice`: with
`F_1 = A x + b` (the definition of the intercept `fineB`) and `A` skew (`FineKilling.skew`), the
sum of the outside coordinates against the first responses is the sum against the intercepts:
`∑_o x_o F_{1,o} = ∑_o x_o b_o` (`fine_skew_sum`).

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

attribute [local instance] Classical.propDecidable

noncomputable local instance (priority := 2000) oreAlgSSF {ι : Type*} : Algebra ℚ (CoordField ι) :=
  OreLocalization.instAlgebra

variable {L : LandingData} {k : ℕ} {s t : ℕ} {δ : ℤ}

/-- **The skew first-response sum.** -/
theorem fine_skew_sum (B₀ C₀ : Fin k → ℤ) (hk : FineKilling L s t δ B₀ C₀) :
    ∑ o : OutIn L, coordElt (inFine L o) *
        fineF L t L.μ.period.toNat s δ B₀ C₀ 1 o
      = ∑ o : OutIn L, coordElt (inFine L o) * fineB t L.μ.period.toNat s δ B₀ C₀ o := by
  have := charZero_coordField (FineCoords L)
  refine skew_sum_response (fun i j => fineA t L.μ.period.toNat s δ B₀ C₀ i j)
    (fun i j => hk.skew i j) (fun o => coordElt (inFine L o))
    (fun o => fineB t L.μ.period.toNat s δ B₀ C₀ o)
    (fun o => fineF L t L.μ.period.toNat s δ B₀ C₀ 1 o) (fun o => ?_)
  unfold fineB
  ring

end SkewRibbonRecognition.Comparison
