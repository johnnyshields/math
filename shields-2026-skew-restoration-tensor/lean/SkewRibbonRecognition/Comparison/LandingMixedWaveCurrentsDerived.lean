-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Comparison/LandingMixedWaveCurrentsDerived.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Comparison/LandingMixedWaveCurrentsDerived.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Comparison/LandingMixedWaveCurrentsDerived.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Comparison.LandingMixedWaveCurrentsMix
import SkewRibbonRecognition.Comparison.LandingMixed4Block

/-!
# `LandingMixedWaveCurrents`, derived

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:gradient` (`ph:mixed-whole-gradient`):
the effective current on every wave chart of the mixed landing at the first grade `μ` of the
keyed difference is a consequence of `mixed_landing_keyed_current_ok`, with no further input.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open SkewGluing Endpoints

variable {L : LandingData}

attribute [local instance] Classical.propDecidable

noncomputable local instance (priority := 2000) oreAlgLMD {ι : Type*} : Algebra ℚ (CoordField ι) :=
  OreLocalization.instAlgebra

noncomputable local instance fineAlgLMD (L : LandingData) :
    Algebra (CoordField (FineCoords L)) (CoordField (LandingCoords L)) := fineAlgebra L

/-- **`LandingMixedWaveCurrents` at the first grade, derived.** -/
theorem landingMixedWaveCurrents_of_first (hM : Mates L.E L.w L.Q) (hc : L.μ.case = .d) {s t : ℕ}
    (hph : L.μ.HasPhases (s : ℤ) (t : ℤ)) (hcurE : CurrentEq L)
    (σ : Fin (landingRows L).card)
    (hσ : listOf (landingColsMix L s t) (landingRows L).card σ = s) (μ : ℕ)
    (hlow : ∀ g < μ, ∀ j k : ℤ,
      gradeDiff g (cellProfile L.V).2 (cellProfile L.V').2 j k = 0) :
    LandingMixedWaveCurrents L s t μ σ := by
  have h := landingMixedWaveCurrents_ev hM hc hph hcurE σ hσ μ hlow
  unfold LandingMixedWaveCurrents keyedArrayMix
  simp only [aeval_graftMix_eval]
  exact h

end SkewRibbonRecognition.Comparison
