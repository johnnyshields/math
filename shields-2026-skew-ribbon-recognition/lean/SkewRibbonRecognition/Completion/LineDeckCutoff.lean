/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonRecognition.Comparison.LandingStageC7Cutoff
import SkewRibbonRecognition.Completion.LineDeckHalf

/-!
# The cutoff statement from the first graded splice

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:gradient`: for a landing that is not
a half-turn pair, the first graded part of the cutoff-two current is nonzero, so the cutoff-two
weights `H_2` and `J_2` are both nonzero at every phase `s`.

* `landingNonHalfCutoff_of_nonHalfSplice`: `LandingNonHalfCutoff` from `LandingNonHalfSplice`.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

/-- **`LandingNonHalfCutoff` from the first graded splice**, uniformly in the phase. -/
theorem landingNonHalfCutoff_of_nonHalfSplice (h : LandingNonHalfSplice) :
    LandingNonHalfCutoff := by
  intro L s hNH
  obtain ⟨μ, hμ⟩ := h L hNH
  exact landingSomeCutoff_of_two (landing_H2_ne_zero_of_firstSplice s μ hμ)
    (landing_J2_ne_zero_of_firstSplice s μ hμ)

end SkewRibbonRecognition.Comparison
