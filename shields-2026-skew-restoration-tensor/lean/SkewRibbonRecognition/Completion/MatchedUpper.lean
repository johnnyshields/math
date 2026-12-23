-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/MatchedUpper.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/MatchedUpper.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/MatchedUpper.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.BranchInputs
import SkewRibbonRecognition.Completion.ActivationProofs10Main

/-!
# The matched upper pair of a landing

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `rt:preprocessing` ("with the same actual
full upper mark and the same actual domino selector on `E, U`") and `ph:activation` ("at the
matched narrow upper comparison in `ph:landing`").

`Preprocessing` records only the landing data, the mark width `w` and the relations of `LandsOn`;
the matched pair of upper marks is the one clause of the paper's statement it drops.
`MatchedUpper L` is that clause: legal marks `ω` on `E` and `ω'` on `U` of the original width, with
the same upper overlap and attachment case, equal two-copy Schur functions, and no empty upper
over a mixed finer.  `MatchedPreprocessing` is the statement of `rt:preprocessing` carrying it.

* `currentEq_of_matched`: `ph:current` from the matched pair.
* `preprocessing_of_matched`: `MatchedPreprocessing` implies `Preprocessing`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonRecognition.Comparison

/-- The matched narrow upper comparison of a landing. -/
def MatchedUpper (L : LandingData) : Prop := ∃ ω ω' : MarkedInner, ActivationHyp' L ω ω'

/-- **`rt:preprocessing` with the matched upper pair of its statement.** -/
def MatchedPreprocessing : Prop :=
  ∀ (n : ℕ) (F H : Diagram) (χ ψ : Chart), OriginalCharts n F H χ ψ → χ.period = ψ.period →
    RibbonWidth χ ψ → ∀ C : CommonFiner χ ψ,
      MainFiber H χ ∨ ∃ L : Comparison.LandingData, L.μ = C.μ ∧ ¬ LineInner L.μ ∧
        LandsOn χ ψ L ∧ L.E.card < n ∧ MatchedUpper L

theorem preprocessing_of_matched (h : MatchedPreprocessing) : Preprocessing :=
  fun n F H χ ψ hO hp hr C =>
    (h n F H χ ψ hO hp hr C).imp_right fun ⟨L, h1, h2, h3, h4, _⟩ => ⟨L, h1, h2, h3, h4⟩

theorem activationStatement_of_matched {L : LandingData} (h : MatchedUpper L) :
    ActivationStatement L :=
  let ⟨ω, ω', hω⟩ := h
  phActivation_proved' L ω ω' hω

/-- **`ph:current`** at the matched pair. -/
theorem currentEq_of_matched {L : LandingData} (h : MatchedUpper L) : CurrentEq L :=
  (activationStatement_of_matched h).1

end SkewRibbonRecognition
