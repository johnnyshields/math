-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Comparison/LandingStageC6Assembly.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Comparison/LandingStageC6Assembly.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Comparison/LandingStageC6Assembly.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Comparison.LandingStageC5Half

/-!
# The diagonal gradient equation of a landing, split at the half-turn

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:gradient`, `ph:first-grade`: the
first graded part of the cutoff-two current of a landing is nonzero.

* `LandingNonHalfSplice`: the single pair statement still needed, for a landing whose second
  coarse factor is not a translate of the half-turn of the first, a grade `μ` with
  `LandingFirstSplice L μ`.
* `landingFirstSplice_general`: `∃ μ, LandingFirstSplice L μ` for every landing, from the
  half-turn case (proved) and `LandingNonHalfSplice`.
* `landingGradientEq_general`: the diagonal gradient equation of every landing, conditional on
  `LandingNonHalfSplice` and the wave-transport data `T` alone.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open SkewGluing Endpoints Finset Matrix Polynomial SkewCofactorIndependence

/-- **The pair statement.**  For a landing whose second coarse factor is not a translate of the
half-turn of the first, the adjugate difference of the two zero-free cores has a first nonzero
grade `μ` at which the cell-splice difference is nonzero. -/
def LandingNonHalfSplice : Prop :=
  ∀ L : LandingData, ¬ HalfTurnPair L → ∃ μ, LandingFirstSplice L μ

theorem landingFirstSplice_general (hP : LandingNonHalfSplice) (L : LandingData) :
    ∃ μ, LandingFirstSplice L μ := by
  by_cases h : HalfTurnPair L
  · exact landingFirstSplice_of_halfTurn L h
  · exact hP L h

/-- **The diagonal gradient equation of a landing**, conditional on the pair statement. -/
theorem landingGradientEq_general (hP : LandingNonHalfSplice) {L : LandingData} {s t r v : ℕ}
    (hw : 0 ≤ L.μ.width) (σ : Fin (landingRows L).card)
    (d : WholeData L s t L.δ (listOf (landingRows L) (landingRows L).card)
      (listOf (landingColsOrd L t) (landingRows L).card) L.M)
    (B₀ C₀ : Fin (landingRows L).card → ℕ)
    (hB : ∀ b, (B₀ b : ℤ) = listOf (landingRows L) (landingRows L).card b)
    (hC : ∀ c, (C₀ c : ℤ) = listOf (landingColsOrd L t) (landingRows L).card c)
    (hr : r = L.μ.period.toNat) {Q β τ : ℕ} (D : RotSameData L s t r v B₀ C₀ Q β τ)
    (hτ : τ ≤ 1) (T : WaveTransports L s t r v B₀ C₀ Q β) :
    LandingGradientEq L s t σ := by
  obtain ⟨μ, hμ⟩ := landingFirstSplice_general hP L
  exact landingGradientEq_of_firstSplice hw σ d B₀ C₀ hB hC hr D hτ T μ hμ

end SkewRibbonRecognition.Comparison
