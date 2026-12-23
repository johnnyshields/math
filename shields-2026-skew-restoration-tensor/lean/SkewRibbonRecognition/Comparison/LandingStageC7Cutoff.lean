-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Comparison/LandingStageC7Cutoff.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Comparison/LandingStageC7Cutoff.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Comparison/LandingStageC7Cutoff.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Comparison.LandingStageC6Assembly

/-!
# The diagonal gradient equation from any single cutoff

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:gradient`, equation
`ph:ordinary-gradient`: the curl step needs the cutoff equation at one cutoff `a` together with
`H_a ≠ 0` and `J_a ≠ 0`; the cutoff `a = 2` is not distinguished.  The cutoff equations hold at
every `1 ≤ a ≤ M` (`cutoffEquations_of_baselineJ`).

* `LandingSomeCutoff L s`: some cutoff `1 ≤ a ≤ M` has both `H_a` and `J_a` nonzero.
* `landingGradientEq_of_someCutoff`: `LandingGradientEq` from the baseline data, the wave
  transports and `LandingSomeCutoff`.
* `LandingNonHalfCutoff`: `LandingSomeCutoff` for every non-half-turn landing, a pair statement
  that asks the nonvanishing of the whole weights at some cutoff, not a graded cell splice.
* `landingGradientEq_general'`: `LandingGradientEq` for every landing, from the half-turn case
  (proved) and `LandingNonHalfCutoff`.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open SkewGluing Endpoints Finset Matrix Polynomial SkewCofactorIndependence PowerSeries

/-- Some cutoff has both nonvanishing weights `H_a` and `J_a` at the phase `s`. -/
def LandingSomeCutoff (L : LandingData) (s : ℕ) : Prop :=
  ∃ a : ℕ, 1 ≤ a ∧ a ≤ L.M ∧
    (∑ n ∈ Finset.Icc 2 L.M, cutoffWeight L s a n *
        PowerSeries.coeff (n - 1) (clockSeries L s)⁻¹ ≠ 0) ∧
    jacobiForm (landingArray L s)
      (fun l : ℤ => if 1 ≤ l then landingR L l.toNat else 0) L.M a ≠ 0

/-- **`ph:ordinary-gradient` at a landing from any one nonzero cutoff.** -/
theorem landingGradientEq_of_someCutoff {L : LandingData} {s t r v : ℕ}
    (hw : 0 ≤ L.μ.width) (σ : Fin (landingRows L).card)
    (d : WholeData L s t L.δ (listOf (landingRows L) (landingRows L).card)
      (listOf (landingColsOrd L t) (landingRows L).card) L.M)
    (B₀ C₀ : Fin (landingRows L).card → ℕ)
    (hB : ∀ b, (B₀ b : ℤ) = listOf (landingRows L) (landingRows L).card b)
    (hC : ∀ c, (C₀ c : ℤ) = listOf (landingColsOrd L t) (landingRows L).card c)
    (hr : r = L.μ.period.toNat) {Q β τ : ℕ} (D : RotSameData L s t r v B₀ C₀ Q β τ)
    (hτ : τ ≤ 1) (T : WaveTransports L s t r v B₀ C₀ Q β)
    (hcut : LandingSomeCutoff L s) : LandingGradientEq L s t σ := by
  subst hr
  obtain ⟨a, ha1, haM, hH, hJ⟩ := hcut
  exact landingGradientEq_of_cutoffEq hw σ d B₀ C₀ hB hC β τ a
    (fun o => cutoffEquations_of_baselineJ L D hτ T a ha1 haM o) hH hJ

/-- The cutoff-two nonvanishing is a special case of `LandingSomeCutoff`. -/
theorem landingSomeCutoff_of_two {L : LandingData} {s : ℕ}
    (hH : ∑ n ∈ Finset.Icc 2 L.M, cutoffWeight L s 2 n *
        PowerSeries.coeff (n - 1) (clockSeries L s)⁻¹ ≠ 0)
    (hJ : jacobiForm (landingArray L s)
      (fun l : ℤ => if 1 ≤ l then landingR L l.toNat else 0) L.M 2 ≠ 0) :
    LandingSomeCutoff L s :=
  ⟨2, by omega, by have h3 : 3 ≤ L.M := L.span_ge; omega, hH, hJ⟩

/-- **The replacement pair statement**: every non-half-turn landing has a cutoff with both
weights nonzero, at every phase. -/
def LandingNonHalfCutoff : Prop :=
  ∀ (L : LandingData) (s : ℕ), ¬ HalfTurnPair L → LandingSomeCutoff L s

/-- **The diagonal gradient equation of every landing**, from the half-turn case (proved) and the
weaker pair statement `LandingNonHalfCutoff` alone. -/
theorem landingGradientEq_general' (hP : LandingNonHalfCutoff)
    {L : LandingData} {s t r v : ℕ}
    (hw : 0 ≤ L.μ.width) (σ : Fin (landingRows L).card)
    (d : WholeData L s t L.δ (listOf (landingRows L) (landingRows L).card)
      (listOf (landingColsOrd L t) (landingRows L).card) L.M)
    (B₀ C₀ : Fin (landingRows L).card → ℕ)
    (hB : ∀ b, (B₀ b : ℤ) = listOf (landingRows L) (landingRows L).card b)
    (hC : ∀ c, (C₀ c : ℤ) = listOf (landingColsOrd L t) (landingRows L).card c)
    (hr : r = L.μ.period.toNat) {Q β τ : ℕ} (D : RotSameData L s t r v B₀ C₀ Q β τ)
    (hτ : τ ≤ 1) (T : WaveTransports L s t r v B₀ C₀ Q β) :
    LandingGradientEq L s t σ := by
  by_cases h : HalfTurnPair L
  · exact landingGradientEq_of_halfTurn hw σ d B₀ C₀ hB hC hr D hτ T h
  · exact landingGradientEq_of_someCutoff hw σ d B₀ C₀ hB hC hr D hτ T (hP L s h)

end SkewRibbonRecognition.Comparison
