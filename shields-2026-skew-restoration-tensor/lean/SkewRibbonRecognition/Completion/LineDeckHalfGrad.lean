-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/LineDeckHalfGrad.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/LineDeckHalfGrad.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/LineDeckHalfGrad.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.LineDeckHalfCut
import SkewRibbonRecognition.Completion.LineDeckBranch
import SkewRibbonRecognition.Completion.LineDeckNoCur

/-!
# The gradient equation and pure `PG` of a half-turn pair, on the same finer chart

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:gradient`, positive case and the
all-`K_a = 0` branch of the negative and empty cases: `V' = V*` with the same finer chart.

* `landingGradientEq_of_halfTurn_nr`: `LandingGradientEq` for a half-turn pair, from
  `EmptyBaselineHyp` and the whole data alone.
* `landingPurePG_of_dichotomy_nr`: `LandingPurePG` from the dichotomy, with no `RotSameData`,
  `WaveTransportsRot` or `SelfData`.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open SkewGluing Endpoints

variable {L : LandingData}

/-- **The diagonal gradient equation of a half-turn pair, on the same finer chart.** -/
theorem landingGradientEq_of_halfTurn_nr {s t r v : ℕ} {B₀ C₀ : Fin (landingRows L).card → ℕ}
    {Q β τ : ℕ} (Hb : EmptyBaselineHyp L s t r v B₀ C₀ Q β τ) (hr : r = L.μ.period.toNat)
    (hw : 0 ≤ L.μ.width) (σ : Fin (landingRows L).card)
    (hB : ∀ b, (B₀ b : ℤ) = listOf (landingRows L) (landingRows L).card b)
    (hC : ∀ c, (C₀ c : ℤ) = listOf (landingColsOrd L t) (landingRows L).card c)
    (d : WholeData L s t L.δ (listOf (landingRows L) (landingRows L).card)
      (listOf (landingColsOrd L t) (landingRows L).card) L.M)
    (hτ : τ ≤ 1) (h : HalfTurnPair L) : LandingGradientEq L s t σ := by
  obtain ⟨μ, hμ⟩ := landingFirstSplice_of_halfTurn L h
  subst hr
  have h3 : 3 ≤ L.M := L.span_ge
  exact landingGradientEq_of_cutoffEq hw σ d B₀ C₀ hB hC β τ 2
    (fun o => by
      rcases o with p | g
      · exact empty_cutoff_numerator_halfTurn Hb h hτ p 2 (by omega) (by omega)
      · exact empty_cutoff_denominator_halfTurn Hb h hτ g 2 (by omega))
    (landing_H2_ne_zero_of_firstSplice s μ hμ) (landing_J2_ne_zero_of_firstSplice s μ hμ)

/-- **`LandingPurePG` from the dichotomy, with no rotated finer.**  When every `K_a` vanishes the
pair is a half-turn pair (`V' = V` being excluded), and the gradient equation of the half-turn
pair on the same chart gives pure `PG`; otherwise `LandingBranchI` is used. -/
theorem landingPurePG_of_dichotomy_nr {s t r v : ℕ} {B₀ C₀ : Fin (landingRows L).card → ℕ}
    {Q β τ : ℕ} (Hb : EmptyBaselineHyp L s t r v B₀ C₀ Q β τ) (hr : r = L.μ.period.toNat)
    (hw : 0 ≤ L.μ.width) (σ : Fin (landingRows L).card)
    (hB : ∀ b, (B₀ b : ℤ) = listOf (landingRows L) (landingRows L).card b)
    (hC : ∀ c, (C₀ c : ℤ) = listOf (landingColsOrd L t) (landingRows L).card c)
    (d : WholeData L s t L.δ (listOf (landingRows L) (landingRows L).card)
      (listOf (landingColsOrd L t) (landingRows L).card) L.M)
    (hk : FineKilling L s t L.δ (listOf (landingRows L) (landingRows L).card)
      (listOf (landingColsOrd L t) (landingRows L).card))
    (hτ : τ ≤ 1) (hI : LandingBranchI L s t σ) : LandingPurePG L s t σ :=
  landingPurePG_of_dichotomy' hw σ d hk
    (fun h => landingGradientEq_of_halfTurn_nr Hb hr hw σ hB hC d hτ h) hI

/-- **`OrdinaryShape` with no rotated finer.**  From the baseline data of the landing alone, the
wave current being derived and the half-turn case on the same chart. -/
theorem ordinaryShape_of_landing_nr {s t r v Q β τ : ℕ}
    (Hb : EmptyBaselineHyp L s t r v (natRows L) (natCols L t) Q β τ) (hτ : τ ≤ 1)
    (σ : Fin (landingRows L).card) (hI : LandingBranchI L s t σ) : OrdinaryShape L s t σ := by
  have hc := Hb.hc
  have hph : L.μ.HasPhases s t := Hb.hph
  have nl := natListFacts hc hph
  have hr : r = L.μ.period.toNat := by
    have := Hb.hr
    omega
  obtain ⟨μ, hμ, hfirst⟩ := exists_first_grade L
  have hcur := landingWaveCurrents_of_first Hb μ hfirst
  refine ordinaryShape_of_dichotomy Hb.o hc hph μ hμ hfirst hcur σ (fun h => ?_) hI
  have d := wholeData_ordinary_landing Hb.o hc hph μ hμ hfirst hcur
  exact landingGradientEq_of_halfTurn_nr Hb hr (Nat.zero_le _) σ nl.hB nl.hC d hτ h

end SkewRibbonRecognition.Comparison
