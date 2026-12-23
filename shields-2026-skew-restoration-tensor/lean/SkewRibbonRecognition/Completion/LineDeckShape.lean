-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/LineDeckShape.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/LineDeckShape.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/LineDeckShape.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.LineDeckDichotomy
import SkewRibbonRecognition.Comparison.LandingEmptyShape
import SkewRibbonRecognition.Comparison.LandingFirstRespOrdinary

/-!
# The ordinary and empty shapes from the pure `PG` dichotomy

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:gradient`, `ph:killing`: the first
matrix of the actual chart is pure `PG`, skew and outside constant, with `F₁ - A x` outside
constant.  The input is the dichotomy of `ph:gradient` rather than a nonvanishing cutoff
`H_2, J_2` for every non-half-turn landing: when every `K_a` vanishes the landing is a half-turn
pair and the half-turn gradient equation applies, and otherwise `LandingBranchI` is used.

* `landingPurePG_of_dichotomy'`: `LandingPurePG` from a half-turn gradient equation and
  `LandingBranchI`.
* `ordinaryShape_of_dichotomy`: `OrdinaryShape` at a case-(a) landing.
* `ordinaryShape_of_landing_pg_rot`, `ordinaryShape_of_landing_signfree_pg_rot`,
  `emptyShape_of_landing_pg_rot`: the consumers over `RotSameData`, `EmptyRotSameData` and the
  clipped wave transports.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open SkewGluing Endpoints

variable {L : LandingData} {s t : ℕ}

/-- **The dichotomy**, with the half-turn gradient equation as input. -/
theorem landingPurePG_of_dichotomy' (hw : 0 ≤ L.μ.width) (σ : Fin (landingRows L).card)
    (d : WholeData L s t L.δ (listOf (landingRows L) (landingRows L).card)
      (listOf (landingColsOrd L t) (landingRows L).card) L.M)
    (hk : FineKilling L s t L.δ (listOf (landingRows L) (landingRows L).card)
      (listOf (landingColsOrd L t) (landingRows L).card))
    (hHalf : HalfTurnPair L → LandingGradientEq L s t σ)
    (hI : LandingBranchI L s t σ) : LandingPurePG L s t σ := by
  by_cases h : LineTail.LandingAllKZero L s
  · have hhalf : HalfTurnPair L := by
      rcases LineTail.coarse_of_allKZero h with ⟨t', ht⟩ | hr'
      · exact absurd ht (L.ne t')
      · exact hr'
    exact purePG_of_gradientEq hw σ d hk (hHalf hhalf)
  · exact hI h

/-- **`OrdinaryShape` at a case-(a) landing from the dichotomy.** -/
theorem ordinaryShape_of_dichotomy (o : OriginalMark L) (hc : L.μ.case = .a)
    (hph : L.μ.HasPhases (s : ℤ) (t : ℤ)) (μ : ℕ)
    (hμ : ∃ j k, gradeDiff μ (cellProfile L.V).2 (cellProfile L.V').2 j k ≠ 0)
    (hfirst : ∀ g < μ, ∀ j k, gradeDiff g (cellProfile L.V).2 (cellProfile L.V').2 j k = 0)
    (hcur : LandingWaveCurrents L s t μ) (σ : Fin (landingRows L).card)
    (hHalf : HalfTurnPair L → LandingGradientEq L s t σ)
    (hI : LandingBranchI L s t σ) : OrdinaryShape L s t σ := by
  have d := wholeData_ordinary_landing o hc hph μ hμ hfirst hcur
  have hk := fineKilling_ordinary_landing o hc hph μ hμ hfirst hcur
  exact ordinaryShape_of_purePG (Nat.zero_le _) σ d hk
    (landingPurePG_of_dichotomy' (Nat.zero_le _) σ d hk hHalf hI)

/-- **`OrdinaryShape` at an ordinary landing** over the clipped wave transports, from the
dichotomy and the first nonzero grade of the difference array. -/
theorem ordinaryShape_of_landing_pg_rot {r v Q β τ : ℕ}
    (D : RotSameData L s t r v (natRows L) (natCols L t) Q β τ) (hτ : τ ≤ 1)
    (T : WaveTransportsRot L s t r v (natRows L) (natCols L t) Q β) (μ : ℕ)
    (hμ : ∃ j k, gradeDiff μ (cellProfile L.V).2 (cellProfile L.V').2 j k ≠ 0)
    (hfirst : ∀ g < μ, ∀ j k, gradeDiff g (cellProfile L.V).2 (cellProfile L.V').2 j k = 0)
    (hcur : LandingWaveCurrents L s t μ) (σ : Fin (landingRows L).card)
    (hI : LandingBranchI L s t σ) : OrdinaryShape L s t σ := by
  have hc := D.H.hc
  have hph : L.μ.HasPhases s t := D.H.hph
  have nl := natListFacts hc hph
  have hr : r = L.μ.period.toNat := by
    have := D.H.hr
    omega
  refine ordinaryShape_of_dichotomy D.H.o hc hph μ hμ hfirst hcur σ (fun h => ?_) hI
  have d := wholeData_ordinary_landing D.H.o hc hph μ hμ hfirst hcur
  exact landingGradientEq_of_halfTurn_rot (Nat.zero_le _) σ d (natRows L) (natCols L t)
    nl.hB nl.hC hr D hτ T h

/-- **`OrdinaryShape` without the sign condition on `δ`** over the clipped wave transports. -/
theorem ordinaryShape_of_landing_signfree_pg_rot {r v Q β τ : ℕ}
    (D : EmptyRotSameData L s t r v (natRows L) (natCols L t) Q β τ) (hτ : τ ≤ 1)
    (T : WaveTransportsRot L s t r v (natRows L) (natCols L t) Q β) (μ : ℕ)
    (hμ : ∃ j k, gradeDiff μ (cellProfile L.V).2 (cellProfile L.V').2 j k ≠ 0)
    (hfirst : ∀ g < μ, ∀ j k, gradeDiff g (cellProfile L.V).2 (cellProfile L.V').2 j k = 0)
    (hcur : LandingWaveCurrents L s t μ) (σ : Fin (landingRows L).card)
    (hI : LandingBranchI L s t σ) : OrdinaryShape L s t σ := by
  have hc := D.H.hc
  have hph : L.μ.HasPhases s t := D.H.hph
  have nl := natListFacts hc hph
  have hr : r = L.μ.period.toNat := by
    have := D.H.hr
    omega
  refine ordinaryShape_of_dichotomy D.H.o hc hph μ hμ hfirst hcur σ (fun h => ?_) hI
  have d := wholeData_ordinary_landing D.H.o hc hph μ hμ hfirst hcur
  obtain ⟨μ', hμ'⟩ := landingFirstSplice_of_halfTurn L h
  exact empty_landingGradientEq_of_firstSplice (Nat.zero_le _) σ d (natRows L) (natCols L t)
    nl.hB nl.hC hr D hτ (T.toEmpty D) μ' hμ'

/-- **`OrdinaryShape` at an empty finer** over the clipped wave transports. -/
theorem emptyShape_of_landing_pg_rot {r v Q β τ : ℕ}
    (D : EmptyRotSameData L 0 0 r v (natRows L) (natCols L 0) Q β τ) (hτ : τ ≤ 1)
    (T : WaveTransportsRot L 0 0 r v (natRows L) (natCols L 0) Q β) (μ : ℕ)
    (hμ : ∃ j k, gradeDiff μ (cellProfile L.V).2 (cellProfile L.V').2 j k ≠ 0)
    (hfirst : ∀ g < μ, ∀ j k, gradeDiff g (cellProfile L.V).2 (cellProfile L.V').2 j k = 0)
    (hcur : LandingWaveCurrents L 0 0 μ) (σ : Fin (landingRows L).card)
    (hI : LandingBranchI L 0 0 σ) : OrdinaryShape L 0 0 σ :=
  ordinaryShape_of_landing_signfree_pg_rot D hτ T μ hμ hfirst hcur σ hI

end SkewRibbonRecognition.Comparison
