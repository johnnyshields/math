-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Comparison/LandingEmptyShape.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Comparison/LandingEmptyShape.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Comparison/LandingEmptyShape.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Comparison.LandingEmptyCutoff
import SkewRibbonRecognition.Comparison.LandingFirstRespOrdinary

/-!
# The shape of the first response at an empty finer

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:empty-chart`, `ph:ordinary-baseline`,
`ph:ordinary-gradient`, `ph:finite-block`: at an empty finer the width is `0` and
`δ = v - w = -w < 0`, so the hypothesis `0 < δ` carried by `BaselineHyp` fails.  The derivation
of the whole baseline and of the wave orientations does not use it: the one place where it was
read implicitly (the support of the neutral numerator at the raised rows) holds for every
`δ = v - w` with `w < r`.  `EmptyBaselineHyp` is `BaselineHyp` without it, and the chain from the
baseline data to the diagonal gradient equation is restated over it.

* `empty_landingGradientEq_of_baselineJ`, `empty_landingGradientEq_of_firstSplice`:
  `LandingGradientEq` at the phases `(0, 0)` of an empty finer.
* `ordinaryShape_of_landing_signfree`: the same at arbitrary phases, so also a finer of positive
  width with `δ < 0`.
* `emptyShape_of_landing`: `OrdinaryShape L 0 0 σ` for every column `σ`, the field `emptyShape`
  of `LandingFirstResponseIdentities`, conditional on `EmptyRotSameData`, `WaveTransports`,
  `LandingFirstSplice L μ` and `LandingWaveCurrents`.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open SkewGluing Endpoints

attribute [local instance] Classical.propDecidable

/-- The algebra structure the coordinate field is written against. -/
noncomputable local instance (priority := 2000) oreAlgEmpty {ι : Type*} :
    Algebra ℚ (CoordField ι) :=
  OreLocalization.instAlgebra

variable {L : LandingData}

/-- **`ph:ordinary-gradient` at an empty finer from the baseline data.**  With the baseline data
of the landing and its half-turn (without `0 < δ`), the wave transports, the whole-response data
`d` of the native lists, and the nonvanishing of `H_2` and `J_2`, the diagonal gradient equation
holds at the cutoff two. -/
theorem empty_landingGradientEq_of_baselineJ {s t r v : ℕ} (hw : 0 ≤ L.μ.width)
    (σ : Fin (landingRows L).card)
    (d : WholeData L s t L.δ (listOf (landingRows L) (landingRows L).card)
      (listOf (landingColsOrd L t) (landingRows L).card) L.M)
    (B₀ C₀ : Fin (landingRows L).card → ℕ)
    (hB : ∀ b, (B₀ b : ℤ) = listOf (landingRows L) (landingRows L).card b)
    (hC : ∀ c, (C₀ c : ℤ) = listOf (landingColsOrd L t) (landingRows L).card c)
    (hr : r = L.μ.period.toNat) {Q β τ : ℕ} (D : EmptyRotSameData L s t r v B₀ C₀ Q β τ)
    (hτ : τ ≤ 1) (T : WaveTransports L s t r v B₀ C₀ Q β)
    (hH : ∑ n ∈ Finset.Icc 2 L.M, cutoffWeight L s 2 n *
        PowerSeries.coeff (n - 1) (clockSeries L s)⁻¹ ≠ 0)
    (hJ : jacobiForm (landingArray L s)
      (fun l : ℤ => if 1 ≤ l then landingR L l.toNat else 0) L.M 2 ≠ 0) :
    LandingGradientEq L s t σ := by
  subst hr
  have h3 : 3 ≤ L.M := L.span_ge
  exact landingGradientEq_of_cutoffEq hw σ d B₀ C₀ hB hC β τ 2
    (fun o => empty_cutoffEquations_of_baselineJ L D hτ T 2 (by omega) (by omega) o) hH hJ

/-- **The gradient equation at an empty finer** from the baseline data and the first graded part
of the cutoff-two current. -/
theorem empty_landingGradientEq_of_firstSplice {s t r v : ℕ} (hw : 0 ≤ L.μ.width)
    (σ : Fin (landingRows L).card)
    (d : WholeData L s t L.δ (listOf (landingRows L) (landingRows L).card)
      (listOf (landingColsOrd L t) (landingRows L).card) L.M)
    (B₀ C₀ : Fin (landingRows L).card → ℕ)
    (hB : ∀ b, (B₀ b : ℤ) = listOf (landingRows L) (landingRows L).card b)
    (hC : ∀ c, (C₀ c : ℤ) = listOf (landingColsOrd L t) (landingRows L).card c)
    (hr : r = L.μ.period.toNat) {Q β τ : ℕ} (D : EmptyRotSameData L s t r v B₀ C₀ Q β τ)
    (hτ : τ ≤ 1) (T : WaveTransports L s t r v B₀ C₀ Q β)
    (μ : ℕ) (hμ : LandingFirstSplice L μ) :
    LandingGradientEq L s t σ :=
  empty_landingGradientEq_of_baselineJ hw σ d B₀ C₀ hB hC hr D hτ T
    (landing_H2_ne_zero_of_firstSplice s μ hμ) (landing_J2_ne_zero_of_firstSplice s μ hμ)

/-- **`OrdinaryShape` at a case-(a) landing without the sign condition on `δ`.**  This is
`ordinaryShape_of_landing` over `EmptyRotSameData`, so it also covers a finer of positive width
with `w > v`, where `δ < 0`. -/
theorem ordinaryShape_of_landing_signfree {s t r v Q β τ : ℕ}
    (D : EmptyRotSameData L s t r v (natRows L) (natCols L t) Q β τ) (hτ : τ ≤ 1)
    (T : WaveTransports L s t r v (natRows L) (natCols L t) Q β)
    (μ : ℕ) (hsplice : LandingFirstSplice L μ) (hcur : LandingWaveCurrents L s t μ)
    (σ : Fin (landingRows L).card) : OrdinaryShape L s t σ := by
  have hc := D.H.hc
  have hph : L.μ.HasPhases s t := D.H.hph
  have nl := natListFacts hc hph
  have hr : r = L.μ.period.toNat := by
    have := D.H.hr
    omega
  have hμ := exists_gradeDiff_ne_zero_of_firstSplice hsplice
  have d := wholeData_ordinary_landing D.H.o hc hph μ hμ hsplice.1 hcur
  exact ordinaryShape_of_gradientEq D.H.o hc hph μ hμ hsplice.1 hcur σ
    (empty_landingGradientEq_of_firstSplice (Nat.zero_le _) σ d (natRows L) (natCols L t)
      nl.hB nl.hC hr D hτ T μ hsplice)

/-- **`OrdinaryShape` at an empty finer.**  The empty finer is a case-(a) landing with the phases
`(0, 0)` (`ph:empty-chart`).  From the baseline data of the landing and its half-turn, the wave
transports, the effective current on every wave chart and the first graded part of the cutoff-two
current, the first matrix of the actual chart is pure `PG`, skew and outside constant, with
`F₁ - A x` outside constant. -/
theorem emptyShape_of_landing {r v Q β τ : ℕ}
    (D : EmptyRotSameData L 0 0 r v (natRows L) (natCols L 0) Q β τ) (hτ : τ ≤ 1)
    (T : WaveTransports L 0 0 r v (natRows L) (natCols L 0) Q β)
    (μ : ℕ) (hsplice : LandingFirstSplice L μ) (hcur : LandingWaveCurrents L 0 0 μ)
    (σ : Fin (landingRows L).card) : OrdinaryShape L 0 0 σ :=
  ordinaryShape_of_landing_signfree D hτ T μ hsplice hcur σ

end SkewRibbonRecognition.Comparison
