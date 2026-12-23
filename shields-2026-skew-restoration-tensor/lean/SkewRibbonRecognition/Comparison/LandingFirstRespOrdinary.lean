-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Comparison/LandingFirstRespOrdinary.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Comparison/LandingFirstRespOrdinary.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Comparison/LandingFirstRespOrdinary.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Comparison.LandingFirstRespBlock

/-!
# The ordinary and empty shape of the first response at a landing

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:killing`, `ph:gradient`,
`ph:first-response`: at an ordinary finer, the finite block at the native lists
(`wholeData_ordinary_landing`, from `landing_finite_block`) and the diagonal gradient equation
(`landingGradientEq_of_firstSplice`) give `OrdinaryShape`, the field `ordinaryShape` of
`LandingFirstResponseIdentities`.

* `exists_gradeDiff_ne_zero_of_firstSplice`: the first-grade input has a nonzero entry.
* `ordinaryShape_of_landing`: the shape at every column `σ`, from the named hypotheses.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open SkewGluing Endpoints

attribute [local instance] Classical.propDecidable

/-- The algebra structure the coordinate field is written against. -/
noncomputable local instance (priority := 2000) oreAlg9 {ι : Type*} : Algebra ℚ (CoordField ι) :=
  OreLocalization.instAlgebra

variable {L : LandingData} {s t : ℕ}

theorem exists_gradeDiff_ne_zero_of_firstSplice {μ : ℕ} (h : LandingFirstSplice L μ) :
    ∃ j k, gradeDiff μ (cellProfile L.V).2 (cellProfile L.V').2 j k ≠ 0 := by
  by_contra hn
  push_neg at hn
  apply h.2
  unfold gradeSplice
  refine Finset.sum_eq_zero fun n _ => ?_
  have : gradeWeight L μ n = 0 := by
    unfold gradeWeight
    simp only [hn]
    exact wsum_zero _ _
  rw [this, mul_zero]

/-- **`OrdinaryShape` at a case-(a) landing from the gradient equation.**  At an ordinary or
empty finer, the finite block at the native lists (`ph:killing`, from the effective current on
every wave chart at the first nonzero grade) and the diagonal gradient equation give the shape
of the first matrix: pure `PG`, skew and outside constant, with `F₁ - A x` outside constant. -/
theorem ordinaryShape_of_gradientEq (o : OriginalMark L) (hc : L.μ.case = .a)
    (hph : L.μ.HasPhases (s : ℤ) (t : ℤ)) (μ : ℕ)
    (hμ : ∃ j k, gradeDiff μ (cellProfile L.V).2 (cellProfile L.V').2 j k ≠ 0)
    (hfirst : ∀ g < μ, ∀ j k, gradeDiff g (cellProfile L.V).2 (cellProfile L.V').2 j k = 0)
    (hcur : LandingWaveCurrents L s t μ) (σ : Fin (landingRows L).card)
    (hgrad : LandingGradientEq L s t σ) : OrdinaryShape L s t σ := by
  have d := wholeData_ordinary_landing o hc hph μ hμ hfirst hcur
  have hk := fineKilling_ordinary_landing o hc hph μ hμ hfirst hcur
  exact ordinaryShape_of_gradient (Nat.zero_le _) σ d hk hgrad

/-- **`OrdinaryShape` at an ordinary landing.**  From the baseline data of the landing and its
half-turn, the wave transports, the effective current on every wave chart, and the first graded
part of the cutoff-two current. -/
theorem ordinaryShape_of_landing {r v Q β τ : ℕ}
    (D : RotSameData L s t r v (natRows L) (natCols L t) Q β τ) (hτ : τ ≤ 1)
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
    (landingGradientEq_of_firstSplice (Nat.zero_le _) σ d (natRows L) (natCols L t)
      nl.hB nl.hC hr D hτ T μ hsplice)

end SkewRibbonRecognition.Comparison
