-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/MixedGradient.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/MixedGradient.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/MixedGradient.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.MixedBaselineJ
import SkewRibbonRecognition.Comparison.LandingWave2Const

/-!
# The outside variation of the mixed whole baseline

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:stationary-packet`,
`ph:mixed-whole-gradient`, first reduction: in `∑ B_n T_n(H_R) = 0` the weights `B_n` are
evaluations of coherent constants at the returned coordinates, so every outside variation kills
them, and the outside variation of the baseline is `∑ B_n ∂_i T_n = 0`.

* `mixedOrientationSum_deriv`: the orientation sum is additive and linear in the record, so an
  outside-constant array and returned coefficients commute with the variation.
* `mixed_orientation_gradient`: `mixedOrientationSum` of the varied record vanishes.

The wave variation of the paper, the term `∑_D C(a,D) F_{D+a,i}`, comes from the same identity on
the wave chart and is the next step.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open PowerSeries SkewGluing Endpoints

variable {K : Type*} [CommRing K] [Algebra ℚ K]

theorem mixedOrientationSum_deriv (D : Derivation ℚ K K) (a : ℕ → ℕ → K) (R T : ℕ → K)
    (M τ : ℕ) (ha : ∀ j k, D (a j k) = 0) (hR : ∀ ℓ, D (R ℓ) = 0) :
    D (mixedOrientationSum a R T M τ) = mixedOrientationSum a R (fun n => D (T n)) M τ := by
  classical
  unfold mixedOrientationSum
  simp only [map_sum]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  rw [Derivation.leibniz, ha, smul_zero, add_zero, smul_eq_mul, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  rw [Derivation.leibniz, hR, smul_zero, add_zero, smul_eq_mul]
  split_ifs
  · rfl
  · simp

variable {L : LandingData}

/-- A coordinate that is not a returned coordinate does not move the evaluation of the coherent
letters at the mixed point. -/
theorem partialField_landingEvMix (s : ℕ) (c : LandingCoords L)
    (hc : ∀ x, c ≠ landingEvMixCoord L s x) (q : CoordRing) :
    partialField c (landingEvMix L s q) = 0 := by
  classical
  unfold landingEvMix
  simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  rw [partialField_algebraMap]
  have : ∀ p : MvPolynomial (Option ℕ+) ℚ, MvPolynomial.pderiv c
      (MvPolynomial.rename (landingEvMixCoord L s) p) = 0 := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => simp [hp, hq]
    | mul_X p x hp =>
      rw [map_mul, MvPolynomial.rename_X, Derivation.leibniz, hp, MvPolynomial.pderiv_X,
        Pi.single_apply, if_neg (fun h => hc x h.symm)]
      simp
  rw [this, map_zero]

theorem partialField_evalOne_mix (s : ℕ) (c : LandingCoords L)
    (hc : ∀ x, c ≠ landingEvMixCoord L s x) (x : GradedRing) :
    partialField c (evalOne (landingEvMix L s) x) = 0 := by
  classical
  induction x using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, hp, hq, add_zero]
  | monomial n a =>
    have h : evalOne (landingEvMix L s) (Polynomial.monomial n a) = landingEvMix L s a := by
      simp [evalOne, Polynomial.eval₂_monomial]
    rw [h, partialField_landingEvMix s c hc]

theorem inCoord_ne_landingEvMixCoord (s : ℕ) (o : OutIn L) :
    ∀ x, inCoord L o ≠ landingEvMixCoord L s x := by
  intro x
  rcases o with p | g <;> cases x <;> simp [inCoord, landingPC, landingGC, landingEvMixCoord]

theorem partialField_mixedArray (s : ℕ) (o : OutIn L) (j k : ℕ) :
    partialField (inCoord L o) (mixedArray L s j k) = 0 :=
  partialField_evalOne_mix s _ (inCoord_ne_landingEvMixCoord s o) _

set_option maxHeartbeats 3200000 in
/-- **The outside variation of the mixed whole baseline.** -/
theorem mixed_orientation_gradient (hM : Mates L.E L.w L.Q) (hcurE : CurrentEq L)
    (hc : L.μ.case = .d) {s t : ℕ} (hph : L.μ.HasPhases (s : ℤ) (t : ℤ))
    (σ : Fin (landingRows L).card) (hσ : natColsMix L s t σ = s) {r v : ℕ}
    (hr : (r : ℤ) = L.μ.period) (hv : (v : ℤ) = L.μ.width) (Q β τ : ℕ) (hQ : (Q : ℤ) = L.Q)
    (hβ : β < r) (hτ : τ ≤ 1) (hQβ : Q + β = (L.M + τ) * r + s) (o : OutIn L) :
    mixedOrientationSum (mixedArray L s) (landingR L)
      (fun n => partialField (inCoord L o)
        (mixedThetaRecord L s t r (natRows L) (natColsMix L s t) σ β n)) L.M τ = 0 := by
  letI : Algebra ℚ (CoordField (LandingCoords L)) := OreLocalization.instAlgebra
  have h := mixed_orientation_zero hM hcurE hc hph σ hσ hr hv Q β τ hQ hβ hτ hQβ
  have := mixedOrientationSum_deriv (partialField (inCoord L o)) (mixedArray L s) (landingR L)
    (mixedThetaRecord L s t r (natRows L) (natColsMix L s t) σ β) L.M τ
    (fun j k => partialField_mixedArray s o j k) (fun ℓ => partialField_landingR o ℓ)
  rw [h, map_zero] at this
  exact this.symm

end SkewRibbonRecognition.Comparison
