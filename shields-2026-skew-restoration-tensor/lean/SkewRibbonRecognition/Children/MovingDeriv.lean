-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Children/MovingDeriv.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Children/MovingDeriv.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Children/MovingDeriv.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Children.MixedMovingTheta
import SkewRibbonRecognition.Comparison.SubstitutionChainFin
import SkewRibbonRecognition.Comparison.PulseVariation

/-!
# The whole moving homomorphism commutes with the outside derivations

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:stationary-packet` ("this is
substitution in the entire rational solve before coefficient extraction ...
`T(u;H_R) = T(u;R(u))`; the same returned substitution on a neutral rational coefficient is the
whole map `𝓡`"): the substitution `bigTwist` moves only the clock coordinate, so the derivation
along any other fine coordinate `o` of the enlarged chart field, applied coefficientwise,
commutes with it.

* `letterCoord_not_mem_range_fineBig`: no letter `H_i`, `i ≥ 1`, is a fine coordinate.
* `coeff_bigTwist_deriv`: `∂_o (𝓡-substitution x) = 𝓡-substitution (∂_o x)` for `o ≠ ` the clock.

Sorry-free.
-/

namespace SkewRibbonRecognition

open MvPolynomial SkewGluing SkewRibbonRecognition.Comparison SkewCoframeRigidity.Coframe
  PowerSeries

variable (L : LandingData) (s : ℕ)

theorem letterCoord_not_mem_range_fineBig (i : ℕ) (hi0 : 1 ≤ i) :
    letterCoord L s i ∉ Set.range (fineBig L) := by
  by_cases hi : i ≤ L.M
  · exact letterCoord_not_mem_range L s i hi0 hi
  · rintro ⟨c, hc⟩
    have h1 : letterCoord L s i = .inr i := by
      unfold letterCoord; simp [show i ≠ 0 by omega, hi]
    rw [h1] at hc
    exact absurd hc (by simp [fineBig])

/-- **The variation along an outside coordinate commutes with the whole substitution.** -/
theorem coeff_bigTwist_deriv (o : FineCoords L) (ho : o ≠ clockG L s)
    (x : CoordField (FineCoords L)) (n : ℕ) :
    partialField (fineBig L o) (PowerSeries.coeff n (bigTwist L s x))
      = PowerSeries.coeff n (bigTwist L s (partialField o x)) := by
  set d := partialField (fineBig L o) with hd
  set Dd : PowerSeries (CoordField (BigCoords L)) → PowerSeries (CoordField (BigCoords L)) :=
    fun f => PowerSeries.mk fun n => d (PowerSeries.coeff n f) with hDd
  have hcoeff : ∀ f n, PowerSeries.coeff n (Dd f) = d (PowerSeries.coeff n f) := fun f n => by
    simp [hDd]
  have hadd : ∀ a b, Dd (a + b) = Dd a + Dd b := fun a b => by
    ext n; simp [hcoeff]
  have hleib : ∀ a b, Dd (a * b) = a * Dd b + b * Dd a := fun a b => by
    ext n
    rw [mul_comm b (Dd a)]
    simp only [hcoeff, PowerSeries.coeff_mul, map_add, map_sum, Derivation.leibniz, smul_eq_mul,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    ring
  have hq0 : ∀ q : ℚ, d (algebraMap ℚ (CoordField (BigCoords L)) q) = 0 := fun q => by
    have e : algebraMap ℚ (CoordField (BigCoords L)) q
        = @algebraMap ℚ (CoordField (BigCoords L)) _ _ OreLocalization.instAlgebra q :=
      congrArg (fun f : ℚ →+* CoordField (BigCoords L) => f q) (RingHom.ext_rat _ _)
    rw [e]
    letI : Algebra ℚ (CoordField (BigCoords L)) := OreLocalization.instAlgebra
    exact Derivation.map_algebraMap d q
  have hconst : ∀ q : ℚ, Dd (algebraMap ℚ (PowerSeries (CoordField (BigCoords L))) q) = 0 :=
    fun q => by
      ext n
      have hq : algebraMap ℚ (PowerSeries (CoordField (BigCoords L))) q
          = PowerSeries.C (algebraMap ℚ (CoordField (BigCoords L)) q) :=
        PowerSeries.algebraMap_apply
      rw [hcoeff, hq, PowerSeries.coeff_C, map_zero]
      split_ifs
      · exact hq0 q
      · simp
  have hdc1 : d (coordElt (fineBig L o)) = 1 := by
    classical
    simpa using partialField_coordElt (fineBig L o) (fineBig L o)
  have hdc0 : ∀ c : BigCoords L, fineBig L o ≠ c → d (coordElt c) = 0 := fun c h => by
    classical
    simpa [h] using partialField_coordElt (fineBig L o) c
  have hlt : Dd (letterTail L s) = 0 := by
    ext n
    rw [hcoeff, letterTail, map_sum, map_sum]
    refine Finset.sum_eq_zero fun i hi => ?_
    have hi1 := (Finset.mem_Icc.mp hi).1
    rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
    split_ifs
    · rw [mul_one]
      refine hdc0 _ ?_
      intro h
      exact letterCoord_not_mem_range_fineBig L s i hi1 ⟨o, h⟩
    · simp
  have hCd : ∀ c : FineCoords L, Dd (PowerSeries.C (coordElt (fineBig L c))) =
      PowerSeries.C (if o = c then 1 else 0) := by
    intro c
    ext n
    rw [hcoeff, PowerSeries.coeff_C, PowerSeries.coeff_C]
    by_cases h1 : n = 0
    · subst h1
      simp only [if_true]
      by_cases h2 : o = c
      · subst h2; rw [if_pos rfl]; exact hdc1
      · rw [if_neg h2]; exact hdc0 _ (fun h => h2 (fineBig_injective L h))
    · simp [h1]
  have hS : ∀ c, c ∉ ({o} : Finset (FineCoords L)) → Dd (bigCoord L s c) = 0 := by
    intro c hc
    have hco : o ≠ c := fun h => hc (by simp [h])
    have hsub : ∀ a b, Dd (a - b) = Dd a - Dd b := fun a b => by ext n; simp [hcoeff]
    unfold bigCoord
    rw [hsub, hCd, if_neg hco]
    split_ifs with hcl
    · rw [hlt]; simp
    · have : Dd 0 = 0 := by ext n; simp [hcoeff]
      rw [this]; simp
  have h := derivation_wholeSubst_fin_fun Dd hadd hleib hconst (bigCoord L s) (bigCoord_unit L s)
    {o} hS x
  have h1 : Dd (bigCoord L s o) = 1 := by
    have hsub : ∀ a b, Dd (a - b) = Dd a - Dd b := fun a b => by ext n; simp [hcoeff]
    have h0 : Dd 0 = 0 := by ext n; simp [hcoeff]
    unfold bigCoord
    rw [hsub, hCd, if_pos rfl, if_neg ho, h0, sub_zero, map_one]
  unfold bigTwist at *
  rw [Finset.sum_singleton, h1, mul_one] at h
  rw [← hcoeff, h]

end SkewRibbonRecognition
