-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Children/FirstChainRule.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Children/FirstChainRule.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Children/FirstChainRule.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Children.MovingDeriv

/-!
# The returned-variable derivative of the whole moving substitution

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:intercept-exclusion` ("the actual fine
grading makes an active nonzero intercept `c ϑ^p`"): the substitution `bigTwist` moves only the
clock coordinate, so the derivative in the series variable of `bigTwist x` is
`bigTwist (∂_clock x)` times the derivative of the substituted clock.

* `bigTwist_deriv_clock`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open MvPolynomial SkewGluing SkewRibbonRecognition.Comparison SkewCoframeRigidity.Coframe
  PowerSeries

variable (L : LandingData) (s : ℕ)

theorem bigTwist_deriv_clock (x : CoordField (FineCoords L)) :
    PowerSeries.derivative (R := CoordField (BigCoords L)) (bigTwist L s x) =
      bigTwist L s (partialField (clockG L s) x) *
        PowerSeries.derivative (R := CoordField (BigCoords L)) (bigCoord L s (clockG L s)) := by
  classical
  set D : PowerSeries (CoordField (BigCoords L)) → PowerSeries (CoordField (BigCoords L)) :=
    fun f => PowerSeries.derivative (R := CoordField (BigCoords L)) f with hD
  have hadd : ∀ a b, D (a + b) = D a + D b := fun a b => map_add _ a b
  have hleib : ∀ a b, D (a * b) = a * D b + b * D a := fun a b => by
    simp only [hD, Derivation.leibniz, smul_eq_mul]
  have hconst : ∀ q : ℚ, D (algebraMap ℚ (PowerSeries (CoordField (BigCoords L))) q) = 0 :=
    fun q => by
      have hq : algebraMap ℚ (PowerSeries (CoordField (BigCoords L))) q
          = PowerSeries.C (algebraMap ℚ (CoordField (BigCoords L)) q) :=
        PowerSeries.algebraMap_apply
      simp only [hD, hq, PowerSeries.derivative_C]
  have hS : ∀ c, c ∉ ({clockG L s} : Finset (FineCoords L)) → D (bigCoord L s c) = 0 := by
    intro c hc
    have hne : c ≠ clockG L s := fun h => hc (by simp [h])
    simp only [hD, bigCoord, if_neg hne, sub_zero, PowerSeries.derivative_C]
  have h := derivation_wholeSubst_fin_fun D hadd hleib hconst (bigCoord L s) (bigCoord_unit L s)
    {clockG L s} hS x
  unfold bigTwist
  rw [Finset.sum_singleton] at h
  exact h

end SkewRibbonRecognition
