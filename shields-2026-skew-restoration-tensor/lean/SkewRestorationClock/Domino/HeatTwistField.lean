/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/HeatTwistField.lean (spanning ribbon head inclusions (prop:spanning chain))
import SkewRestorationClock.Domino.HeatTwist
import SkewRestorationClock.Domino.ParityAlgebra

/-!
# Evaluation transport along the sign twist of the heat inversion

Formalizes `shields-2026-skew-restoration-clock.tex`, «Collective generation on the pitch cycle»
(`sec:shifts`, `lem:order-two`): "At `𝓗 = exp z` inversion substitutes `-z`."

Over the field of fractions, `σ` (`signHeatField`) and `ι` (`invertHeatField`) are involutive
automorphisms and `θ = ι ∘ σ` preserves the specialization at `exp z`: an evaluable element of the
field of fractions goes to an evaluable element with the same value (`Evaluates.theta`).
Consequently, `ι x = ε θ x` for `σ x = ε x`, and `Evaluates (ι x) (ε r)` whenever
`Evaluates x r` (`Evaluates.invertHeat_of_twist`).

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open SkewGluing SkewRestorationClock.Operators PowerSeries

/-- `σ` on the field of fractions. -/
noncomputable def signHeatField : LambdaField →+* LambdaField :=
  IsFractionRing.lift (g := (algebraMap Lambda LambdaField).comp (signHeat : Lambda →+* Lambda))
    ((IsFractionRing.injective Lambda LambdaField).comp signHeat_injective)

theorem signHeatField_algebraMap (a : Lambda) :
    signHeatField (algebraMap Lambda LambdaField a) =
      algebraMap Lambda LambdaField (signHeat a) :=
  IsFractionRing.lift_algebraMap _ a

theorem signHeatField_signHeatField (x : LambdaField) :
    signHeatField (signHeatField x) = x := by
  have : signHeatField.comp signHeatField = RingHom.id LambdaField := by
    refine IsLocalization.ringHom_ext (nonZeroDivisors Lambda) (RingHom.ext fun a => ?_)
    simp [signHeatField_algebraMap, signHeat_signHeat]
  exact congrArg (fun g : LambdaField →+* LambdaField => g x) this

/-- `θ = ι ∘ σ`. -/
noncomputable def thetaField : LambdaField →+* LambdaField := invertHeatField.comp signHeatField

theorem thetaField_algebraMap (a : Lambda) :
    thetaField (algebraMap Lambda LambdaField a) =
      algebraMap Lambda LambdaField (invertHeat (signHeat a)) := by
  simp [thetaField, signHeatField_algebraMap, invertHeatField_algebraMap]

theorem invertHeatField_eq_theta (x : LambdaField) :
    invertHeatField x = thetaField (signHeatField x) := by
  simp [thetaField, signHeatField_signHeatField]

/-- `θ` on `Λ`. -/
noncomputable def thetaRing : Lambda →+* Lambda :=
  (invertHeat : Lambda →+* Lambda).comp (signHeat : Lambda →+* Lambda)

theorem evalExp_thetaRing (a : Lambda) : evalExp (thetaRing a) = evalExp a := by
  change evalExp (invertHeat (signHeat a)) = _
  rw [evalExp_invertHeat, signHeat_signHeat]

/-- **`θ` preserves evaluation at `exp z`.** -/
theorem Evaluates.theta {x : LambdaField} {r : ℚ} (h : Evaluates x r) :
    Evaluates (thetaField x) r := by
  have hmem : expPrime.primeCompl ≤ expPrime.primeCompl.comap thetaRing := by
    intro a ha
    have : a ∉ expPrime := ha
    show thetaRing a ∉ expPrime
    intro h'
    apply this
    have h2 : evalExp (thetaRing a) = 0 := by simpa [expPrime, RingHom.mem_ker] using h'
    rw [evalExp_thetaRing] at h2
    simpa [expPrime, RingHom.mem_ker] using h2
  let φ : ExpLoc →+* ExpLoc := IsLocalization.map ExpLoc thetaRing hmem
  have hφ : ∀ a, φ (algebraMap Lambda ExpLoc a) = algebraMap Lambda ExpLoc (thetaRing a) :=
    fun a => IsLocalization.map_eq hmem a
  have h1 : expLocToField.comp φ = thetaField.comp expLocToField := by
    refine IsLocalization.ringHom_ext expPrime.primeCompl (RingHom.ext fun a => ?_)
    simp [hφ, expLocToField, thetaField_algebraMap, thetaRing]
  have h2 : evalExpLoc.comp φ = evalExpLoc := by
    refine IsLocalization.ringHom_ext expPrime.primeCompl (RingHom.ext fun a => ?_)
    simp [hφ, evalExpLoc, evalExp_thetaRing]
  obtain ⟨y, rfl, rfl⟩ := h
  refine ⟨φ y, ?_, ?_⟩
  · exact congrArg (fun g : ExpLoc →+* LambdaField => g y) h1
  · exact congrArg (fun g : ExpLoc →+* ℚ => g y) h2

theorem Evaluates.invertHeat_of_twist {x : LambdaField} {r : ℚ} (hx : Evaluates x r) (n : ℕ)
    (hσ : signHeatField x = (-1) ^ n * x) :
    Evaluates (invertHeatField x) ((-1) ^ n * r) := by
  rw [invertHeatField_eq_theta, hσ, map_mul, map_pow, map_neg, map_one]
  exact (evaluates_negOnePow n).mul hx.theta

end SkewRestorationClock.Domino
