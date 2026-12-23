-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Comparison/WholeSubstitution.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Comparison/WholeSubstitution.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Comparison/WholeSubstitution.lean (dependency closure of the cell admission)
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.PowerSeries.Basic
import SkewRibbonRecognition.Comparison.RationalField

/-!
# The whole returned substitution

Formalizes `shields-2026-skew-ribbon-recognition.tex`, section "Finite comparisons on actual
composition charts" (`sec:comparison`, `ph:stationary-packet`, `ph:vanishing`): the substitution
`T(u; H_R) = T(u; R(u))` is performed in the entire rational solve before coefficient extraction,
so the clock, every dependent raw coordinate and every inverse entry move together.

For a `ℚ`-algebra map `φ` from the coordinate polynomial ring to a ring `T` that sends every
nonzero polynomial to a unit, `wholeSubst φ hφ` is its extension to the rational coordinate field:
`wholeSubst_algebraMap` says it restricts to `φ`, and `wholeSubst_div` says it is the quotient
`φ a / φ b` of the substituted numerator and denominator.  `substAt` is the substitution of power
series for coordinates, whose units are the series with nonzero constant term.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open MvPolynomial

variable {ι : Type*} {T : Type*} [CommRing T] [Algebra ℚ T]

/-- The extension of `φ` to the rational coordinate field, when `φ` sends every nonzero
polynomial to a unit. -/
noncomputable def wholeSubst (φ : MvPolynomial ι ℚ →ₐ[ℚ] T)
    (hφ : ∀ s ∈ nonZeroDivisors (MvPolynomial ι ℚ), IsUnit (φ s)) : CoordField ι →+* T :=
  IsLocalization.lift (M := nonZeroDivisors (MvPolynomial ι ℚ))
    (g := (φ : MvPolynomial ι ℚ →+* T)) (fun y => hφ y y.2)

theorem wholeSubst_algebraMap (φ : MvPolynomial ι ℚ →ₐ[ℚ] T)
    (hφ : ∀ s ∈ nonZeroDivisors (MvPolynomial ι ℚ), IsUnit (φ s)) (p : MvPolynomial ι ℚ) :
    wholeSubst φ hφ (algebraMap (MvPolynomial ι ℚ) (CoordField ι) p) = φ p := by
  unfold wholeSubst
  exact IsLocalization.lift_eq _ p

/-- The substituted quotient: `wholeSubst (a / b) = φ a * (φ b)⁻¹`, for a unit `φ b`. -/
theorem wholeSubst_div (φ : MvPolynomial ι ℚ →ₐ[ℚ] T)
    (hφ : ∀ s ∈ nonZeroDivisors (MvPolynomial ι ℚ), IsUnit (φ s)) (a b : MvPolynomial ι ℚ)
    (hb : b ≠ 0) (u : Tˣ) (hu : (u : T) = φ b) :
    wholeSubst φ hφ (algebraMap _ _ a / algebraMap _ _ b) = φ a * ((u⁻¹ : Tˣ) : T) := by
  have hb' : (algebraMap (MvPolynomial ι ℚ) (CoordField ι) b) ≠ 0 :=
    (IsFractionRing.injective (MvPolynomial ι ℚ) (CoordField ι)).ne hb |> fun h => by
      simpa using h
  rw [div_eq_mul_inv, map_mul, wholeSubst_algebraMap]
  congr 1
  have hmul : wholeSubst φ hφ (algebraMap _ _ b) * wholeSubst φ hφ (algebraMap _ _ b)⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel₀ hb', map_one]
  rw [wholeSubst_algebraMap, ← hu] at hmul
  calc wholeSubst φ hφ (algebraMap _ _ b)⁻¹
      = ((u⁻¹ : Tˣ) : T) * ((u : T) * wholeSubst φ hφ (algebraMap _ _ b)⁻¹) := by
        rw [← mul_assoc]; simp
    _ = ((u⁻¹ : Tˣ) : T) := by rw [hmul, mul_one]

/-- The substitution of power series for coordinates: `x_i ↦ f i` in `K⟦z⟧`. -/
noncomputable def substAt {K : Type*} [CommRing K] [Algebra ℚ K] (f : ι → PowerSeries K) :
    MvPolynomial ι ℚ →ₐ[ℚ] PowerSeries K :=
  MvPolynomial.aeval f

end SkewRibbonRecognition.Comparison
