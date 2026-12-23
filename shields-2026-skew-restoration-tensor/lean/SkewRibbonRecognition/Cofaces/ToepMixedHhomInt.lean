-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/ToepMixedHhomInt.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/ToepMixedHhomInt.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/ToepMixedHhomInt.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.ToepMixedHhom

/-!
# An Euler relation of integer weight gives a clock monomial

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:matrix-powers`: if `ρ ϑ ∂_ϑ x = w x` with
`ρ > 0`, `w = ρ m` and `m ∈ ℤ`, then `x = c ϑ^m` with `∂_ϑ c = 0`.  Unlike
`monomial_of_clock_euler`, the weight may be `≤ 0` and the exponent is an integer; the coefficient
is a general element of the kernel of `∂_ϑ`, not a rational.

* `monomial_of_clock_euler_int`.

The divisibility `ρ ∣ w` is a hypothesis (as `w = ρ m`); it is not derived here.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

variable {ι : Type*}

noncomputable local instance (priority := 2000) oreAlgInt {ι : Type*} : Algebra ℚ (CoordField ι) :=
  OreLocalization.instAlgebra

theorem monomial_of_clock_euler_int (c₀ : ι) (x : CoordField ι) {ρ : ℕ} (hρ : 0 < ρ) (m : ℤ)
    (hE : (ρ : CoordField ι) * (coordElt c₀ * partialField c₀ x) = ((ρ * m : ℤ) : CoordField ι) * x) :
    ∃ c : CoordField ι, partialField c₀ c = 0 ∧ x = c * coordElt c₀ ^ m := by
  classical
  haveI : CharZero (CoordField ι) := charZero_coordField ι
  have hθ : coordElt c₀ ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2
    (MvPolynomial.X_ne_zero _)
  have hρ0 : (ρ : CoordField ι) ≠ 0 := by exact_mod_cast hρ.ne'
  have hE' : coordElt c₀ * partialField c₀ x = (m : CoordField ι) * x := by
    apply mul_left_cancel₀ hρ0
    rw [hE]; push_cast; ring
  refine ⟨x * coordElt c₀ ^ (-m), ?_, ?_⟩
  · have hD : partialField c₀ (coordElt c₀) = 1 := by
      unfold coordElt; rw [← coordElt, partialField_coordElt]; simp
    rw [Derivation.leibniz, Derivation.leibniz_zpow, hD]
    simp only [smul_eq_mul, zsmul_eq_mul, mul_one]
    have h1 : coordElt c₀ ^ (-m - 1) = coordElt c₀ ^ (-m) * (coordElt c₀)⁻¹ := by
      rw [zpow_sub₀ hθ, zpow_one, div_eq_mul_inv]
    rw [h1]
    have : partialField c₀ x = (m : CoordField ι) * x * (coordElt c₀)⁻¹ := by
      field_simp; linear_combination hE'
    rw [this]; push_cast; field_simp; ring
  · rw [mul_assoc, ← zpow_add₀ hθ]; simp
end SkewRibbonRecognition.Comparison
