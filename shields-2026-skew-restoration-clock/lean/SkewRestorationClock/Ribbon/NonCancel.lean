/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Operators.Diagram

/-!
# Leading terms of reciprocal monics do not cancel

Formalizes `shields-2026-skew-restoration-clock.tex`, «The two readings of the Jacobi--Trudi
determinant» (`sec:clock`, `lem:paired`): "The leading terms of reciprocal monics in the same
largest letter cannot cancel."

If `χ = h_b + γ` and `χ' = h_b + γ'` with `γ`, `γ'` free of the letter `h_b`, then
`1/χ + 1/χ' ≠ 0` in `Frac Λ`.  The sum `χ + χ'` has `∂_{h_b}`-derivative `2`.

Sorry-free.
-/

namespace SkewRestorationClock.Ribbon

open SkewGluing SkewRestorationClock.Operators MvPolynomial

/-- A polynomial monic in the letter `h_b` is nonzero. -/
theorem monic_letter_ne_zero {b : ℕ+} {γ : Lambda} (hγ : b ∉ γ.vars) :
    (X b + γ : Lambda) ≠ 0 := by
  intro h
  have := congrArg (pderiv b) h
  rw [map_add, pderiv_X_self, pderiv_eq_zero_of_notMem_vars hγ, map_zero] at this
  simp at this

/-- **Non-cancellation.** -/
theorem inv_add_inv_ne_zero {b : ℕ+} {γ γ' : Lambda} (hγ : b ∉ γ.vars) (hγ' : b ∉ γ'.vars) :
    (algebraMap Lambda LambdaField (X b + γ))⁻¹ +
      (algebraMap Lambda LambdaField (X b + γ'))⁻¹ ≠ 0 := by
  have h1 : algebraMap Lambda LambdaField (X b + γ) ≠ 0 := fun h =>
    monic_letter_ne_zero hγ
      ((map_eq_zero_iff _ (IsFractionRing.injective Lambda LambdaField)).mp h)
  have h2 : algebraMap Lambda LambdaField (X b + γ') ≠ 0 := fun h =>
    monic_letter_ne_zero hγ'
      ((map_eq_zero_iff _ (IsFractionRing.injective Lambda LambdaField)).mp h)
  have h3 : algebraMap Lambda LambdaField ((X b + γ) + (X b + γ')) ≠ 0 := by
    intro h
    have h0 := (map_eq_zero_iff _ (IsFractionRing.injective Lambda LambdaField)).mp h
    have := congrArg (pderiv b) h0
    rw [map_add, map_add, map_add, pderiv_X_self, pderiv_eq_zero_of_notMem_vars hγ,
      pderiv_eq_zero_of_notMem_vars hγ', map_zero] at this
    have h2' : (1 + 0 + (1 + 0) : Lambda) = 2 := by norm_num
    rw [h2'] at this
    have : (2 : Lambda) ≠ 0 := two_ne_zero
    simp_all
  rw [inv_add_inv h1 h2]
  rw [map_add] at h3
  exact div_ne_zero h3 (mul_ne_zero h1 h2)

end SkewRestorationClock.Ribbon
