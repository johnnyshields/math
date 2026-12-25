/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Boundary.Kernel

/-!
# Separating two borders by their monics

The first-border argument of `lem:whole-force` differentiates in `h_ℓ`, `ℓ = z + l`, an equality
`n₁ / χ₁ - n₂ / χ₂ = r` of two borders over linear monics `χ_i = h_ℓ + γ_i` and a regular term
`r`.

* `borders_separate`: if `n₁, n₂, γ₁, γ₂, r` do not use `h_ℓ` then `r = 0`, and either the monics
  agree and so do the numerators, or both numerators vanish.

This is the algebra of the step only; `lem:whole-force` also needs the border formula for the
rows of the gaps and the case of equal monics, which is not treated here.
-/

namespace SkewExistenceAyb.Forces

/-- **Distinct monics separate.** -/
theorem borders_separate (ℓ : ℕ+) (n₁ n₂ γ₁ γ₂ r : HField) (hn₁ : dh ℓ n₁ = 0)
    (hn₂ : dh ℓ n₂ = 0) (hγ₁ : dh ℓ γ₁ = 0) (hγ₂ : dh ℓ γ₂ = 0) (hr : dh ℓ r = 0)
    (eq : n₁ / (hK ℓ + γ₁) - n₂ / (hK ℓ + γ₂) = r) :
    r = 0 ∧ (γ₁ = γ₂ ∧ n₁ = n₂ ∨ γ₁ ≠ γ₂ ∧ n₁ = 0 ∧ n₂ = 0) := by
  have dχ : ∀ γ : HField, dh ℓ γ = 0 → dh ℓ (hK ℓ + γ) = 1 := fun γ h => by
    rw [dh_add, dh_hK, ite_eq_left rfl, h, add_zero]
  have ne : ∀ γ : HField, dh ℓ γ = 0 → hK ℓ + γ ≠ 0 := by
    intro γ h c
    have := dχ γ h
    rw [c, dh_zero] at this
    exact zero_ne_one this
  set x₁ := hK ℓ + γ₁ with hx₁
  set x₂ := hK ℓ + γ₂ with hx₂
  have c₁ : x₁ ≠ 0 := ne γ₁ hγ₁
  have c₂ : x₂ ≠ 0 := ne γ₂ hγ₂
  have d₁ : dh ℓ x₁ = 1 := dχ γ₁ hγ₁
  have d₂ : dh ℓ x₂ = 1 := dχ γ₂ hγ₂
  have e : n₁ * x₂ - n₂ * x₁ = r * x₁ * x₂ := by
    rw [← eq]
    field_simp
  have first : n₁ - n₂ = r * (x₂ + x₁) := by
    have := congrArg (dh ℓ) e
    rw [sub_eq_add_neg, dh_add, dh_neg, dh_mul, dh_mul, dh_mul, dh_mul, hn₁, hn₂, hr, d₁,
      d₂] at this
    linear_combination this
  have r0 : r = 0 := by
    have := congrArg (dh ℓ) first
    rw [sub_eq_add_neg, dh_add, dh_neg, dh_mul, dh_add, hn₁, hn₂, hr, d₁, d₂] at this
    simp only [zero_mul, zero_add, neg_zero, add_zero] at this
    have two : (1 + 1 : HField) ≠ 0 := by
      rw [one_add_one_eq_two]
      exact two_ne_zero
    exact (mul_eq_zero.1 this.symm).resolve_right two
  have nn : n₁ = n₂ := by
    rw [r0, zero_mul] at first
    exact sub_eq_zero.1 first
  refine ⟨r0, ?_⟩
  by_cases h : γ₁ = γ₂
  · exact Or.inl ⟨h, nn⟩
  rw [r0, zero_mul, zero_mul, ← nn, ← mul_sub] at e
  have diff : x₂ - x₁ ≠ 0 := by
    rw [hx₁, hx₂, add_sub_add_left_eq_sub]
    exact sub_ne_zero.2 (Ne.symm h)
  have n0 : n₁ = 0 := (mul_eq_zero.1 e).resolve_right diff
  exact Or.inr ⟨h, n0, nn ▸ n0⟩

end SkewExistenceAyb.Forces
