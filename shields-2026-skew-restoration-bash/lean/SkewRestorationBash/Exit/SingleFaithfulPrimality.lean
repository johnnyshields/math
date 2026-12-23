/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import Mathlib

/-!
# Primality step of the faithful-residue theorem

Two heads of the same span `v` have wholes `s_{B_i} = a_i h_v + b_i`.  Equal response derivatives
`∂_{h_v} s_{B_i} / s_{B_i}` cross-multiply to `a_0 s_{B_1} = a_1 s_{B_0}`.  When the wholes are
irreducible and do not divide the top coefficients, they are associates, hence (monic
normalization) equal.
-/

namespace SkewRestorationBash

namespace Faithful

/-- Irreducible wholes with `a₀ s₁ = a₁ s₀` and `s_i ∤ a_i` are associates. -/
theorem wholes_associated {R : Type*} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R]
    {s₀ s₁ a₀ a₁ : R} (h₀ : Irreducible s₀) (h₁ : Irreducible s₁)
    (ha₀ : ¬ s₀ ∣ a₀) (ha₁ : ¬ s₁ ∣ a₁) (hcross : a₀ * s₁ = a₁ * s₀) : Associated s₀ s₁ := by
  have hp₀ := h₀.prime
  have hp₁ := h₁.prime
  have d₀ : s₀ ∣ s₁ := by
    have : s₀ ∣ a₀ * s₁ := ⟨a₁, by rw [hcross]; ring⟩
    exact (hp₀.dvd_or_dvd this).resolve_left ha₀
  have d₁ : s₁ ∣ s₀ := by
    have : s₁ ∣ a₁ * s₀ := ⟨a₀, by rw [← hcross]; ring⟩
    exact (hp₁.dvd_or_dvd this).resolve_left ha₁
  exact associated_of_dvd_dvd d₀ d₁

/-- Cross-multiplication of equal logarithmic derivatives in the top raw of two affine wholes
`a_i h + b_i`: the constants satisfy `a₀ b₁ = a₁ b₀`, hence `a₀ s₁ = a₁ s₀`. -/
theorem affine_cross {R : Type*} [CommRing R] {a₀ a₁ b₀ b₁ h : R}
    (hder : a₀ * (a₁ * h + b₁) = a₁ * (a₀ * h + b₀)) :
    a₀ * (a₁ * h + b₁) = a₁ * (a₀ * h + b₀) ∧ a₀ * b₁ = a₁ * b₀ := by
  refine ⟨hder, ?_⟩
  linear_combination hder

end Faithful

end SkewRestorationBash
