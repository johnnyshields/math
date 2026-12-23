/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.BalancedCapMultiplicity

/-!
# Multiplicities of a connected prime add over a product of determinants

If two products of nonzero polynomials in the original raws are equal, the total multiplicity of an
irreducible polynomial in each product is the same.  The multiplicity of the selected connected
prime in a cap determinant is the exponent of `cap_log_gradient_local`; so equal paired cap
determinant products give equal total multiplicities, "regardless of their individual allocation".

Sorry-free.
-/

namespace SkewRestorationBash

open SkewGluing SkewCornerDescent.Matrix

/-- Two unit-free cofactors determine the exponent of an irreducible. -/
theorem pow_mul_cancel_exponent {π A B : Lambda} {m k : ℕ} (hp : Prime π) (nA : ¬ π ∣ A)
    (nB : ¬ π ∣ B) (h : π ^ m * A = π ^ k * B) : m = k := by
  have hπ0 : π ≠ 0 := hp.ne_zero
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_lt hlt
    have h' : π ^ m * A = π ^ m * (π ^ (t + 1) * B) := by rw [h]; ring
    have := mul_left_cancel₀ (pow_ne_zero _ hπ0) h'
    exact nA (by rw [this]; exact dvd_mul_of_dvd_left (dvd_pow_self π (Nat.succ_ne_zero t)) B)
  · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_lt hgt
    have h' : π ^ k * B = π ^ k * (π ^ (t + 1) * A) := by rw [← h]; ring
    have := mul_left_cancel₀ (pow_ne_zero _ hπ0) h'
    exact nB (by rw [this]; exact dvd_mul_of_dvd_left (dvd_pow_self π (Nat.succ_ne_zero t)) A)

/-- **Multiplicities add over equal products.**  For an irreducible `π` and decompositions
`P₁ = π^r₁ P₁'`, `P₂ = π^r₂ P₂'`, `Q₁ = π^s₁ Q₁'`, `Q₂ = π^s₂ Q₂'` with `π` dividing none of the
primed factors, `P₁ P₂ = Q₁ Q₂` gives `r₁ + r₂ = s₁ + s₂`. -/
theorem multiplicity_sum_eq {π P₁ P₂ Q₁ Q₂ P₁' P₂' Q₁' Q₂' : Lambda} {r₁ r₂ s₁ s₂ : ℕ}
    (hπ : Irreducible π) (hP₁ : P₁ = π ^ r₁ * P₁') (hP₂ : P₂ = π ^ r₂ * P₂')
    (hQ₁ : Q₁ = π ^ s₁ * Q₁') (hQ₂ : Q₂ = π ^ s₂ * Q₂')
    (nP₁ : ¬ π ∣ P₁') (nP₂ : ¬ π ∣ P₂') (nQ₁ : ¬ π ∣ Q₁') (nQ₂ : ¬ π ∣ Q₂')
    (h : P₁ * P₂ = Q₁ * Q₂) : r₁ + r₂ = s₁ + s₂ := by
  have hp : Prime π := hπ.prime
  have nA : ¬ π ∣ P₁' * P₂' := fun hd => by
    rcases hp.dvd_or_dvd hd with h1 | h1
    · exact nP₁ h1
    · exact nP₂ h1
  have nB : ¬ π ∣ Q₁' * Q₂' := fun hd => by
    rcases hp.dvd_or_dvd hd with h1 | h1
    · exact nQ₁ h1
    · exact nQ₂ h1
  refine pow_mul_cancel_exponent hp nA nB ?_
  have e1 : P₁ * P₂ = π ^ (r₁ + r₂) * (P₁' * P₂') := by rw [hP₁, hP₂, pow_add]; ring
  have e2 : Q₁ * Q₂ = π ^ (s₁ + s₂) * (Q₁' * Q₂') := by rw [hQ₁, hQ₂, pow_add]; ring
  rw [← e1, ← e2]
  exact h

end SkewRestorationBash
