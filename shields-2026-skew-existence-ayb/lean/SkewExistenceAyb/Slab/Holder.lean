/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import Mathlib

/-!
# The bracket elimination of `lem:holder-price`, and the nesting of the upper intervals

* `sole_owner_brackets`, `two_owner_brackets`: the eliminations from `eq:sole-brackets` and
  `eq:two-brackets` when the two gauges miss the top letter.  The letters enter through two
  derivations: `δ` differentiates in `h_H`, `δ'` in `h_{H-s}`.
* `interval_nested_or_disjoint`: the intervals of `eq:nested-intervals` are nested or disjoint.
-/

namespace SkewExistenceAyb.Slab

variable {K : Type*} [Field K]

/-- A reciprocal of a monic of unit slope, or zero. -/
def ZeroOrMonicInv (δ : Derivation ℤ K K) (R : K) : Prop :=
  R = 0 ∨ ∃ M : K, δ M = 1 ∧ R = M⁻¹

/-- **The sole owner.**  After the angular coefficient is eliminated from `eq:sole-brackets`,
gauges missing `h_H` force both reciprocals to vanish. -/
theorem sole_owner_brackets (δ δ' : Derivation ℤ K K) {a z ν μ χ R S : K} (ha : a ≠ 0)
    (hz : z ≠ 0) (haz : z ≠ a) (δa : δ a = 0) (δz : δ z = 0) (δ'a : δ' a = 0) (δ'z : δ' z = 0)
    (hχ : δ χ = 1) (hν : δ ν = 0) (hμ : δ μ = 0) (hRδ : δ R = 0) (hSδ : δ S = 0)
    (hR : ZeroOrMonicInv δ' R) (hS : ZeroOrMonicInv δ' S)
    (heq : z * (ν - χ * R) = a * (μ - χ * S)) : R = 0 ∧ S = 0 ∧ z * ν = a * μ := by
  have h : z * R = a * S := by
    have h := congrArg δ heq
    simp only [Derivation.leibniz, map_sub, δa, δz, hχ, hν, hμ, hRδ, hSδ, smul_eq_mul,
      mul_zero, mul_one, add_zero, zero_add, zero_sub] at h
    linear_combination -h
  have hM : ∀ M : K, δ' M = 1 → M ≠ 0 := fun M h h0 => by
    rw [h0, map_zero] at h
    exact zero_ne_one h
  have key : R = 0 ∧ S = 0 := by
    rcases hR with rfl | ⟨M, hM1, rfl⟩ <;> rcases hS with rfl | ⟨P, hP1, rfl⟩
    · exact ⟨rfl, rfl⟩
    · rw [mul_zero] at h
      exact absurd h.symm (mul_ne_zero ha (inv_ne_zero (hM P hP1)))
    · rw [mul_zero] at h
      exact absurd h (mul_ne_zero hz (inv_ne_zero (hM M hM1)))
    · have hM0 := hM M hM1
      have hP0 := hM P hP1
      have h1 : z * P = a * M := by
        field_simp at h
        linear_combination h
      have h2 := congrArg δ' h1
      simp only [Derivation.leibniz, δ'a, δ'z, hM1, hP1, smul_eq_mul, mul_zero, mul_one,
        add_zero] at h2
      exact absurd h2 haz
  refine ⟨key.1, key.2, ?_⟩
  rwa [key.1, key.2, mul_zero, sub_zero, sub_zero] at heq

/-- **Two owners.**  With distinct monics of unit slope, `eq:two-brackets` and gauges missing
`h_H` equate the parentheses, and then both vanish. -/
theorem two_owner_brackets (δ : Derivation ℤ K K) {a z ν μ ν' μ' χ χ' : K} (δa : δ a = 0)
    (δz : δ z = 0) (hχ : δ χ = 1) (hχ' : δ χ' = 1) (hne : χ ≠ χ') (hν : δ ν = 0) (hμ : δ μ = 0)
    (hν' : δ ν' = 0) (hμ' : δ μ' = 0)
    (heq : χ' * (z * ν - a * μ) = χ * (z * ν' - a * μ')) : z * ν = a * μ ∧ z * ν' = a * μ' := by
  have h : z * ν - a * μ = z * ν' - a * μ' := by
    have h := congrArg δ heq
    simpa only [Derivation.leibniz, map_sub, δa, δz, hχ, hχ', hν, hμ, hν', hμ', smul_eq_mul,
      mul_zero, mul_one, add_zero, zero_add, sub_zero] using h
  have h0 : z * ν - a * μ = 0 := by
    rw [← h] at heq
    have : (χ' - χ) * (z * ν - a * μ) = 0 := by linear_combination heq
    exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 hne.symm)
  exact ⟨sub_eq_zero.1 h0, sub_eq_zero.1 (h ▸ h0)⟩

/-- **The upper intervals are nested or disjoint.**  For steps `D ∣ D'`, an interval
`[x, x + c mod D]` with `D ∣ x` lies inside `[y, y + c mod D']`, `D' ∣ y`, or misses it. -/
theorem interval_nested_or_disjoint {c D D' x y : ℕ} (hD : 0 < D) (hDD : D ∣ D') (hx : D ∣ x)
    (hy : D' ∣ y) :
    Set.Icc x (x + c % D) ⊆ Set.Icc y (y + c % D') ∨
      Disjoint (Set.Icc x (x + c % D)) (Set.Icc y (y + c % D')) := by
  have hρ : c % D < D := Nat.mod_lt _ hD
  have h1 := Nat.mod_add_div (c % D') D
  rw [Nat.mod_mod_of_dvd c hDD] at h1
  have hyD : D ∣ y := hDD.trans hy
  have disj : x + c % D < y ∨ y + c % D' < x →
      Disjoint (Set.Icc x (x + c % D)) (Set.Icc y (y + c % D')) := by
    intro h
    rw [Set.disjoint_left]
    intro t ht ht'
    simp only [Set.mem_Icc] at ht ht'
    omega
  rcases lt_or_ge x y with hxy | hxy
  · have := Nat.le_of_dvd (by omega) (Nat.dvd_sub hyD hx)
    exact Or.inr (disj (Or.inl (by omega)))
  by_cases hout : y + c % D' < x
  · exact Or.inr (disj (Or.inr hout))
  refine Or.inl (Set.Icc_subset_Icc hxy ?_)
  obtain ⟨k, hk⟩ := Nat.dvd_sub hx hyD
  have h2 : D * k < D * (c % D' / D + 1) := by
    rw [Nat.mul_add, Nat.mul_one]
    omega
  have h3 := Nat.mul_le_mul_left D (Nat.lt_succ_iff.1 (Nat.lt_of_mul_lt_mul_left h2))
  omega

end SkewExistenceAyb.Slab
