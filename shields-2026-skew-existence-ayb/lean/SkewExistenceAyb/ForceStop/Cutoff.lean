/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import Mathlib

/-!
# `eq:last-cutoff`: descending triangularity of the directions

The last step of `subsec:charge-derivative`: from the vanishing of the directional derivatives
`∇_y = ∑_{t ≥ y} g[t - y] ∂_t` to that of the partial derivatives, and from the nodes of
`eq:charged-edge` to the coefficient `α_x`.
-/

namespace SkewExistenceAyb.ForceStop

open Finset

variable {R K : Type*} [CommRing R] [Field K] [Algebra R K]

/-- **Descending triangularity.**  With `g 0 = 1` and finitely many letters (`∂_t F = 0` for
`t ≥ M`), vanishing of `∇_y F` for all `y ≥ Y` gives `∂_y F = 0` for all `y ≥ Y`. -/
theorem partial_eq_zero_of_directions (der : ℕ → Derivation R K K) (g : ℕ → K) (g0 : g 0 = 1)
    (F : K) {M Y : ℕ} (far : ∀ t, M ≤ t → der t F = 0)
    (dir : ∀ y, Y ≤ y → ∑ t ∈ Ico y M, g (t - y) * der t F = 0) :
    ∀ y, Y ≤ y → der y F = 0 := by
  suffices h : ∀ n y, M - y = n → Y ≤ y → der y F = 0 from fun y hy => h _ y rfl hy
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro y hn hy
    by_cases hM : M ≤ y
    · exact far y hM
    have h := dir y hy
    rw [sum_eq_single_of_mem y (mem_Ico.2 ⟨le_rfl, by omega⟩) fun t ht ne => by
      have := mem_Ico.1 ht
      rw [ih (M - t) (by omega) t rfl (by omega), mul_zero]] at h
    rwa [Nat.sub_self, g0, one_mul] at h

/-- **`eq:last-cutoff` from `eq:charged-edge`.**  If `N₁ - N₀ = c α Γ` with `c ≠ 0`, `Γ ≠ 0`, and
`∂` kills both nodes, `c` and `Γ`, then `∂ α = 0`. -/
theorem partial_coefficient_eq_zero (der : Derivation R K K) {N₀ N₁ c α Γ : K} (c0 : c ≠ 0)
    (Γ0 : Γ ≠ 0) (edge : N₁ - N₀ = c * α * Γ) (h₀ : der N₀ = 0) (h₁ : der N₁ = 0)
    (hc : der c = 0) (hΓ : der Γ = 0) : der α = 0 := by
  have h := congrArg der edge
  rw [map_sub, h₀, h₁, sub_zero, Derivation.leibniz, Derivation.leibniz, hΓ, hc] at h
  simp only [smul_eq_mul, mul_zero, zero_add, add_zero] at h
  exact (mul_eq_zero.1 ((mul_eq_zero.1 h.symm).resolve_left Γ0)).resolve_left c0

end SkewExistenceAyb.ForceStop
