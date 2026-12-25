/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.CyclicPass.Grades

/-!
# From the box equation to the telescoped identity on a regular class

`subsec:equal-head`, used again for the layer at `n` in `subsec:shifted-axis`: at the grade
`v = n - u₀` the carrier `a` lies on `r ℤ` and `j` is a regular position.  Subtracting the equation
at the literal-zero placement `(0, a + j, k)` from the equation at `(a, j, k)` removes the higher
moving products, the products of the two other legs at the current grade, and the lower terms of
the third leg, and leaves
`t(a + j) - t(j) = x_a^{u₀} (W_v(j) - W_v(j + a + u₀)) + C_a(j)`
with `t` the lower sum on the `j`-leg and `C_a` the lower sum on the `a`-leg.
-/

namespace SkewExistenceAyb.CyclicPass

open Finset

variable {K : Type*} [Field K]

/-- The lower sum on the `j`-leg, `t(j)`: the third argument is read in the class of `B - n - j`
because the lists of lower grades have period `r`. -/
def legSum (x W : ℕ → ℕ → K) (n u₀ B j : ℕ) : K :=
  ∑ u ∈ Ico (u₀ + 1) (n + 1), x u j * (W (n - u) (B - n - j) - W (n - u) (B - n + u))

/-- The lower sum on the `a`-leg against the position `j`, `C_a(j)`. -/
def armSum (x W : ℕ → ℕ → K) (n u₀ a j : ℕ) : K :=
  ∑ u ∈ Ico (u₀ + 1) (n + 1), x u a * (W (n - u) j - W (n - u) (j + u))

/-- **The telescoped identity on a regular class.**  Taken as hypotheses: the equations at
`(a, j, k)` and at `(0, a + j, k)`, the vanishing of the higher moving products on both triples,
the vanishing of the three moving products of the other legs at the current grade, the period `r`
of the lists of lower grades, and that the literal zero has no carrier entry. -/
theorem regular_telescope (x W : ℕ → ℕ → K) {n u₀ r a j k B : ℕ} (hu₀ : u₀ ≤ n)
    (hk : a + j + k + n = B) (hra : r ∣ a)
    (per : ∀ u, u₀ < u → u ≤ n → ∀ b, W (n - u) (b + r) = W (n - u) b)
    (x0 : ∀ u, x u 0 = 0)
    (hi₁ : ∀ u < u₀, triple x W n u a j k = 0)
    (hi₂ : ∀ u < u₀, triple x W n u 0 (a + j) k = 0)
    (cur₁ : mv x W n u₀ j k = 0) (cur₂ : mv x W n u₀ k a = 0)
    (cur₃ : mv x W n u₀ (a + j) k = 0) (cur₄ : mv x W n u₀ k 0 = 0)
    (heq₁ : cycSum x W n a j k = 0) (heq₂ : cycSum x W n 0 (a + j) k = 0) :
    legSum x W n u₀ B (a + j) - legSum x W n u₀ B j
      = mv x W n u₀ a j + armSum x W n u₀ a j := by
  have m0 : ∀ u b, mv x W n u 0 b = 0 := fun u b => by simp [mv, x0]
  have S₁ : ∑ u ∈ Ico (u₀ + 1) (n + 1), triple x W n u a j k
      = armSum x W n u₀ a j + legSum x W n u₀ B j
        + ∑ u ∈ Ico (u₀ + 1) (n + 1), x u k * (W (n - u) 0 - W (n - u) (k + u)) := by
    unfold armSum legSum
    rw [← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun u hu => ?_
    rw [mem_Ico] at hu
    have p := per u (by omega) (by omega)
    unfold triple mv
    have e1 : W (n - u) (j + a + u) = W (n - u) (j + u) := by
      rw [show j + a + u = (j + u) + a by ring]
      exact periodic_of_dvd p hra _
    have e2 : W (n - u) k = W (n - u) (B - n - j) := by
      rw [show B - n - j = k + a by omega]
      exact (periodic_of_dvd p hra _).symm
    have e3 : W (n - u) (k + j + u) = W (n - u) (B - n + u) := by
      rw [show B - n + u = (k + j + u) + a by omega]
      exact (periodic_of_dvd p hra _).symm
    have e4 : W (n - u) a = W (n - u) 0 := by simpa using periodic_of_dvd p hra 0
    have e5 : W (n - u) (a + k + u) = W (n - u) (k + u) := by
      rw [show a + k + u = (k + u) + a by ring]
      exact periodic_of_dvd p hra _
    rw [e1, e2, e3, e4, e5]
  have S₂ : ∑ u ∈ Ico (u₀ + 1) (n + 1), triple x W n u 0 (a + j) k
      = legSum x W n u₀ B (a + j)
        + ∑ u ∈ Ico (u₀ + 1) (n + 1), x u k * (W (n - u) 0 - W (n - u) (k + u)) := by
    unfold legSum
    rw [← sum_add_distrib]
    refine sum_congr rfl fun u hu => ?_
    unfold triple mv
    rw [x0, zero_mul, zero_add, show B - n - (a + j) = k by omega,
      show k + (a + j) + u = B - n + u by omega, show 0 + k + u = k + u by ring]
  have t₁ : triple x W n u₀ a j k = mv x W n u₀ a j := by
    unfold triple
    rw [cur₁, cur₂]
    ring
  have t₂ : triple x W n u₀ 0 (a + j) k = 0 := by
    unfold triple
    rw [m0, cur₃, cur₄]
    ring
  rw [cycSum_split x W hu₀] at heq₁ heq₂
  rw [sum_eq_zero fun u hu => hi₁ u (mem_range.1 hu), zero_add, t₁, S₁] at heq₁
  rw [sum_eq_zero fun u hu => hi₂ u (mem_range.1 hu), zero_add, t₂, S₂] at heq₂
  linear_combination heq₂ - heq₁

end SkewExistenceAyb.CyclicPass
