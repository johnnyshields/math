/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.CyclicPass.Grades
import SkewExistenceAyb.Shifted.SingularSites

/-!
# From the box equation to the cyclic equation on the singular class

`subsec:equal-head`, used again for the layer at `n` in `subsec:shifted-axis`: at the grade
`v = n - u₀` and the class `r ℤ / P ℤ`, the higher moving products vanish, the lists of lower
grades have period `r`, and the third leg cannot move.  The cyclic sum of `eq:minimum-products`
at `(a, j, k)` with `a, j` on `r ℤ` then separates into a function of `a` and a function of `j`,
the hypothesis of `Shifted.singular_products_vanish`, and every moving product on the cycle
vanishes.
-/

namespace SkewExistenceAyb.CyclicPass

open Finset

variable {K : Type*} [Field K]

/-- The lower sum on one small leg: `∑_{u > u₀} x_t^u (W_{n-u}(0) - W_{n-u}(u))`. -/
def lowerSum (x W : ℕ → ℕ → K) (n u₀ t : ℕ) : K :=
  ∑ u ∈ Ico (u₀ + 1) (n + 1), x u t * (W (n - u) 0 - W (n - u) u)

/-- At a lower cost the two small legs have the one-argument values of the lists of period `r`. -/
theorem lower_pair (x W : ℕ → ℕ → K) {n r a j k B u : ℕ} (hun : u ≤ n)
    (hk : a + j + k + n = B) (refl : Reflect W B) (hra : r ∣ a) (hrj : r ∣ j)
    (per : ∀ b, W (n - u) (b + r) = W (n - u) b) :
    mv x W n u a j + mv x W n u j k
      = x u a * (W (n - u) 0 - W (n - u) u) + x u j * (W (n - u) 0 - W (n - u) u) := by
  rw [mv_mate x W refl hun hk]
  unfold mv
  have e1 : W (n - u) j = W (n - u) 0 := by
    simpa using periodic_of_dvd per hrj 0
  have e2 : W (n - u) (j + a + u) = W (n - u) u := by
    have := periodic_of_dvd per (dvd_add hrj hra) u
    rw [show j + a + u = u + (j + a) by ring]
    exact this
  have e3 : W (n - u) a = W (n - u) 0 := by simpa using periodic_of_dvd per hra 0
  have e4 : W (n - u) (a + j + u) = W (n - u) u := by
    have := periodic_of_dvd per (dvd_add hra hrj) u
    rw [show a + j + u = u + (a + j) by ring]
    exact this
  rw [e1, e2, e3, e4]

/-- **The cyclic equation on the singular class, separated form.**  At the cost `u₀` of grade
`v = n - u₀` the two moving products on the small legs `a, j` sum to a function of `a` plus a
function of `j`. -/
theorem singular_separated (x W : ℕ → ℕ → K) {n u₀ r a j k B : ℕ} (hu₀ : u₀ ≤ n)
    (hk : a + j + k + n = B) (refl : Reflect W B) (hra : r ∣ a) (hrj : r ∣ j)
    (per : ∀ u, u₀ < u → u ≤ n → ∀ b, W (n - u) (b + r) = W (n - u) b)
    (hi : ∀ u < u₀, triple x W n u a j k = 0)
    (third : ∀ u, u₀ ≤ u → u ≤ n → mv x W n u k a = 0)
    (heq : cycSum x W n a j k = 0) :
    mv x W n u₀ a j + mv x W n u₀ j a
      = -(lowerSum x W n u₀ a + lowerSum x W n u₀ j) := by
  rw [cycSum_split x W hu₀] at heq
  rw [sum_eq_zero fun u hu => hi u (mem_range.1 hu), zero_add] at heq
  have low : ∑ u ∈ Ico (u₀ + 1) (n + 1), triple x W n u a j k
      = lowerSum x W n u₀ a + lowerSum x W n u₀ j := by
    unfold lowerSum
    rw [← sum_add_distrib]
    refine sum_congr rfl fun u hu => ?_
    rw [mem_Ico] at hu
    unfold triple
    rw [third u (by omega) (by omega), add_zero,
      lower_pair x W (by omega) hk refl hra hrj (per u (by omega) (by omega))]
  rw [low] at heq
  unfold triple at heq
  rw [third u₀ le_rfl hu₀, add_zero, mv_mate x W refl hu₀ hk] at heq
  linear_combination heq

end SkewExistenceAyb.CyclicPass
