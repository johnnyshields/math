/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.ValuationSquares

/-!
# A fraction regular at every prime of its denominator is a polynomial

If `x = N / ∏ p_C` for primes `p_C` of `Λ`, and `x` is regular at each `p_C` (it is a quotient whose
denominator is prime to `p_C`), then `∏ p_C` divides `N`.  The primes of the product need not be
distinct.

Sorry-free.
-/

namespace SkewRestorationBash

open SkewGluing SkewCornerDescent.Matrix

/-- `x` is regular at the prime `π`: a quotient of polynomials with denominator prime to `π`. -/
def RegAt (π : Lambda) (x : actualField) : Prop :=
  ∃ f g : Lambda, ¬ π ∣ g ∧ x = originalMap f / originalMap g

/-- **Regular at every prime of the denominator implies divisibility.** -/
theorem prod_dvd_of_regAt {ι : Type*} (S : Finset ι) (p : ι → Lambda)
    (hp : ∀ C ∈ S, Prime (p C)) :
    ∀ N : Lambda, (∀ C ∈ S, RegAt (p C) (originalMap N / originalMap (∏ C ∈ S, p C))) →
      (∏ C ∈ S, p C) ∣ N := by
  classical
  induction S using Finset.induction_on with
  | empty => intro N _; simp
  | insert a S ha ih =>
    intro N hreg
    have hpa : Prime (p a) := hp a (Finset.mem_insert_self a S)
    have hS : ∀ C ∈ S, Prime (p C) := fun C hC => hp C (Finset.mem_insert_of_mem hC)
    have hD0 : (∏ C ∈ S, p C) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun C hC => (hS C hC).ne_zero
    have hprod : (∏ C ∈ insert a S, p C) = p a * ∏ C ∈ S, p C := Finset.prod_insert ha
    have hDD0 : originalMap (p a * ∏ C ∈ S, p C) ≠ 0 :=
      (map_ne_zero_iff _ originalMap_injective).2 (mul_ne_zero hpa.ne_zero hD0)
    obtain ⟨f, g, hg, hx⟩ := hreg a (Finset.mem_insert_self a S)
    have hg0 : originalMap g ≠ 0 := by
      intro h
      have : g = 0 := originalMap_injective (by rw [h, map_zero])
      exact hg (this ▸ dvd_zero _)
    rw [hprod] at hx
    have h1 : originalMap (N * g) = originalMap (f * (p a * ∏ C ∈ S, p C)) := by
      rw [map_mul, map_mul]
      field_simp at hx
      linear_combination hx
    have h2 : N * g = f * (p a * ∏ C ∈ S, p C) := originalMap_injective h1
    have h3 : p a ∣ N * g := ⟨f * ∏ C ∈ S, p C, by rw [h2]; ring⟩
    have h4 : p a ∣ N := by
      rcases hpa.dvd_or_dvd h3 with h | h
      · exact h
      · exact absurd h hg
    obtain ⟨N', rfl⟩ := h4
    have hpa0 : originalMap (p a) ≠ 0 := (map_ne_zero_iff _ originalMap_injective).2 hpa.ne_zero
    have hD0' : originalMap (∏ C ∈ S, p C) ≠ 0 :=
      (map_ne_zero_iff _ originalMap_injective).2 hD0
    have key : ∏ C ∈ S, p C ∣ N' := by
      apply ih hS N'
      intro C hC
      have hr := hreg C (Finset.mem_insert_of_mem hC)
      obtain ⟨f', g', hg', hx'⟩ := hr
      refine ⟨f', g', hg', ?_⟩
      rw [← hx', hprod, map_mul, map_mul]
      field_simp
    rw [hprod]
    exact mul_dvd_mul_left _ key

end SkewRestorationBash
