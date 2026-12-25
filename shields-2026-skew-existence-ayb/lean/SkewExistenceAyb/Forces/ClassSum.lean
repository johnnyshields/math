/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import Mathlib

/-!
# `subsec:bottom-cycle`: the class sums of the first paragraph

The equation of `eq:column-sum` at `K = A_0 + i` is
`∑_h c_{A_h} Δ_{A_h} P_{K - A_h}(s) + T s = 0`, `T = c_{A_0} Δ_{A_0} P_i + c_{A_0+i} Δ_i B`,
on the cycle of length `b`, with the earlier shifts `A_h` in the subgroup `H` of multiples of
`t_1` and `T` of period `t_1`.

* `class_sum`: on a coset of `H` carrying no exception the sum over the coset kills the earlier
  terms, so `T = 0` there.
* `coefficient_eq_zero`: below the first moved grade, one exception-free coset on which `B` moves
  gives `c_{A_0+i} = 0`.
-/

namespace SkewExistenceAyb.Forces

open Finset

variable {G K ι : Type*} [AddCommGroup G] [Field K] [CharZero K]

/-- **The class sum.**  Shifts in a finite subgroup `H` disappear from the sum over a coset of
`H`, on which an `H`-periodic `T` is constant. -/
theorem class_sum (H : AddSubgroup G) [Finite H] (s : Finset ι) (α : ι → G)
    (hα : ∀ h ∈ s, α h ∈ H) (F : ι → G → K) (T : G → K) (hT : ∀ x, ∀ g ∈ H, T (x + g) = T x)
    (x : G) (eq : ∀ g : H, ∑ h ∈ s, (F h (x + g + α h) - F h (x + g)) + T (x + g) = 0) :
    T x = 0 := by
  have := Fintype.ofFinite H
  have shift : ∀ h ∈ s, ∑ g : H, (F h (x + g + α h) - F h (x + g)) = 0 := by
    intro h hh
    rw [sum_sub_distrib, sub_eq_zero]
    refine Fintype.sum_equiv (Equiv.addRight (⟨α h, hα h hh⟩ : H)) _ _ fun g => ?_
    simp [add_assoc]
  have total : ∑ g : H, (∑ h ∈ s, (F h (x + g + α h) - F h (x + g)) + T (x + g)) = 0 :=
    sum_eq_zero fun g _ => eq g
  rw [sum_add_distrib, sum_comm, sum_eq_zero shift, zero_add,
    sum_congr rfl fun (g : H) _ => hT x g g.2, sum_const, nsmul_eq_mul] at total
  refine (mul_eq_zero.1 total).resolve_left ?_
  exact_mod_cast Finset.card_ne_zero.2 ⟨(0 : H), mem_univ _⟩

/-- **The earlier coefficients vanish.**  `P` and `B` are `H`-periodic in their increments,
`x + H` carries no exception, the earlier grade is not moved by `A_0` at `x`, and `B` is moved by
`i` there. -/
theorem coefficient_eq_zero (H : AddSubgroup G) [Finite H] (s : Finset ι) (α : ι → G)
    (hα : ∀ h ∈ s, α h ∈ H) (F : ι → G → K) (P B : G → K) (A i : G) (c₀ cᵢ : K)
    (hP : ∀ x, ∀ g ∈ H, P (x + g + A) - P (x + g) = P (x + A) - P x)
    (hB : ∀ x, ∀ g ∈ H, B (x + g + i) - B (x + g) = B (x + i) - B x)
    (x : G) (eq : ∀ g : H, ∑ h ∈ s, (F h (x + g + α h) - F h (x + g))
      + (c₀ * (P (x + g + A) - P (x + g)) + cᵢ * (B (x + g + i) - B (x + g))) = 0)
    (still : P (x + A) = P x) (moved : B (x + i) ≠ B x) : cᵢ = 0 := by
  have h := class_sum H s α hα F
    (fun y => c₀ * (P (y + A) - P y) + cᵢ * (B (y + i) - B y))
    (fun y g hg => by rw [hP y g hg, hB y g hg]) x eq
  rw [still, sub_self, mul_zero, zero_add] at h
  exact (mul_eq_zero.1 h).resolve_right (sub_ne_zero.2 moved)

end SkewExistenceAyb.Forces
