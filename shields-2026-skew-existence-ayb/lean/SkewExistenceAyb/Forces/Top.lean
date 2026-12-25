/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Forces.Short

/-!
# The top functional from the quotient of the two inputs

`v` is the input of the top level, `y` its continuation on the following slab, and the initial
unit `u` continues along every gap.  With `Q = v' / u`, `v'` the continued input, the translated
copies of `u` drop out of `Q` above the date, so the top functional vanishes as soon as
`Q[a + w] = η Q[a]`.

* `top_of_quotient`: that reduction.

That `Q` is read off the column ratios (`eq:column-unit` continued through the slab), so that
`Q[a + w] = α_w Q[a]` for the ratios `α_w` of `lem:whole-force`, is not proved.
-/

namespace SkewExistenceAyb.Forces

open Finset Matrix SkewGluing SkewExistenceAyb.LastColumn SkewExistenceAyb.LastColumn.WeakMask
open PowerSeries (coeff)

variable {n : ℕ}

/-- **The top functional vanishes** when the quotient of the continued top input by the initial
unit satisfies `Q[a + w] = η Q[a]` and the unit continues along the gaps. -/
theorem top_of_quotient (s : Finset ℕ) (γ : ℕ → HField) (date : ℕ → ℕ) (a : ℕ)
    (le : ∀ h ∈ s, date h ≤ a) (pos : ∀ h ∈ s, 0 < date h) (u v : PowerSeries HField)
    (u0 : coeff 0 u = 1)
    (line : PowerSeries.X ^ a ∣
      v - u * ∑ h ∈ s, PowerSeries.C (γ h) * PowerSeries.X ^ (a - date h))
    (slab : WeakMask n) (gap : ℕ → WeakMask n) (y : PowerSeries HField)
    (supp : ∀ x : Fin (n + 1), x ∉ slab.S → coeff x.val y = 0)
    (test : ∀ p ∈ slab.P, coeff (a + p.val)
      (hS * ((PowerSeries.trunc a v : PowerSeries HField) + PowerSeries.X ^ a * y)) = 0)
    (suppg : ∀ h ∈ s, ∀ x : Fin (n + 1), x ∉ (gap h).S → coeff (date h + x.val) u = 0)
    (testg : ∀ h ∈ s, ∀ p ∈ (gap h).P, coeff (date h + p.val) (hS * u) = 0)
    (w : Fin (n + 1)) (η : HField)
    (ratio : coeff (a + w.val)
        (((PowerSeries.trunc a v : PowerSeries HField) + PowerSeries.X ^ a * y) * u⁻¹)
      = η * coeff a
        (((PowerSeries.trunc a v : PowerSeries HField) + PowerSeries.X ^ a * y) * u⁻¹)) :
    ∑ h ∈ s, γ h * ∑ l : Fin (n + 1),
      ((gap h).stopPostRow u w η l - slab.stopPostRow u w η l) * postForce u (date h) l.val
        = 0 := by
  have uc : PowerSeries.constantCoeff u ≠ 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, u0]
    exact one_ne_zero
  set yg : ℕ → PowerSeries HField := fun h => PowerSeries.mk fun m => coeff (date h + m) u
    with hyg
  have whole : ∀ h, (PowerSeries.trunc (date h) u : PowerSeries HField)
      + PowerSeries.X ^ date h * yg h = u := by
    intro h
    ext k
    rw [map_add, Polynomial.coeff_coe, PowerSeries.coeff_trunc, PowerSeries.coeff_X_pow_mul',
      hyg]
    simp only [PowerSeries.coeff_mk]
    by_cases hk : k < date h
    · rw [ite_eq_left hk, ite_eq_right (by omega), add_zero]
    · rw [ite_eq_right hk, ite_eq_left (by omega), zero_add,
        Nat.add_sub_cancel' (by omega)]
  have e := force_functional s γ date a le u v line slab.inverse (fun h => (gap h).inverse)
    slab.isPaddedInverse (fun h _ => (gap h).isPaddedInverse) y yg supp test
    (fun h hh x hx => by
      rw [hyg]
      simp only [PowerSeries.coeff_mk]
      exact suppg h hh x hx)
    (fun h hh p hp => by rw [whole]; exact testg h hh p hp) w η
  simp only [stopPostRow_eq]
  rw [← e]
  set v' := (PowerSeries.trunc a v : PowerSeries HField) + PowerSeries.X ^ a * y with hv'
  set d := y - ∑ h ∈ s, PowerSeries.C (γ h) * yg h with hd
  have dv : vec n y - ∑ h ∈ s, γ h • vec n (yg h) = vec n d := by
    funext i
    rw [Pi.sub_apply, Finset.sum_apply, hd]
    simp only [vec, map_sub, map_sum, PowerSeries.coeff_C_mul, Pi.smul_apply, smul_eq_mul]
  have shifted : PowerSeries.X ^ a * d
      = v' - u * ∑ h ∈ s, PowerSeries.C (γ h) * PowerSeries.X ^ (a - date h) := by
    have each : ∀ h ∈ s, u * (PowerSeries.C (γ h) * PowerSeries.X ^ (a - date h))
        = PowerSeries.C (γ h) * PowerSeries.X ^ (a - date h)
            * (PowerSeries.trunc (date h) u : PowerSeries HField)
          + PowerSeries.X ^ a * (PowerSeries.C (γ h) * yg h) := by
      intro h hh
      have split : PowerSeries.X ^ a
          = (PowerSeries.X ^ (a - date h) * PowerSeries.X ^ date h : PowerSeries HField) := by
        rw [← pow_add, Nat.sub_add_cancel (le h hh)]
      conv_lhs => rw [← whole h]
      rw [split]
      ring
    rw [mul_sum, sum_congr rfl each, sum_add_distrib,
      ← trunc_line s γ date a le u v line, ← mul_sum, hd, hv']
    ring
  have coefficient : ∀ m : ℕ, coeff m (u⁻¹ * d) = coeff (a + m) (v' * u⁻¹) := by
    intro m
    have e1 : PowerSeries.X ^ a * (u⁻¹ * d) = v' * u⁻¹
        - ∑ h ∈ s, PowerSeries.C (γ h) * PowerSeries.X ^ (a - date h) := by
      rw [mul_left_comm, shifted, mul_sub, ← mul_assoc, PowerSeries.inv_mul_cancel _ uc,
        one_mul, mul_comm u⁻¹]
    have c := congrArg (coeff (a + m)) e1
    rw [add_comm a m, PowerSeries.coeff_X_pow_mul, add_comm m a, map_sub, map_sum,
      sum_eq_zero (fun h hh => ?_), sub_zero] at c
    · exact c
    · rw [PowerSeries.coeff_C_mul_X_pow, ite_eq_right]
      have := pos h hh
      have := le h hh
      omega
  have inv0 : coeff 0 u⁻¹ = 1 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.constantCoeff_inv,
      ← PowerSeries.coeff_zero_eq_constantCoeff_apply, u0, _root_.inv_one]
  have d0 : coeff 0 d = coeff a (v' * u⁻¹) := by
    have := coefficient 0
    rw [add_zero, PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul,
      ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      ← PowerSeries.coeff_zero_eq_constantCoeff_apply, inv0, one_mul] at this
    exact this
  rw [dv, toep_mulVec_vec]
  change coeff w.val (u⁻¹ * d) - η * coeff 0 d = 0
  rw [coefficient, d0, ratio, sub_self]

end SkewExistenceAyb.Forces
