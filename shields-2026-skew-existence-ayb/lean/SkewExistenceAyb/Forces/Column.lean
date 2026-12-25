/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Forces.Top

/-!
# `eq:column-unit` and the top functional

Two weak squares with the same forcing differ by a homogeneous input on the union of their inputs
over the common tests.  With `c = -M_{1/u} d` the column differences, `d = -u c`, so from the first
nonzero row `A` on, `-d / c_A = u Θ`, `Θ_m = c_{A+m} / c_A`.  Below the date of the top level the
only nonzero differences are at the rows of the levels (`eq:force-chain`), which is
`eq:ending-line` at the top; above it `u Θ` is the continued input, with `Q = Θ`.

* `solution_sub_mem_homog`: the difference of the two solutions.
* `column_unit`: `u c` is that difference with the sign changed.
* `top_of_columns`: the top functional of `lem:whole-force` vanishes for `η = c_{T+w} / c_T`.

The hypotheses on the window (that `u c` solves the tests of the slab past the date and is
supported on its inputs there) are what `solution_sub_mem_homog` gives for the slab following the
two windows; that the column differences of the free head are those two solutions is not proved
here.
-/

namespace SkewExistenceAyb.Forces

open Finset Matrix SkewGluing SkewExistenceAyb.LastColumn SkewExistenceAyb.LastColumn.WeakMask
open PowerSeries (coeff)

variable {n : ℕ}

/-- **Two weak solves of one forcing** differ by a homogeneous input. -/
theorem solution_sub_mem_homog {L₁ L₂ : Matrix (Fin (n + 1)) (Fin (n + 1)) HField}
    {S₁ P₁ S₂ P₂ : Finset (Fin (n + 1))} (h₁ : IsPaddedInverse (heatSquare n) S₁ P₁ L₁)
    (h₂ : IsPaddedInverse (heatSquare n) S₂ P₂ L₂) (g : Fin (n + 1) → HField) :
    L₁ *ᵥ g - L₂ *ᵥ g ∈ homog (S₁ ∪ S₂) (P₁ ∩ P₂) := by
  have supp : ∀ (L : Matrix (Fin (n + 1)) (Fin (n + 1)) HField) (S P : Finset (Fin (n + 1))),
      IsPaddedInverse (heatSquare n) S P L → ∀ x, x ∉ S → (L *ᵥ g) x = 0 := by
    intro L S P h x hx
    change ∑ p, L x p * g p = 0
    exact sum_eq_zero fun p _ => by
      rw [show L x p = 0 from by_contra fun c => hx (h.support _ _ c).1, zero_mul]
  have solve : ∀ (L : Matrix (Fin (n + 1)) (Fin (n + 1)) HField) (S P : Finset (Fin (n + 1))),
      IsPaddedInverse (heatSquare n) S P L → ∀ p ∈ P, (heatSquare n *ᵥ (L *ᵥ g)) p = g p := by
    intro L S P h p hp
    rw [mulVec_mulVec]
    change ∑ q, (heatSquare n * L) p q * g q = g p
    rw [sum_eq_single p]
    · rw [h.right p hp p hp, ite_eq_left rfl, one_mul]
    · intro q _ hq
      by_cases hqP : q ∈ P
      · rw [h.right p hp q hqP, ite_eq_right hq.symm, zero_mul]
      · rw [show (heatSquare n * L) p q = 0 from by
          rw [mul_apply]
          exact sum_eq_zero fun x _ => by
            rw [show L x q = 0 from by_contra fun c => hqP (h.support _ _ c).2, mul_zero],
          zero_mul]
    · exact fun c => absurd (mem_univ _) c
  refine mem_homog.2 ⟨fun x hx => ?_, fun p hp => ?_⟩
  · rw [mem_union, not_or] at hx
    rw [Pi.sub_apply, supp L₁ S₁ P₁ h₁ x hx.1, supp L₂ S₂ P₂ h₂ x hx.2, sub_zero]
  · rw [mem_inter] at hp
    rw [mulVec_sub, Pi.sub_apply, solve L₁ S₁ P₁ h₁ p hp.1, solve L₂ S₂ P₂ h₂ p hp.2, sub_self]

/-- **`eq:column-unit`.**  If `c` is the column of differences, `c = -M_{1/u} d`, then
`u c = -d`. -/
theorem column_unit (u : PowerSeries HField) (u0 : coeff 0 u = 1) (d c : Fin (n + 1) → HField)
    (hc : c = -(toep n u⁻¹ *ᵥ d)) (C : PowerSeries HField) (hC : ∀ y, coeff y.val C = c y) :
    vec n (u * C) = -d := by
  have uc : PowerSeries.constantCoeff u ≠ 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, u0]
    exact one_ne_zero
  set D : PowerSeries HField :=
    PowerSeries.mk fun t => if h : t < n + 1 then d ⟨t, h⟩ else 0 with hD
  have dv : vec n D = d := by
    funext i
    rw [vec, hD, PowerSeries.coeff_mk, dite_eq_left i.isLt]
  have cv : vec n C = vec n (-(u⁻¹ * D)) := by
    have : vec n C = c := funext hC
    rw [this, hc, ← dv, toep_mulVec_vec]
    funext i
    simp only [vec, Pi.neg_apply, map_neg]
  calc vec n (u * C) = toep n u *ᵥ vec n C := (toep_mulVec_vec _ _).symm
    _ = toep n u *ᵥ vec n (-(u⁻¹ * D)) := by rw [cv]
    _ = vec n (u * -(u⁻¹ * D)) := toep_mulVec_vec _ _
    _ = -d := by
      rw [mul_neg, ← mul_assoc, PowerSeries.mul_inv_cancel _ uc, one_mul, ← dv]
      funext i
      simp only [vec, Pi.neg_apply, map_neg]

/-- **The top functional vanishes** for `η = c_{T+w} / c_T`.

`c` are the column differences.  The level `h` sits at the row `A h` and has date `T - A h`; `k`
is the top level, with the least row.  `Θ = ∑_m (c_{A_k+m} / c_{A_k}) z^m`.

* `chain`: below `T` the only nonzero differences from `A_k` on are at the rows of the levels
  (`eq:force-chain`).
* `supp`, `test`: past the date, `u Θ` solves the slab (the continued `eq:column-unit`).
* `suppg`, `testg`: the unit continues along the gaps. -/
theorem top_of_columns (s : Finset ℕ) (c : ℕ → HField) (A : ℕ → ℕ) (T k : ℕ) (ks : k ∈ s)
    (rows : ∀ h ∈ s, A k ≤ A h ∧ A h < T) (inj : Set.InjOn A s) (cT : c T ≠ 0)
    (ck : c (A k) ≠ 0)
    (chain : ∀ y, A k ≤ y → y < T → (∀ h ∈ s, A h ≠ y) → c y = 0)
    (u : PowerSeries HField) (u0 : coeff 0 u = 1)
    (slab : WeakMask n) (gap : ℕ → WeakMask n)
    (supp : ∀ x : Fin (n + 1), x ∉ slab.S → coeff (T - A k + x.val)
      (u * PowerSeries.mk fun m => c (A k + m) / c (A k)) = 0)
    (test : ∀ p ∈ slab.P, coeff (T - A k + p.val)
      (hS * (u * PowerSeries.mk fun m => c (A k + m) / c (A k))) = 0)
    (suppg : ∀ h ∈ s, ∀ x : Fin (n + 1), x ∉ (gap h).S → coeff (T - A h + x.val) u = 0)
    (testg : ∀ h ∈ s, ∀ p ∈ (gap h).P, coeff (T - A h + p.val) (hS * u) = 0)
    (w : Fin (n + 1)) :
    ∑ h ∈ s, c (A h) / c (A k) * ∑ l : Fin (n + 1),
      ((gap h).stopPostRow u w (c (T + w.val) / c T) l
        - slab.stopPostRow u w (c (T + w.val) / c T) l) * postForce u (T - A h) l.val = 0 := by
  set Θ : PowerSeries HField := PowerSeries.mk fun m => c (A k + m) / c (A k) with hΘ
  set a := T - A k with ha
  set y : PowerSeries HField := PowerSeries.mk fun m => coeff (a + m) (u * Θ) with hy
  have whole : (PowerSeries.trunc a (u * Θ) : PowerSeries HField) + PowerSeries.X ^ a * y
      = u * Θ := by
    ext t
    rw [map_add, Polynomial.coeff_coe, PowerSeries.coeff_trunc, PowerSeries.coeff_X_pow_mul',
      hy]
    simp only [PowerSeries.coeff_mk]
    by_cases ht : t < a
    · rw [ite_eq_left ht, ite_eq_right (by omega), add_zero]
    · rw [ite_eq_right ht, ite_eq_left (by omega), zero_add, Nat.add_sub_cancel' (by omega)]
  have Ak := rows k ks
  have le : ∀ h ∈ s, T - A h ≤ a := fun h hh => by
    have := rows h hh
    omega
  have pos : ∀ h ∈ s, 0 < T - A h := fun h hh => by
    have := rows h hh
    omega
  -- the line: `Θ` and the sum over the levels agree below the date
  have line : PowerSeries.X ^ a ∣ u * Θ - u * ∑ h ∈ s,
      PowerSeries.C (c (A h) / c (A k)) * PowerSeries.X ^ (a - (T - A h)) := by
    rw [← mul_sub]
    refine Dvd.dvd.mul_left (PowerSeries.X_pow_dvd_iff.2 fun m hm => ?_) _
    have e : ∀ h ∈ s, a - (T - A h) = A h - A k := fun h hh => by
      have := rows h hh
      omega
    rw [map_sub, map_sum, hΘ, PowerSeries.coeff_mk, sub_eq_zero]
    by_cases hit : ∃ h ∈ s, A h = A k + m
    · obtain ⟨h, hh, eh⟩ := hit
      rw [sum_eq_single h]
      · rw [PowerSeries.coeff_C_mul_X_pow, ite_eq_left (by rw [e h hh]; omega), eh]
      · intro i hi ne
        rw [PowerSeries.coeff_C_mul_X_pow, ite_eq_right]
        rw [e i hi]
        intro c'
        have := (rows i hi).1
        exact ne (inj (mem_coe.2 hi) (mem_coe.2 hh) (by omega))
      · exact fun c' => absurd hh c'
    · rw [chain (A k + m) (Nat.le_add_right _ _) (by omega) fun h hh c' => hit ⟨h, hh, c'⟩,
        zero_div, sum_eq_zero]
      intro h hh
      rw [PowerSeries.coeff_C_mul_X_pow, ite_eq_right]
      rw [e h hh]
      intro c'
      have := (rows h hh).1
      exact hit ⟨h, hh, by omega⟩
  -- the quotient is `Θ`
  have quotient : u * Θ * u⁻¹ = Θ := by
    have uc : PowerSeries.constantCoeff u ≠ 0 := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, u0]
      exact one_ne_zero
    rw [mul_right_comm, PowerSeries.mul_inv_cancel _ uc, one_mul]
  refine top_of_quotient s (fun h => c (A h) / c (A k)) (fun h => T - A h) a le pos u (u * Θ)
    u0 line slab gap y (fun x hx => ?_) (fun p hp => ?_) suppg testg w _ ?_
  · rw [hy, PowerSeries.coeff_mk]
    exact supp x hx
  · rw [whole]
    exact test p hp
  · rw [whole, quotient, hΘ]
    simp only [PowerSeries.coeff_mk]
    rw [show A k + (a + w.val) = T + w.val by omega, show A k + a = T by omega]
    field_simp

/-- The hypotheses of `top_of_columns` are consistent with `c_T ≠ 0`: one level, `u = 1`,
`c_0 = 1`, `c_1 = -h_1`, a one-position slab and an empty gap.  This is a degenerate instance. -/
example : ∃ (c : ℕ → HField) (slab gap : WeakMask 0), c 1 ≠ 0 ∧ c 0 ≠ 0 ∧
    (∀ x : Fin 1, x ∉ slab.S → coeff (1 + x.val)
      (1 * PowerSeries.mk fun m => c (0 + m) / c 0) = 0) ∧
    (∀ p ∈ slab.P, coeff (1 + p.val) (hS * (1 * PowerSeries.mk fun m => c (0 + m) / c 0)) = 0) ∧
    ∀ x : Fin 1, x ∉ gap.S → coeff (1 + x.val) (1 : PowerSeries HField) = 0 := by
  set c : ℕ → HField := fun y => if y = 0 then 1 else if y = 1 then -hK 1 else 0 with hc
  have h1 : hK 1 ≠ 0 := by
    intro h
    have := dh_hK 1 1
    rw [h, dh_zero, ite_eq_left (by rfl)] at this
    exact zero_ne_one this
  have Θ : (PowerSeries.mk fun m => c (0 + m) / c 0)
      = 1 - PowerSeries.C (hK 1) * PowerSeries.X := by
    ext m
    rw [PowerSeries.coeff_mk, map_sub, PowerSeries.coeff_one, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_X, zero_add]
    rcases m with _ | _ | m
    · simp [hc]
    · simp [hc]
    · simp [hc]
  refine ⟨c, { S := {0}, P := {0}, card_eq := rfl, weak := fun _ => le_rfl },
    { S := ∅, P := ∅, card_eq := rfl, weak := fun _ => le_rfl }, ?_, by simp [hc], ?_, ?_, ?_⟩
  · simpa [hc] using h1
  · intro x hx
    exact absurd (mem_singleton.2 (Subsingleton.elim x 0)) hx
  · intro p _
    have p0 : p.val = 0 := by omega
    have H1 : coeff 1 (hS : PowerSeries HField) = hK 1 := PowerSeries.coeff_mk _ _
    have H0 : coeff 0 (hS : PowerSeries HField) = 1 := by
      rw [hS, PowerSeries.coeff_mk]
      rw [hK, hPos_zero, map_one]
    rw [p0, add_zero, one_mul, Θ, mul_sub, mul_one, map_sub, mul_left_comm,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_mul_X, H1, H0, mul_one, sub_self]
  · intro x _
    rw [PowerSeries.coeff_one, ite_eq_right (by omega)]

end SkewExistenceAyb.Forces
