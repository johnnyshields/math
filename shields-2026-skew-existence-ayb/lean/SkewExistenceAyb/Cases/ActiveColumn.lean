/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import Mathlib

/-!
# The two local calculations of a retained column (`subsec:active-column`)

The vanishing that follows from `eq:active-interior`, and the residue argument on `eq:active-pole`.
`eq:active-column` itself is `Coequal.active_column` in `ActiveSolve.lean`, which differentiates in
the letter in place of taking the residue.
-/

namespace SkewExistenceAyb.Induction

open Polynomial

/-- **After `eq:active-interior`**: let the leading coefficients `a` be supported on `p ℤ`, let an
interior of length `L < p` after `A` repeat the initial one, and let its two ends be opposite.
Then both ends and the whole interior vanish. -/
theorem active_interior_zero {K : Type*} [Field K] {a : ℕ → K} {p A L : ℕ}
    (supp : ∀ i, a i ≠ 0 → p ∣ i) (L0 : 0 < L) (Lp : L < p) (ends : a (A + L) = -a A)
    (inner : ∀ i, 0 < i → i < L → a (A + i) = a i) :
    a A = 0 ∧ a (A + L) = 0 ∧ ∀ i, 0 < i → i < L → a (A + i) = 0 := by
  have h0 : a A = 0 := by
    by_contra h
    have h1 : a (A + L) ≠ 0 := by
      rw [ends]
      exact neg_ne_zero.2 h
    have := Nat.le_of_dvd L0 ((Nat.dvd_add_right (supp _ h)).1 (supp _ h1))
    omega
  refine ⟨h0, by rw [ends, h0, neg_zero], fun i i0 iL => ?_⟩
  rw [inner i i0 iL]
  by_contra h
  have := Nat.le_of_dvd i0 (supp _ h)
  omega

/-- **The residue of `eq:active-pole`**.  The letter `h_c` is the variable of `K[X]`,
`χ = X + γ`, the column is `S = A + X B` with constant term one, the proper input `T` is free of
the letter, and the difference `Δ = (1 - T / S) / χ - (∂ S) / S` of the two columns is regular at
`X = -γ`: `Δ = N / d` with `d(-γ) ≠ 0`, the identity being cleared of denominators and read
through order `c`.  Then `Δ` vanishes through order `c` and `T` is `S` at `X = -γ`, whence
`S - T = χ ∂ S`. -/
theorem active_pole {K : Type*} [Field K] (γ : K) (A B T : PowerSeries K) (N : PowerSeries K[X])
    (d : K[X]) (hd : d.eval (-γ) ≠ 0) (A0 : PowerSeries.constantCoeff A = 1)
    (B0 : PowerSeries.constantCoeff B = 0) (c : ℕ)
    (eq : ∀ n ≤ c, d * C (PowerSeries.coeff n (A - PowerSeries.C γ * B - T))
      = (X + C γ) * PowerSeries.coeff n
          ((A.map C + PowerSeries.C X * B.map C) * N)) :
    ∀ n ≤ c, PowerSeries.coeff n T = PowerSeries.coeff n A - γ * PowerSeries.coeff n B ∧
      PowerSeries.coeff n N = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro nc
    set S : PowerSeries K[X] := A.map C + PowerSeries.C X * B.map C with hS
    have S0 : PowerSeries.constantCoeff S = 1 := by
      have m : ∀ F : PowerSeries K, PowerSeries.constantCoeff (F.map C)
          = C (PowerSeries.constantCoeff F) := fun F => by
        rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
          PowerSeries.coeff_zero_eq_constantCoeff_apply]
      rw [hS, map_add, map_mul, m, m, A0, B0, C_1, C_0, mul_zero, add_zero]
    have h := eq n nc
    have E : PowerSeries.coeff n (A - PowerSeries.C γ * B - T) = 0 := by
      have := congrArg (Polynomial.eval (-γ)) h
      simp only [eval_mul, eval_C, eval_add, eval_X, neg_add_cancel, zero_mul] at this
      exact (mul_eq_zero.1 this).resolve_left hd
    refine ⟨?_, ?_⟩
    · rw [map_sub, map_sub, PowerSeries.coeff_C_mul, sub_eq_zero] at E
      exact E.symm
    rw [E, C_0, mul_zero] at h
    have z := (mul_eq_zero.1 h.symm).resolve_left (X_add_C_ne_zero γ)
    rw [PowerSeries.coeff_mul, Finset.sum_eq_single (0, n)] at z
    · rwa [PowerSeries.coeff_zero_eq_constantCoeff_apply, S0, one_mul] at z
    · rintro ⟨i, j⟩ mem ne
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at mem
      have i0 : i ≠ 0 := fun e => ne (by
        subst e
        rw [show j = n by omega])
      rw [(ih j (by omega) (by omega)).2, mul_zero]
    · intro h0
      exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.2 (Nat.zero_add n)) h0

end SkewExistenceAyb.Induction
