/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import Mathlib

/-!
# The native-word recurrence

For a native word `ε`, the coefficients of the actual period-grid series `U` obey
`u₀ = 1` and `u_j = ∑_{i<j} [x^{j-i}] C^{λ_j} u_i`, where `C^λ_j` is the kernel `C^Φ` when
`ε_j = 1` and `C^M` when `ε_j = 0`.  Multiplying by `1 - C^M = A⁻¹` gives, for
`V = (1 - C^M) U` and `Γ = A (C^Φ - C^M)`, the recurrence `v₀ = 1`,
`v_j = ε_j ∑_{i<j} Γ_{j-i} v_i`.
-/

namespace SkewRestorationBash

namespace Recurrence

open PowerSeries

variable {R : Type*} [CommRing R]

theorem coeff_mul_range (φ ψ : PowerSeries R) (h0 : constantCoeff φ = 0) (j : ℕ) :
    coeff j (φ * ψ) = ∑ i ∈ Finset.range j, coeff (j - i) φ * coeff i ψ := by
  rw [mul_comm, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.sum_range_succ]
  simp [h0]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

/-- The recurrence for `V = (1 - C^M) U`, for a native word `w` (`true` for `Φ`, `false` for `M`). -/
theorem native_recurrence (CΦ CM A U : PowerSeries R) (w : ℕ → Bool)
    (hΦ : constantCoeff CΦ = 0) (hM : constantCoeff CM = 0)
    (hA : A * (1 - CM) = 1)
    (hU0 : coeff 0 U = 1)
    (hU : ∀ j, 1 ≤ j → coeff j U =
      ∑ i ∈ Finset.range j,
        coeff (j - i) (if w j then CΦ else CM) * coeff i U) :
    coeff 0 ((1 - CM) * U) = 1 ∧
      ∀ j, 1 ≤ j → coeff j ((1 - CM) * U) =
        (if w j then 1 else 0) * ∑ i ∈ Finset.range j,
          coeff (j - i) (A * (CΦ - CM)) * coeff i ((1 - CM) * U) := by
  have hC0 : ∀ j, constantCoeff (if w j then CΦ else CM) = 0 := fun j => by
    split_ifs <;> assumption
  have hU0' : constantCoeff U = 1 := by simpa [coeff_zero_eq_constantCoeff] using hU0
  refine ⟨by simp [hU0', hM], fun j hj => ?_⟩
  have hdiff : CΦ - CM = (A * (CΦ - CM)) * (1 - CM) := by
    calc CΦ - CM = (CΦ - CM) * (A * (1 - CM)) := by rw [hA, mul_one]
      _ = (A * (CΦ - CM)) * (1 - CM) := by ring
  have hΓ0 : constantCoeff (A * (CΦ - CM)) = 0 := by
    have := congrArg constantCoeff hdiff
    have h1 : constantCoeff A * (constantCoeff (1 - CM)) = 1 := by
      simpa using congrArg constantCoeff hA
    simp [hΦ, hM] at this ⊢
  have hVj : coeff j ((1 - CM) * U) =
      coeff j ((if w j then CΦ else CM) * U) - coeff j (CM * U) := by
    rw [sub_mul, one_mul, map_sub, coeff_mul_range _ _ (hC0 j), ← hU j hj]
  rw [hVj, ← coeff_mul_range _ _ hΓ0, ← mul_assoc, ← hdiff]
  cases hw : w j <;> simp [sub_mul]

section Weight

open MvPolynomial

/-- The generic `Γ_n`, the variable of index `n`, and `0` at `n = 0`. -/
noncomputable def gen (n : ℕ) : MvPolynomial ℕ+ ℤ := if h : 0 < n then X ⟨n, h⟩ else 0

theorem gen_homogeneous (n : ℕ) :
    IsWeightedHomogeneous (fun i : ℕ+ => (i : ℕ)) (gen n) n := by
  unfold gen
  split_ifs with h
  · exact isWeightedHomogeneous_X ℤ (fun i : ℕ+ => (i : ℕ)) ⟨n, h⟩
  · exact isWeightedHomogeneous_zero ℤ _ n

/-- Each native `v_j` is an integral polynomial in `Γ_1, …, Γ_j`, weighted homogeneous of weight
`j` when `Γ_i` has weight `i`. -/
theorem native_weight (ε : ℕ → ℤ) (v : ℕ → MvPolynomial ℕ+ ℤ) (hv0 : v 0 = 1)
    (hv : ∀ j, 1 ≤ j → v j = MvPolynomial.C (ε j) * ∑ i ∈ Finset.range j, gen (j - i) * v i) (j : ℕ) :
    IsWeightedHomogeneous (fun i : ℕ+ => (i : ℕ)) (v j) j := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · rw [hv0]; exact isWeightedHomogeneous_one ℤ _
    · rw [hv j hj]
      refine IsWeightedHomogeneous.C_mul ?_ _
      refine IsWeightedHomogeneous.sum _ _ _ fun i hi => ?_
      have hi' := Finset.mem_range.mp hi
      have := (gen_homogeneous (j - i)).mul (ih i hi')
      rwa [show j - i + i = j by omega] at this

end Weight

end Recurrence

end SkewRestorationBash
