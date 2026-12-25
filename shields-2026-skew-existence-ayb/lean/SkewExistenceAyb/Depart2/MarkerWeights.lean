/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.EquationsEarly.Weights

/-!
# The integrality conclusion of the two weights

The paragraph on two weights at unequal monics of `subsec:marker-tests`: from the two border
measurements at the first tangent offset, integrality of the averaged product gives
`Q ∣ N - w`.  Integrality at the rational primes is membership in a subring `O`, and primitivity
of the first discrepancy `-Q α` is the statement that an integer multiple of `α` lies in `O`
only if `Q` divides the integer.
-/

namespace SkewExistenceAyb.Depart2

open Finset SkewExistenceAyb.EquationsEarly

variable {K : Type*} [Field K]

/-- The averaged derivative of the monic is integral when the logarithmic derivative of the
difference of the monics is. -/
theorem weightAvg_deriv_mem (O : Subring K) (D : K →+ K) {χ₁ χ₂ : K} (h₁ : χ₁ ≠ 0) (h₂ : χ₂ ≠ 0)
    (h : χ₁ ≠ χ₂) (hD : D χ₁ ∈ O) (hχ : χ₁ ∈ O) (hlog : D (χ₂ - χ₁) / (χ₂ - χ₁) ∈ O) :
    weightAvg χ₁ χ₂ (D χ₁) (D χ₂) ∈ O := by
  rw [weightAvg_deriv D h₁ h₂ h]
  exact O.sub_mem hD (O.mul_mem hχ hlog)

/-- `Q ∣ N - w` from the two gauges `ν`, `μ` at the two weights. -/
theorem dvd_of_two_weights (O : Subring K) {χ₁ χ₂ α : K} (h₁ : χ₁ ≠ 0) (h₂ : χ₂ ≠ 0)
    (h : χ₁ ≠ χ₂) (ν₁ ν₂ μ₁ μ₂ : ℕ → K) {s : ℕ} (hs : 0 < s) (Q A N w : ℤ)
    (prim : ∀ c : ℤ, (c : K) * α ∈ O → Q ∣ c)
    (ν₁0 : ν₁ 0 = 1) (ν₂0 : ν₂ 0 = 1) (μ₁0 : μ₁ 0 = 1) (μ₂0 : μ₂ 0 = 1)
    (ν₂O : ∀ i, ν₂ i ∈ O) (μ₁O : ∀ i, μ₁ i ∈ O)
    (νlow : ∀ i, 0 < i → i < s → weightAvg χ₁ χ₂ (ν₁ i) (ν₂ i) = 0)
    (μlow : ∀ i, 0 < i → i < s → weightAvg χ₁ χ₂ (μ₁ i) (μ₂ i) = 0)
    (νs : weightAvg χ₁ χ₂ (ν₁ s) (ν₂ s) = -(A : K) * α)
    (μs : weightAvg χ₁ χ₂ (μ₁ s) (μ₂ s) = -((N - A - w : ℤ) : K) * α)
    (prod : weightAvg χ₁ χ₂ (∑ i ∈ range (s + 1), ν₁ i * μ₁ (s - i))
      (∑ i ∈ range (s + 1), ν₂ i * μ₂ (s - i)) ∈ O) :
    Q ∣ N - w := by
  have hz : χ₁⁻¹ - χ₂⁻¹ ≠ 0 := sub_ne_zero.2 fun e => h (inv_injective e)
  have lin : ∀ (t : Finset ℕ) (f g : ℕ → K),
      weightAvg χ₁ χ₂ (∑ i ∈ t, f i) (∑ i ∈ t, g i) = ∑ i ∈ t, weightAvg χ₁ χ₂ (f i) (g i) := by
    intro t f g
    simp only [weightAvg, mul_sum, ← sum_sub_distrib, sum_div]
  have one : weightAvg χ₁ χ₂ 1 1 = 1 := by
    simp only [weightAvg, mul_one]
    exact div_self hz
  rw [lin, sum_range_succ, show s = (s - 1) + 1 by omega, sum_range_succ',
    show s - 1 + 1 = s by omega] at prod
  have top : weightAvg χ₁ χ₂ (ν₁ s * μ₁ (s - s)) (ν₂ s * μ₂ (s - s)) = -(A : K) * α := by
    rw [Nat.sub_self, μ₁0, μ₂0, mul_one, mul_one, νs]
  have bot : weightAvg χ₁ χ₂ (ν₁ 0 * μ₁ (s - 0)) (ν₂ 0 * μ₂ (s - 0))
      = -((N - A - w : ℤ) : K) * α := by
    rw [ν₁0, ν₂0, one_mul, one_mul, Nat.sub_zero, μs]
  have mid : ∑ i ∈ range (s - 1),
      weightAvg χ₁ χ₂ (ν₁ (i + 1) * μ₁ (s - (i + 1))) (ν₂ (i + 1) * μ₂ (s - (i + 1))) ∈ O := by
    refine O.sum_mem fun i hi => ?_
    have hi' := mem_range.1 hi
    rw [weightAvg_mul h₁ h₂ h, νlow (i + 1) (by omega) (by omega),
      μlow (s - (i + 1)) (by omega) (by omega), zero_mul, mul_zero, zero_add, zero_sub]
    exact O.neg_mem (O.mul_mem (ν₂O _) (μ₁O _))
  rw [top, bot] at prod
  refine prim _ ?_
  have := O.sub_mem mid prod
  convert this using 1
  push_cast
  ring

/-- Neither the first active row nor `N - δ` is divisible by `Q`, so the sole-owner
divisibilities fail. -/
theorem not_dvd_sole_owner {h Q N δ A : ℕ} (hQ : h ∣ Q) (hN : h ∣ N) (δ0 : 0 < δ) (δh : δ < h)
    (δN : δ ≤ N) (A0 : 0 < A) (AQ : A < Q) : ¬Q ∣ A ∧ ¬Q ∣ N - δ := by
  refine ⟨fun d => ?_, fun d => ?_⟩
  · exact absurd (Nat.le_of_dvd A0 d) (by omega)
  · have h1 : h ∣ N - (N - δ) := Nat.dvd_sub hN (hQ.trans d)
    rw [Nat.sub_sub_self δN] at h1
    exact absurd (Nat.le_of_dvd δ0 h1) (by omega)

/-- The hypotheses of `dvd_of_two_weights` hold with a nonzero discrepancy: the integers in
`ℚ`, weights of monics `1` and `2`, `α = 1/3`, `Q = 3`. -/
example : (3 : ℤ) ∣ 13 - 1 := by
  refine dvd_of_two_weights (K := ℚ) (Int.castRingHom ℚ).range (χ₁ := 1) (χ₂ := 2) (α := 1 / 3)
    one_ne_zero two_ne_zero (by norm_num) (fun i => if i = 0 then 1 else -1)
    (fun i => if i = 0 then 1 else 0) (fun i => if i = 0 then 1 else -1)
    (fun i => if i = 0 then 1 else 0) (s := 1) one_pos 3 6 13 1 ?_ rfl rfl rfl rfl ?_ ?_
    (by omega) (by omega) ?_ ?_ ?_
  · rintro c ⟨z, hz⟩
    refine ⟨z, ?_⟩
    have : (c : ℚ) = 3 * z := by
      simp only [eq_intCast] at hz
      linear_combination (-3 : ℚ) * hz
    exact_mod_cast this
  · intro i
    exact ⟨if i = 0 then 1 else 0, by split_ifs <;> simp⟩
  · intro i
    exact ⟨if i = 0 then 1 else -1, by split_ifs <;> simp⟩
  · norm_num [weightAvg]
  · norm_num [weightAvg]
  · exact ⟨-4, by norm_num [weightAvg, sum_range_succ]⟩

end SkewExistenceAyb.Depart2
