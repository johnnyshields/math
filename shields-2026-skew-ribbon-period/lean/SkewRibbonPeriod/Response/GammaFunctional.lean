/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.Trunc

/-!
# The exact cap-functional identity

Formalizes `shields-2026-skew-ribbon-period.tex`, section "The complete scalar and its second
channel" (`sec:response`, subsection "The full cap-functional identity", `eq:gamma-functional`).

The pairings `⟨R⁰ T⟩` and `⟨L⁰ T⟩` are linear functionals `φ_R`, `φ_L` on power series in `z` that
read their argument modulo `z^{c+1}`.  The observer data `C₁`, `D₁` satisfy the high equations
`r C₁ + l D₁ ≡ s r l (mod z^{c+1})`, with `l(0) = r(0) = 1`.  With `γ = (C₁ / l)_{≤ c}` and
`T_k = ⟨R⁰ (z^k l)_{≤ c} - L⁰ (z^k r)_{≤ c}⟩`:

* `pairing_split`: `⟨R⁰ C₁ + L⁰ D₁⟩ = γ₀ ⟨R⁰ l⟩ + (s - γ₀) ⟨L⁰ r⟩ + ∑_{k=1}^c γ_k T_k`;
* `gamma_functional` is `eq:gamma-functional`: an observer `O = -ε J + s K - ⟨R⁰ C₁ + L⁰ D₁⟩` equals
  `-ε J + γ₀ (K - f_E) + (s - γ₀) (K - f_F) - ∑_{k=1}^c γ_k T_k`, with `f_E = ⟨R⁰ l⟩`,
  `f_F = ⟨L⁰ r⟩` (`eq:cap-duality`).

Sorry-free.
-/

namespace SkewRibbonPeriod.Response

open PowerSeries Finset

variable {F : Type*} [Field F]

/-- Two power series with the same truncation are read alike by a functional that reads modulo
`z^n`. -/
theorem trunc_read {n : ℕ} {φ : PowerSeries F →ₗ[F] F}
    (hφ : ∀ T, φ T = φ (trunc n T : PowerSeries F)) {T T' : PowerSeries F}
    (h : trunc n T = trunc n T') : φ T = φ T' := by
  rw [hφ T, hφ T', h]

/-- `C₁ ≡ γ l` modulo `z^n`, for `γ = (C₁ / l)_{< n}`. -/
theorem trunc_gamma_mul {n : ℕ} {l C₁ : PowerSeries F} (hl : constantCoeff l = 1) :
    trunc n C₁ = trunc n ((trunc n (C₁ * l⁻¹) : PowerSeries F) * l) := by
  rw [trunc_trunc_mul, mul_assoc, PowerSeries.inv_mul_cancel _ (by rw [hl]; exact one_ne_zero),
    mul_one]

/-- `D₁ ≡ (s - γ) r` modulo `z^n`, from the high equation. -/
theorem trunc_D {n : ℕ} {l r C₁ D₁ : PowerSeries F} {s : F} (hl : constantCoeff l = 1)
    (hhigh : trunc n (r * C₁ + l * D₁) = trunc n (C s * r * l)) :
    trunc n D₁ = trunc n ((C s - (trunc n (C₁ * l⁻¹) : PowerSeries F)) * r) := by
  have hl0 : constantCoeff l ≠ 0 := by rw [hl]; exact one_ne_zero
  -- `l D₁ ≡ s r l - r C₁ ≡ s r l - r γ l`
  have e1 : trunc n (l * D₁) =
      trunc n (l * ((C s - (trunc n (C₁ * l⁻¹) : PowerSeries F)) * r)) := by
    have h1 : l * D₁ = (r * C₁ + l * D₁) - r * C₁ := by ring
    have h2 : trunc n (r * C₁) = trunc n (r * ((trunc n (C₁ * l⁻¹) : PowerSeries F) * l)) := by
      rw [← trunc_mul_trunc, trunc_gamma_mul (C₁ := C₁) hl, trunc_mul_trunc]
    rw [h1, trunc_sub, hhigh, h2, ← trunc_sub]
    congr 1
    ring
  have e2 : ∀ P : PowerSeries F, trunc n P = trunc n (l⁻¹ * (l * P)) := fun P => by
    rw [← mul_assoc, PowerSeries.inv_mul_cancel _ hl0, one_mul]
  rw [e2 D₁, ← trunc_mul_trunc, e1, trunc_mul_trunc, ← e2]

/-- **The pairing split.**  `⟨R⁰ C₁ + L⁰ D₁⟩ = γ₀ ⟨R⁰ l⟩ + (s - γ₀) ⟨L⁰ r⟩ + ∑_{k=1}^c γ_k T_k`. -/
theorem pairing_split {c : ℕ} (φR φL : PowerSeries F →ₗ[F] F)
    (hR : ∀ T, φR T = φR (trunc (c + 1) T : PowerSeries F))
    (hL : ∀ T, φL T = φL (trunc (c + 1) T : PowerSeries F))
    {l r C₁ D₁ : PowerSeries F} {s : F} (hl : constantCoeff l = 1)
    (hhigh : trunc (c + 1) (r * C₁ + l * D₁) = trunc (c + 1) (C s * r * l)) :
    φR C₁ + φL D₁ =
      (trunc (c + 1) (C₁ * l⁻¹)).coeff 0 * φR l +
        (s - (trunc (c + 1) (C₁ * l⁻¹)).coeff 0) * φL r +
        ∑ k ∈ Icc 1 c, (trunc (c + 1) (C₁ * l⁻¹)).coeff k *
          (φR (trunc (c + 1) (X ^ k * l) : PowerSeries F) -
            φL (trunc (c + 1) (X ^ k * r) : PowerSeries F)) := by
  set γ := trunc (c + 1) (C₁ * l⁻¹) with hγ
  have hγsum : (γ : PowerSeries F) = ∑ k ∈ range (c + 1), C (γ.coeff k) * X ^ k := by
    have hdeg : γ.natDegree < c + 1 := by
      rw [hγ]
      by_cases h0 : trunc (c + 1) (C₁ * l⁻¹) = 0
      · rw [h0]; simp
      · exact (Polynomial.natDegree_lt_iff_degree_lt h0).mpr (degree_trunc_lt _ _)
    ext k
    rw [Polynomial.coeff_coe, map_sum]
    simp only [PowerSeries.coeff_C_mul_X_pow]
    rw [Finset.sum_ite_eq (range (c + 1)) k]
    split_ifs with hk
    · rfl
    · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by simp at hk; omega)
  have hRC : φR C₁ = ∑ k ∈ range (c + 1), γ.coeff k * φR (trunc (c + 1) (X ^ k * l)) := by
    rw [trunc_read hR (trunc_gamma_mul hl), hγsum, Finset.sum_mul, map_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [mul_assoc, ← smul_eq_C_mul, map_smul, smul_eq_mul, ← hR]
  have hLD : φL D₁ =
      s * φL r - ∑ k ∈ range (c + 1), γ.coeff k * φL (trunc (c + 1) (X ^ k * r)) := by
    rw [trunc_read hL (trunc_D hl hhigh), ← hγ, sub_mul, map_sub, hγsum, Finset.sum_mul, map_sum,
      ← smul_eq_C_mul, map_smul, smul_eq_mul]
    congr 1
    refine sum_congr rfl fun k _ => ?_
    rw [mul_assoc, ← smul_eq_C_mul, map_smul, smul_eq_mul, ← hL]
  have hsplit : range (c + 1) = insert 0 (Icc 1 c) := by
    ext k; simp only [mem_range, mem_insert, mem_Icc]; omega
  have h0 : (0 : ℕ) ∉ Icc 1 c := by simp
  rw [hRC, hLD, hsplit, sum_insert h0, sum_insert h0]
  simp only [pow_zero, one_mul, ← hR, ← hL, mul_sub, sum_sub_distrib]
  ring

/-- **`eq:gamma-functional`.**  The observer `O = -ε J + s K - ⟨R⁰ C₁ + L⁰ D₁⟩` equals
`-ε J + γ₀ (K - f_E) + (s - γ₀) (K - f_F) - ∑_{k=1}^c γ_k T_k`, with `f_E = ⟨R⁰ l⟩`,
`f_F = ⟨L⁰ r⟩`. -/
theorem gamma_functional {c : ℕ} (φR φL : PowerSeries F →ₗ[F] F)
    (hR : ∀ T, φR T = φR (trunc (c + 1) T : PowerSeries F))
    (hL : ∀ T, φL T = φL (trunc (c + 1) T : PowerSeries F))
    {l r C₁ D₁ : PowerSeries F} {s ε J K O : F} (hl : constantCoeff l = 1)
    (hhigh : trunc (c + 1) (r * C₁ + l * D₁) = trunc (c + 1) (C s * r * l))
    (hO : O = -ε * J + s * K - (φR C₁ + φL D₁)) :
    O = -ε * J + (trunc (c + 1) (C₁ * l⁻¹)).coeff 0 * (K - φR l) +
        (s - (trunc (c + 1) (C₁ * l⁻¹)).coeff 0) * (K - φL r) -
        ∑ k ∈ Icc 1 c, (trunc (c + 1) (C₁ * l⁻¹)).coeff k *
          (φR (trunc (c + 1) (X ^ k * l) : PowerSeries F) -
            φL (trunc (c + 1) (X ^ k * r) : PowerSeries F)) := by
  rw [hO, pairing_split φR φL hR hL hl hhigh]
  ring

end SkewRibbonPeriod.Response
