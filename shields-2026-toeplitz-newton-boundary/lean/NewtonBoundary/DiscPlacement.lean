/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johnny Shields
-/
import NewtonBoundary.InteriorCount
import NewtonBoundary.EdgeInequality

/-!
# The bracket, read against the Rouché discs

`InteriorCount` places the zeros as `w_{k-1} < ((k+1)m)^m ≤ w_k`.  What `subsec:Newton-ML` wants
instead is a statement about the discs of radius `ρ` about the two-term zeros
`s_k = K_m(k + 1/2 - 1/m)`, `K_m = π/\sin(π/m)`.  Since `((k+1)m)^m` has `m`-th root `(k+1)m`
exactly, the translation is two comparisons of linear expressions:

\[
  s_k + \rho \;<\; (k+1)m \;<\; s_{k+1} - \rho .
\]

Both hold with room of about `m/2`.  What they need is `m ≤ K_m ≤ m + 1.86/m`, the upper half
being `EdgeInequality.pi_div_sin_le`, and the hypothesis `2ρ\sin(π/m) ≤ 1/4` — the constraint
`MLSpectrumData.radius_sin` carries, at a fixed fraction of its cap.

Consequently the `(k-1)`-st zero lies strictly below the disc about `s_{k+1}` and the `k`-th
strictly above the disc about `s_k`: the zeros and the discs interleave, over the whole range
`5(k+1) ≤ m` that the two-term asymptotic cannot reach.

## Main results

* `mlZero_add_lt`, `lt_mlZero_sub` — the two linear comparisons.
* `MLSpectrumData.rpow_w_lt_mlZero`, `MLSpectrumData.mlZero_lt_rpow_w` — the interleaving.
-/

namespace NewtonBoundary

variable {m : ℕ}

/-- `K_m = π/\sin(π/m)` is at least `m`: the spacing of the two-term zeros exceeds `m`. -/
theorem le_pi_div_sin (hm : 2 ≤ m) : (m : ℝ) ≤ Real.pi / Real.sin (Real.pi / m) := by
  have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hpi := Real.pi_pos
  have hσ : 0 < Real.sin (Real.pi / m) := sin_pi_div_pos hm
  have hle : Real.sin (Real.pi / m) ≤ Real.pi / m :=
    Real.sin_le (by positivity)
  rw [le_div_iff₀ hσ]
  calc (m : ℝ) * Real.sin (Real.pi / m) ≤ (m : ℝ) * (Real.pi / m) := by
        exact mul_le_mul_of_nonneg_left hle (by linarith)
    _ = Real.pi := by field_simp

/-- The radius, against the spacing: `2ρ\sin(π/m) ≤ 1/4` puts `ρ` under `K_m/24`. -/
theorem radius_le_spacing (hm : 2 ≤ m) {ρ : ℝ}
    (hρ : 2 * ρ * Real.sin (Real.pi / m) ≤ 1 / 4) :
    ρ ≤ (1 / 24) * (Real.pi / Real.sin (Real.pi / m)) := by
  have hσ : 0 < Real.sin (Real.pi / m) := sin_pi_div_pos hm
  have hpi : (3 : ℝ) < Real.pi := by linarith [Real.pi_gt_three]
  have h1 : ρ ≤ 1 / 4 / (2 * Real.sin (Real.pi / m)) := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  refine le_trans h1 ?_
  rw [div_le_iff₀ (by positivity)]
  have : (1 / 24) * (Real.pi / Real.sin (Real.pi / m)) * (2 * Real.sin (Real.pi / m))
      = Real.pi / 12 := by field_simp; ring
  rw [this]
  linarith

/-- **The circle clears the disc about `s_k`.** -/
theorem mlZero_add_lt (hm : 10 ≤ m) {k : ℕ} (hmk : 5 * (k + 1) ≤ m) {ρ : ℝ}
    (hρ : 2 * ρ * Real.sin (Real.pi / m) ≤ 1 / 4) :
    mlZero m k + ρ < ((k + 1) * m : ℕ) := by
  have hm4 : 4 ≤ m := by omega
  have hmR : (10 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hkR : 5 * ((k : ℝ) + 1) ≤ (m : ℝ) := by exact_mod_cast hmk
  have hσ : 0 < Real.sin (Real.pi / m) := sin_pi_div_pos (by omega)
  set K : ℝ := Real.pi / Real.sin (Real.pi / m) with hK
  have hKlo : (m : ℝ) ≤ K := le_pi_div_sin (by omega)
  have hKhi : K ≤ (m : ℝ) + 1.86 / m := pi_div_sin_le hm4
  have hρK : ρ ≤ (1 / 24) * K := radius_le_spacing (by omega) hρ
  have hcast : (((k + 1) * m : ℕ) : ℝ) = ((k : ℝ) + 1) * (m : ℝ) := by push_cast; ring
  rw [hcast, mlZero, ← hK]
  have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hKpos : 0 < K := lt_of_lt_of_le (by linarith) hKlo
  -- `K(k + 1/2 - 1/m) + ρ ≤ K(k + 21/40) ≤ (m + 1.86/m)(k + 21/40) < (k+1)m`
  have hstep : K * ((k : ℝ) + 1 / 2 - 1 / m) + ρ ≤ K * ((k : ℝ) + 13 / 24) := by
    have : (1 : ℝ) / m > 0 := by positivity
    nlinarith [hKpos, hρK]
  refine lt_of_le_of_lt hstep ?_
  have hmul : K * ((k : ℝ) + 13 / 24) ≤ ((m : ℝ) + 1.86 / m) * ((k : ℝ) + 13 / 24) := by
    nlinarith [hKhi, hk0]
  refine lt_of_le_of_lt hmul ?_
  have hmpos : (0 : ℝ) < (m : ℝ) := by linarith
  rw [← sub_pos]
  have hexp : ((k : ℝ) + 1) * (m : ℝ) - ((m : ℝ) + 1.86 / m) * ((k : ℝ) + 13 / 24)
      = (11 / 24) * (m : ℝ) - 1.86 * (k : ℝ) / m - 1.86 * (13 / 24) / m := by
    field_simp
    ring
  rw [hexp]
  have hkm : 1.86 * (k : ℝ) / m ≤ 1.86 / 5 := by
    rw [div_le_div_iff₀ hmpos (by norm_num)]
    nlinarith [hkR]
  have hsmall : 1.86 * (13 / 24) / (m : ℝ) ≤ 1.86 * (13 / 24) / 10 := by
    apply div_le_div_of_nonneg_left (by norm_num) (by norm_num) hmR
  nlinarith [hmR]

/-- **The circle clears the disc about `s_{k+1}`.** -/
theorem lt_mlZero_sub (hm : 10 ≤ m) {k : ℕ} {ρ : ℝ}
    (hρ : 2 * ρ * Real.sin (Real.pi / m) ≤ 1 / 4) :
    (((k + 1) * m : ℕ) : ℝ) < mlZero m (k + 1) - ρ := by
  have hm4 : 4 ≤ m := by omega
  have hmR : (10 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hσ : 0 < Real.sin (Real.pi / m) := sin_pi_div_pos (by omega)
  set K : ℝ := Real.pi / Real.sin (Real.pi / m) with hK
  have hKlo : (m : ℝ) ≤ K := le_pi_div_sin (by omega)
  have hKhi : K ≤ (m : ℝ) + 1.86 / m := pi_div_sin_le hm4
  have hρK : ρ ≤ (1 / 24) * K := radius_le_spacing (by omega) hρ
  have hcast : (((k + 1) * m : ℕ) : ℝ) = ((k : ℝ) + 1) * (m : ℝ) := by push_cast; ring
  have hcast2 : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
  rw [hcast, mlZero, ← hK, hcast2]
  have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hmpos : (0 : ℝ) < (m : ℝ) := by linarith
  -- `K(k + 3/2 - 1/m) - ρ ≥ K(k + 3/2 - 1/m - 1/40) ≥ m(k + 3/2 - 1/m) - (1/40)(m + 1.86/m)`
  have h1 : K * ((k : ℝ) + 1 + 1 / 2 - 1 / m) - ρ
      ≥ (m : ℝ) * ((k : ℝ) + 3 / 2 - 1 / m) - (1 / 24) * ((m : ℝ) + 1.86 / m) := by
    have hbig : (0 : ℝ) ≤ (k : ℝ) + 3 / 2 - 1 / m := by
      have : (1 : ℝ) / m ≤ 1 / 10 := by
        apply div_le_div_of_nonneg_left (by norm_num) (by norm_num) hmR
      linarith
    have hKm : (m : ℝ) * ((k : ℝ) + 3 / 2 - 1 / m) ≤ K * ((k : ℝ) + 3 / 2 - 1 / m) :=
      mul_le_mul_of_nonneg_right hKlo hbig
    have hρ2 : ρ ≤ (1 / 24) * ((m : ℝ) + 1.86 / m) := le_trans hρK (by nlinarith [hKhi])
    have heq : (k : ℝ) + 1 + 1 / 2 - 1 / m = (k : ℝ) + 3 / 2 - 1 / m := by ring
    rw [heq]
    linarith
  refine lt_of_lt_of_le ?_ h1
  have hexp : (m : ℝ) * ((k : ℝ) + 3 / 2 - 1 / m) - (1 / 24) * ((m : ℝ) + 1.86 / m)
      - ((k : ℝ) + 1) * (m : ℝ) = (11 / 24) * (m : ℝ) - 1 - 1.86 / (24 * m) := by
    field_simp
    ring
  have hpos : (0 : ℝ) < (11 / 24) * (m : ℝ) - 1 - 1.86 / (24 * m) := by
    have : 1.86 / (24 * (m : ℝ)) ≤ 1.86 / 240 := by
      apply div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
    nlinarith [hmR]
  linarith [hexp, hpos]

namespace MLSpectrumData

/-- **The `(k-1)`-st zero lies below the disc about `s_{k+1}`.** -/
theorem rpow_w_lt_mlZero (D : MLSpectrumData m) (hm : 10 ≤ m) {k : ℕ} (hk : 1 ≤ k)
    (hmk : 5 * (k + 1) ≤ m) {ρ : ℝ}
    (hρ : 2 * ρ * Real.sin (Real.pi / m) ≤ 1 / 4) :
    D.w (k - 1) ^ ((m : ℝ))⁻¹ < mlZero m (k + 1) - ρ := by
  have hm0 : m ≠ 0 := by omega
  have hmpos : (0 : ℝ) < (m : ℝ) := by positivity
  have hlt := D.w_lt_pow hk hmk
  have hplace := lt_mlZero_sub (m := m) hm (k := k) hρ
  have hXnn : (0 : ℝ) ≤ (((k + 1) * m : ℕ) : ℝ) := Nat.cast_nonneg _
  have hYnn : (0 : ℝ) ≤ mlZero m (k + 1) - ρ := le_trans hXnn hplace.le
  have hpow : (((k + 1) * m : ℕ) : ℝ) ^ m ≤ (mlZero m (k + 1) - ρ) ^ m :=
    pow_le_pow_left₀ hXnn hplace.le m
  have hwlt : D.w (k - 1) < (mlZero m (k + 1) - ρ) ^ m := lt_of_lt_of_le hlt hpow
  have hroot : (D.w (k - 1)) ^ ((m : ℝ))⁻¹
      < ((mlZero m (k + 1) - ρ) ^ m) ^ ((m : ℝ))⁻¹ :=
    Real.rpow_lt_rpow (D.pos _).le hwlt (by positivity)
  rwa [Real.pow_rpow_inv_natCast hYnn hm0] at hroot

/-- **The `k`-th zero lies above the disc about `s_k`.** -/
theorem mlZero_lt_rpow_w (D : MLSpectrumData m) (hm : 10 ≤ m) {k : ℕ} (hk : 1 ≤ k)
    (hmk : 5 * (k + 1) ≤ m) {ρ : ℝ} (hρ0 : 0 ≤ ρ)
    (hρ : 2 * ρ * Real.sin (Real.pi / m) ≤ 1 / 4) :
    mlZero m k + ρ < D.w k ^ ((m : ℝ))⁻¹ := by
  have hm0 : m ≠ 0 := by omega
  have hmpos : (0 : ℝ) < (m : ℝ) := by positivity
  have hplace := mlZero_add_lt (m := m) hm hmk hρ
  have hnn : (0 : ℝ) ≤ mlZero m k + ρ :=
    add_nonneg (mlZero_pos (by omega) k).le hρ0
  have hpow : (mlZero m k + ρ) ^ m < (((k + 1) * m : ℕ) : ℝ) ^ m :=
    pow_lt_pow_left₀ hplace hnn hm0
  have hwlt : (mlZero m k + ρ) ^ m < D.w k := lt_of_lt_of_le hpow (D.pow_le_w hk hmk)
  have hroot : ((mlZero m k + ρ) ^ m) ^ ((m : ℝ))⁻¹ < (D.w k) ^ ((m : ℝ))⁻¹ :=
    Real.rpow_lt_rpow (by positivity) hwlt (by positivity)
  rwa [Real.pow_rpow_inv_natCast hnn hm0] at hroot

end MLSpectrumData

end NewtonBoundary
