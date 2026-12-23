/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johnny Shields
-/
import NewtonBoundary.FactorialStirling
import NewtonBoundary.MLSpectrum
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The first Rouché disc lies below every zero

Formalizes `shields-2026-toeplitz-newton-boundary.tex`, `thm:ML-spectrum`: the arithmetic behind
"the index `j = 0` is carried by the two-term function alone".

`MLSpectrum.MLSpectrumData.lt_rpow_w_of_lt` reduces that sentence to one inequality — the lower
edge of the first Rouché disc, raised to the `m`, must sit under `(2m-1)!/(m-1)!`.  This file
proves the inequality for `m ≥ 5`; `m = 4` and `m = 3` are separate and are discussed at the end.

The margin is `3.6%`, so every constant has to be carried honestly.  Written with
`c₀ = 3/2 - 1/(4π)`, the edge is `K_m(c₀ - 1/m)` with `K_m = π/\sin(π/m)`, and the chain is

* `pi_div_sin_le` — `K_m ≤ m + 1.86/m`, from `Real.sin_gt_sub_cube`, which carries `x - x³/6`;
* `firstEdge_le` — so the edge is at most `1.4204226m - 1 + 2.642/m`;
* the edge scaled by `e/(4m)` is then at most `1 - 0.48/m`, and `1 - x ≤ e^{-x}` raises that to
  `e^{-0.48}` however large `m` is;
* `exp_neg_lt_sqrt_pi_div_exp` — `e^{-0.48} < √π/e`, which is `e^{1.04} < π`, and
  `e^{0.04} ≤ 1/0.96` closes it.

`FactorialStirling.stirling_le_factorial_ratio` supplies `(√π/e)(4m/e)^m` from below, and the two
meet.  `scripts/check_ml_power_sums.py` measures the margins the constants leave.

Sorry-free.
-/

open Real

namespace NewtonBoundary

variable {m : ℕ}

/-- The lower edge of the first Rouché disc, in the `s = λ^{1/m}` coordinate: `mlZero m 1` less
the radius `a = K_m/(4π)` that the separation argument uses. -/
noncomputable def firstEdge (m : ℕ) : ℝ :=
  Real.pi / Real.sin (Real.pi / m) * (3 / 2 - 1 / m - 1 / (4 * Real.pi))

/-- **`firstEdge` really is the first disc's lower edge.**  `mlZero m 1` less the radius
`1/(4\sin(π/m))`, which is the `a` the separation argument uses — there it is written
`min(K/4, 1/(4\sin(π/m)))`, and the second is the smaller since `π > 1`.  Without this the name
would be an assertion in a docstring rather than a fact. -/
theorem firstEdge_eq_mlZero_sub (hm : 2 ≤ m) :
    firstEdge m = mlZero m 1 - 1 / (4 * Real.sin (Real.pi / m)) := by
  have hsin : 0 < Real.sin (Real.pi / m) := sin_pi_div_pos hm
  have hppos : (0 : ℝ) < Real.pi := Real.pi_pos
  rw [firstEdge, mlZero]
  field_simp
  ring

/-- **`K_m ≤ m + 1.86/m`.**  `Real.sin_gt_sub_cube` gives `\sin x > x - x³/6`, and at `x = π/m`
that is `\sin(π/m) > (π/m)(1 - π²/(6m²))`; inverting and clearing needs `m ≥ 4`. -/
theorem pi_div_sin_le (hm : 4 ≤ m) :
    Real.pi / Real.sin (Real.pi / m) ≤ (m : ℝ) + 1.86 / m := by
  have hmR : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < (m : ℝ) := by linarith
  have hppos : 0 < Real.pi := Real.pi_pos
  have hpu : Real.pi < 3.141593 := Real.pi_lt_d6
  have hpi2 : Real.pi ^ 2 < 9.8696071 := by nlinarith [hpu, hppos]
  have hm2 : (16 : ℝ) ≤ (m : ℝ) ^ 2 := by nlinarith [hmR]
  have hy : (0 : ℝ) < (m : ℝ) ^ 2 := by positivity
  set t : ℝ := Real.pi / (m : ℝ) with ht
  have ht0 : 0 < t := by rw [ht]; positivity
  have ht1 : t < 1 := by
    have hp4 : Real.pi < 4 := by linarith
    rw [ht, div_lt_one hm0]
    linarith
  have hS : 0 < t - t ^ 3 / 6 := by
    have ht2 : t ^ 2 < 1 := by nlinarith [ht0, ht1]
    have hf6 : (0 : ℝ) < 1 - t ^ 2 / 6 := by nlinarith [ht2]
    calc (0 : ℝ) < t * (1 - t ^ 2 / 6) := mul_pos ht0 hf6
      _ = t - t ^ 3 / 6 := by ring
  have hcube : t - t ^ 3 / 6 < Real.sin t := Real.sin_gt_sub_cube ht0
  have hsin : 0 < Real.sin t := lt_trans hS hcube
  rw [div_le_iff₀ hsin]
  have hfac : 1 ≤ (1 + 1.86 / (m : ℝ) ^ 2) * (1 - Real.pi ^ 2 / (6 * (m : ℝ) ^ 2)) := by
    rw [← sub_nonneg]
    have hexp : (1 + 1.86 / (m : ℝ) ^ 2) * (1 - Real.pi ^ 2 / (6 * (m : ℝ) ^ 2)) - 1
        = (11.16 * (m : ℝ) ^ 2 - Real.pi ^ 2 * (m : ℝ) ^ 2 - 1.86 * Real.pi ^ 2)
          / (6 * (m : ℝ) ^ 4) := by
      field_simp
      ring
    rw [hexp]
    refine div_nonneg ?_ (by positivity)
    nlinarith [hpi2, hm2, hppos, mul_le_mul_of_nonneg_right hm2
      (by nlinarith [hpi2] : (0:ℝ) ≤ 11.16 - Real.pi ^ 2)]
  have hkey : Real.pi ≤ ((m : ℝ) + 1.86 / (m : ℝ)) * (t - t ^ 3 / 6) := by
    have hid : ((m : ℝ) + 1.86 / (m : ℝ)) * (t - t ^ 3 / 6)
        = Real.pi * ((1 + 1.86 / (m : ℝ) ^ 2) * (1 - Real.pi ^ 2 / (6 * (m : ℝ) ^ 2))) := by
      rw [ht]
      field_simp
    rw [hid]
    nlinarith [hfac, hppos]
  have hmono : ((m : ℝ) + 1.86 / (m : ℝ)) * (t - t ^ 3 / 6)
      ≤ ((m : ℝ) + 1.86 / (m : ℝ)) * Real.sin t := by
    refine mul_le_mul_of_nonneg_left hcube.le ?_
    positivity
  linarith [hkey, hmono]

/-- **The edge, bounded by a polynomial.**  `c₀ = 3/2 - 1/(4π) ≤ 1.4204226`, and `K_m ≤ m+1.86/m`
carries the rest. -/
theorem firstEdge_nonneg (hm : 3 ≤ m) : 0 ≤ firstEdge m := by
  have hmR : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < (m : ℝ) := by linarith
  have hppos : 0 < Real.pi := Real.pi_pos
  have hpu : Real.pi < 3.141593 := Real.pi_lt_d6
  have ht0 : 0 < Real.pi / (m : ℝ) := by positivity
  have ht1 : Real.pi / (m : ℝ) < 1.048 := by
    rw [div_lt_iff₀ hm0]; nlinarith [hpu, hmR]
  have hS : 0 < Real.pi / (m : ℝ) - (Real.pi / (m : ℝ)) ^ 3 / 6 := by
    have ht2 : (Real.pi / (m : ℝ)) ^ 2 < 6 := by nlinarith [ht0, ht1]
    have hf6 : (0 : ℝ) < 1 - (Real.pi / (m : ℝ)) ^ 2 / 6 := by nlinarith [ht2]
    calc (0 : ℝ) < (Real.pi / (m : ℝ)) * (1 - (Real.pi / (m : ℝ)) ^ 2 / 6) := mul_pos ht0 hf6
      _ = Real.pi / (m : ℝ) - (Real.pi / (m : ℝ)) ^ 3 / 6 := by ring
  have hsin : 0 < Real.sin (Real.pi / m) := lt_trans hS (Real.sin_gt_sub_cube ht0)
  have hbr : 0 ≤ 3 / 2 - 1 / (m : ℝ) - 1 / (4 * Real.pi) := by
    have h1 : 1 / (m : ℝ) ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) hmR
    have h2 : 1 / (4 * Real.pi) ≤ 1 / 12 :=
      one_div_le_one_div_of_le (by norm_num) (by nlinarith [Real.pi_gt_three])
    linarith
  rw [firstEdge]
  positivity

theorem firstEdge_le (hm : 4 ≤ m) :
    firstEdge m ≤ 1.4204226 * (m : ℝ) - 1 + 2.642 / m := by
  have hmR : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < (m : ℝ) := by linarith
  have hppos : 0 < Real.pi := Real.pi_pos
  have hpu : Real.pi < 3.141593 := Real.pi_lt_d6
  have hK := pi_div_sin_le hm
  have hKpos : 0 < Real.pi / Real.sin (Real.pi / m) := by
    have ht0 : 0 < Real.pi / (m : ℝ) := by positivity
    have ht1 : Real.pi / (m : ℝ) < 1 := by rw [div_lt_one hm0]; linarith
    have ht2 : (Real.pi / (m : ℝ)) ^ 2 < 1 := by nlinarith [ht0, ht1]
    have hf6 : (0 : ℝ) < 1 - (Real.pi / (m : ℝ)) ^ 2 / 6 := by nlinarith [ht2]
    have hS : 0 < Real.pi / (m : ℝ) - (Real.pi / (m : ℝ)) ^ 3 / 6 := by
      calc (0 : ℝ) < (Real.pi / (m : ℝ)) * (1 - (Real.pi / (m : ℝ)) ^ 2 / 6) := mul_pos ht0 hf6
        _ = Real.pi / (m : ℝ) - (Real.pi / (m : ℝ)) ^ 3 / 6 := by ring
    have := lt_trans hS (Real.sin_gt_sub_cube ht0)
    positivity
  -- the bracket, bounded above by `c₀ - 1/m`
  have hbr_le : 3 / 2 - 1 / (m : ℝ) - 1 / (4 * Real.pi) ≤ 1.4204226 - 1 / (m : ℝ) := by
    have : (0.0795774 : ℝ) ≤ 1 / (4 * Real.pi) := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith [hpu, hppos]
    linarith
  have hbr_nn : 0 ≤ 3 / 2 - 1 / (m : ℝ) - 1 / (4 * Real.pi) := by
    have h1 : 1 / (m : ℝ) ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) hmR
    have h2 : 1 / (4 * Real.pi) ≤ 1 / 12 :=
      one_div_le_one_div_of_le (by norm_num) (by nlinarith [Real.pi_gt_three])
    linarith
  have hstep : firstEdge m ≤ ((m : ℝ) + 1.86 / m) * (1.4204226 - 1 / (m : ℝ)) := by
    rw [firstEdge]
    exact mul_le_mul hK hbr_le hbr_nn (by positivity)
  refine hstep.trans ?_
  have hexp : ((m : ℝ) + 1.86 / m) * (1.4204226 - 1 / (m : ℝ))
      = 1.4204226 * (m : ℝ) - 1 + 2.641986036 / (m : ℝ) - 1.86 / (m : ℝ) ^ 2 := by
    field_simp
    ring
  have hsplit : (2.642 : ℝ) / (m : ℝ) = 2.641986036 / (m : ℝ) + 0.000013964 / (m : ℝ) := by
    field_simp
    ring
  rw [hexp, hsplit]
  have hp1 : (0 : ℝ) ≤ 0.000013964 / (m : ℝ) := by positivity
  have hp2 : (0 : ℝ) ≤ 1.86 / (m : ℝ) ^ 2 := by positivity
  linarith

/-- **`e^{-0.48} < √π/e`.**  Equivalently `e^{1.04} < π`; `e^{0.13} ≤ 1/0.87` from
`1 - x ≤ e^{-x}`, raised to the fourth, is enough. -/
theorem exp_neg_lt_sqrt_pi_div_exp :
    Real.exp (-0.48) < Real.sqrt Real.pi / Real.exp 1 := by
  have hepos : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
  have hsp : (1.772453 : ℝ) < Real.sqrt Real.pi := by
    rw [show (1.772453 : ℝ) = Real.sqrt (1.772453 ^ 2) from
      (Real.sqrt_sq (by norm_num)).symm]
    refine Real.sqrt_lt_sqrt (by positivity) ?_
    nlinarith [Real.pi_gt_d6]
  have h13 : Real.exp (-0.13) ≥ 1 - 0.13 := by
    have := Real.add_one_le_exp (-0.13 : ℝ)
    linarith
  have he13 : Real.exp 0.13 ≤ 1 / 0.87 := by
    have hpos : (0 : ℝ) < Real.exp 0.13 := Real.exp_pos _
    have hinv : Real.exp (-0.13) = (Real.exp 0.13)⁻¹ := by
      rw [← Real.exp_neg]
    rw [hinv] at h13
    rw [le_div_iff₀ (by norm_num : (0:ℝ) < 0.87)]
    have hmul := mul_le_mul_of_nonneg_right h13 hpos.le
    rw [inv_mul_cancel₀ (ne_of_gt hpos)] at hmul
    linarith [hmul]
  have h52 : Real.exp 0.52 ≤ (1 / 0.87) ^ 4 := by
    have hpow : Real.exp 0.52 = (Real.exp 0.13) ^ 4 := by
      rw [← Real.exp_nat_mul]
      norm_num
    rw [hpow]
    exact pow_le_pow_left₀ (Real.exp_pos _).le he13 4
  have hnum : ((1 : ℝ) / 0.87) ^ 4 < 1.772453 := by norm_num
  have h52lt : Real.exp 0.52 < Real.sqrt Real.pi := by linarith
  rw [lt_div_iff₀ hepos]
  have : Real.exp (-0.48) * Real.exp 1 = Real.exp 0.52 := by
    rw [← Real.exp_add]; norm_num
  rw [this]
  exact h52lt

/-- **The edge, under the Stirling scale.**  `E_m·e/(4m) ≤ 1 - 0.48/m` for `m ≥ 5`. -/
theorem firstEdge_le_scaled (hm : 5 ≤ m) :
    firstEdge m ≤ (1 - 0.48 / (m : ℝ)) * (4 * (m : ℝ) / Real.exp 1) := by
  have hmR : (5 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < (m : ℝ) := by linarith
  have he_lt : Real.exp 1 < 2.7182819 := by have := Real.exp_one_lt_d9; linarith
  have he_gt : (2.7182818 : ℝ) < Real.exp 1 := by have := Real.exp_one_gt_d9; linarith
  have hepos : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
  have hEle := firstEdge_le (by omega : 4 ≤ m)
  refine hEle.trans ?_
  rw [← sub_nonneg]
  have hid : (1 - 0.48 / (m : ℝ)) * (4 * (m : ℝ) / Real.exp 1)
      - (1.4204226 * (m : ℝ) - 1 + 2.642 / (m : ℝ))
      = ((4 - 1.4204226 * Real.exp 1) * (m : ℝ) ^ 2 + (Real.exp 1 - 1.92) * (m : ℝ)
          - 2.642 * Real.exp 1) / ((m : ℝ) * Real.exp 1) := by
    field_simp
    ring
  rw [hid]
  refine div_nonneg ?_ (by positivity)
  have hc1 : (0.1388909 : ℝ) ≤ 4 - 1.4204226 * Real.exp 1 := by nlinarith [he_lt]
  have hc2 : (0.7982818 : ℝ) ≤ Real.exp 1 - 1.92 := by linarith
  have hc3 : 2.642 * Real.exp 1 ≤ 7.18170078 := by nlinarith [he_lt]
  have hm2 : (25 : ℝ) ≤ (m : ℝ) ^ 2 := by nlinarith [hmR]
  nlinarith [hc1, hc2, hc3, hm2, hmR,
    mul_le_mul_of_nonneg_right hc1 (by positivity : (0 : ℝ) ≤ (m : ℝ) ^ 2),
    mul_le_mul_of_nonneg_right hc2 (by positivity : (0 : ℝ) ≤ (m : ℝ))]

/-- `(1 - 0.48/m)^m ≤ e^{-0.48}`, however large `m` is. -/
theorem one_sub_pow_le_exp (hm : 5 ≤ m) :
    (1 - 0.48 / (m : ℝ)) ^ m ≤ Real.exp (-0.48) := by
  have hmR : (5 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < (m : ℝ) := by linarith
  have hb : (0 : ℝ) ≤ 1 - 0.48 / (m : ℝ) := by
    have h1 : (0.48 : ℝ) / (m : ℝ) ≤ 1 := by rw [div_le_one hm0]; linarith
    linarith
  have hle : 1 - 0.48 / (m : ℝ) ≤ Real.exp (-(0.48 / (m : ℝ))) := by
    have := Real.add_one_le_exp (-(0.48 / (m : ℝ)))
    linarith
  calc (1 - 0.48 / (m : ℝ)) ^ m ≤ (Real.exp (-(0.48 / (m : ℝ)))) ^ m :=
        pow_le_pow_left₀ hb hle m
    _ = Real.exp (-0.48) := by
        rw [← Real.exp_nat_mul]
        congr 1
        field_simp

/-- **The inequality, for `m ≥ 5`.**  The lower edge of the first Rouché disc, raised to the `m`,
is under `(2m-1)!/(m-1)!` — so by `MLSpectrum.MLSpectrumData.lt_rpow_w_of_lt` no zero of `Φ_m`
lies at or below it, and the enumeration starts at the first disc. -/
theorem firstEdge_pow_lt_factorial_ratio (hm : 5 ≤ m) :
    (firstEdge m) ^ m < (Nat.factorial (2 * m - 1) : ℝ) / (Nat.factorial (m - 1) : ℝ) := by
  have hmR : (5 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < (m : ℝ) := by linarith
  have hepos : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
  have hG : (0 : ℝ) < 4 * (m : ℝ) / Real.exp 1 := by positivity
  have hEnn : 0 ≤ firstEdge m := firstEdge_nonneg (by omega)
  have hstep : (firstEdge m) ^ m
      ≤ ((1 - 0.48 / (m : ℝ)) * (4 * (m : ℝ) / Real.exp 1)) ^ m :=
    pow_le_pow_left₀ hEnn (firstEdge_le_scaled hm) m
  rw [mul_pow] at hstep
  have hG' : (0 : ℝ) < (4 * (m : ℝ) / Real.exp 1) ^ m := by positivity
  have hmid : (1 - 0.48 / (m : ℝ)) ^ m * (4 * (m : ℝ) / Real.exp 1) ^ m
      ≤ Real.exp (-0.48) * (4 * (m : ℝ) / Real.exp 1) ^ m :=
    mul_le_mul_of_nonneg_right (one_sub_pow_le_exp hm) hG'.le
  have hlast : Real.exp (-0.48) * (4 * (m : ℝ) / Real.exp 1) ^ m
      < (Real.sqrt Real.pi / Real.exp 1) * (4 * (m : ℝ) / Real.exp 1) ^ m :=
    mul_lt_mul_of_pos_right exp_neg_lt_sqrt_pi_div_exp hG'
  exact lt_of_le_of_lt (hstep.trans hmid)
    (lt_of_lt_of_le hlast (stirling_le_factorial_ratio (by omega)))

/-! ### `m = 4`, where the sine is exact -/

/-- At `m = 4` the edge is `√2(5π/4 - 1/4)` outright, since `\sin(π/4) = √2/2`. -/
theorem firstEdge_four : firstEdge 4 = Real.sqrt 2 * (5 / 4 * Real.pi - 1 / 4) := by
  have h2 : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hppos : (0 : ℝ) < Real.pi := Real.pi_pos
  rw [firstEdge]
  norm_num [Real.sin_pi_div_four]
  field_simp
  nlinarith [hsq, h2, hppos]

/-- **The inequality at `m = 4`.**  `(5.21)^4 = 736.9 < 840 = 7!/3!`. -/
theorem firstEdge_four_pow_lt :
    (firstEdge 4) ^ 4 < (Nat.factorial (2 * 4 - 1) : ℝ) / (Nat.factorial (4 - 1) : ℝ) := by
  have hs2 : Real.sqrt 2 < 1.4142136 := by
    rw [show (1.4142136 : ℝ) = Real.sqrt (1.4142136 ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hpu : Real.pi < 3.141593 := Real.pi_lt_d6
  have hppos : (0 : ℝ) < Real.pi := Real.pi_pos
  have hs2pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hb : firstEdge 4 ≤ 5.21 := by
    rw [firstEdge_four]
    nlinarith [hs2, hpu, hppos, hs2pos]
  have hnn : 0 ≤ firstEdge 4 := firstEdge_nonneg (by norm_num)
  have hpow := pow_le_pow_left₀ hnn hb 4
  norm_num
  nlinarith [hpow]

/-! ### The two cases together, and what they say about the zeros -/

/-- **The inequality, for every `m ≥ 4`.** -/
theorem firstEdge_pow_lt (hm : 4 ≤ m) :
    (firstEdge m) ^ m < (Nat.factorial (2 * m - 1) : ℝ) / (Nat.factorial (m - 1) : ℝ) := by
  rcases eq_or_lt_of_le hm with h | h
  · rw [← h]
    exact firstEdge_four_pow_lt
  · exact firstEdge_pow_lt_factorial_ratio (by omega)

/-- **No zero of `Φ_m` reaches the first Rouché disc**, for `m ≥ 4`.  This is the paper's "the
index `j = 0` is carried by the two-term function alone: there `e^{-ϰ_ms}` is of order one, the
remainder is not small, and no zero transfers" — proved rather than cited, and by a route that
touches none of the asymptotics: `eq:Phi-sums` bounds every zero below by `(2m-1)!/(m-1)!`, and
Stirling puts that above the edge.

What this leaves of the index alignment is the count over the discs *between* the first and the
threshold, and `m = 3`, where the first symmetric function alone is short — `60` against an edge
of `61.3` — and the second is needed. -/
theorem MLSpectrumData.firstEdge_lt_rpow_w {m : ℕ} (D : MLSpectrumData m) (hm : 4 ≤ m) (j : ℕ) :
    firstEdge m < D.w j ^ ((m : ℝ))⁻¹ :=
  D.lt_rpow_w_of_lt (firstEdge_nonneg (by omega)) (firstEdge_pow_lt hm) j

end NewtonBoundary
