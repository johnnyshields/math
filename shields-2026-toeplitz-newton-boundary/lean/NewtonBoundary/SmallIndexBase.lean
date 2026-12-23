/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johnny Shields
-/
import NewtonBoundary.AlignDischarge
import NewtonBoundary.MLPowerSum

/-!
# The index alignment below `m = 10`

`AlignDischarge` proves the index alignment of `thm:ML-spectrum` for every `m ≥ 10`, taking the
induction's base from the Hadamard-gap count of `InteriorCount`.  That count needs
`5(k_0+1) ≤ m`, so with `k_0 ≥ 1` it says nothing at all below `m = 10`.  This module supplies
the base by a second route, which runs at `k_0 = 1` for every `m` in `3, …, 9`.

Nothing is wrong with the induction at small `m`: `align_base`, `align_step` and `align_from` are
stated at `3 ≤ m` throughout, and their three criteria hold at `k_0 = 1` for every `m ≥ 3` with
the tightest of them clearing by a factor of five.  Only the base needs a new argument.

The route is the first Rouché disc itself, taken at the radius
\[
  \rho'_m = \frac{1}{4\sin(\pi/m)} = 2\rho_m
\]
that `EdgeInequality.firstEdge` is already stated at.  `MLPowerSum` puts **every** zero of `Φ_m`
above `firstEdge m = s_1 - \rho'_m`, for every `m ≥ 3`, so the zero that
`exists_Phi_zero_unique` finds in that disc can only be `w_0`; uniqueness then puts `w_1` beyond
the disc.  Those are exactly `align_from`'s two inputs at `k_0 = 1`, with room to spare because
the alignment radius `ρ_m` is half the disc radius.

Two `\sin(\pi/m)` cancellations make the disc's own hypotheses `m`-free enough to check.  The
first is `\varkappa_m = \cos(\pi/m) - \cos(3\pi/m) = 2\sin(2\pi/m)\sin(\pi/m)`, so
\[
  \varkappa_m \cdot \mathrm{firstEdge}(m)
    = 2\sin(2\pi/m)\Bigl(\pi\bigl(\tfrac32 - \tfrac1m\bigr) - \tfrac14\Bigr) ,
\]
and the second is that `4\rho'_m\sin(\pi/m) = 1` and `2\rho'_m\sin(\pi/m) = 1/2`, which clear the
radius out of both threshold arguments.  What is left is one inequality per criterion, checked
over the seven values.  `scripts/check_ml_small_m_base.py` measures every step.

## Main results

* `mlGap_eq`, `mlGap_mul_firstEdge` — the two cancellations.
* `mlCircleThreshold_lt_firstEdge`, `mlThreshold_lt_firstEdge` — the disc's hypotheses.
* `MLSpectrumData.abs_rpow_w_zero_sub_lt`, `MLSpectrumData.le_rpow_w_one` — `w_0` is the disc's
  zero and `w_1` is beyond it.
* `MLSpectrumData.align_small` — the index alignment for `3 ≤ m ≤ 9`.
* `MLSpectrumData.align_holds_of_two_le` — the alignment for every `m ≥ 3`, both routes joined.
-/

open Filter Metric

namespace NewtonBoundary

variable {m : ℕ}

/-! ## Elementary bounds at `π/m`, sharp enough for `m ≤ 9` -/

/-- `\sin(π/m)` from below, off `Real.sin_gt_sub_cube` and `3.14 < π < 3.15`.  `two_div_le_sin`
is too lossy here: at `m = 9` it gives `0.222` against a true `0.342`, and the circle criterion
does not survive that. -/
theorem sin_pi_div_lb (hm : 3 ≤ m) :
    (314 : ℝ) / 100 / m - ((315 : ℝ) / 100 / m) ^ 3 / 6 ≤ Real.sin (Real.pi / m) := by
  have hm3 : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hpl : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
  have hpu : Real.pi < 3.15 := Real.pi_lt_d2
  have hmpos : (0 : ℝ) < (m : ℝ) := by linarith
  have hcube := Real.sin_gt_sub_cube (x := Real.pi / m) (by positivity)
  have h1 : (314 : ℝ) / 100 / m ≤ Real.pi / m := by gcongr; linarith
  have h2 : (Real.pi / m) ^ 3 / 6 ≤ ((315 : ℝ) / 100 / m) ^ 3 / 6 := by
    gcongr
    linarith
  linarith

/-- `\cos(π/m) ≥ 1 - 5/m²`, off `1 - x²/2 ≤ \cos x` and `π² < 10`. -/
theorem cos_pi_div_lb (hm : 3 ≤ m) : 1 - 5 / (m : ℝ) ^ 2 ≤ Real.cos (Real.pi / m) := by
  have hm3 : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hpu : Real.pi < 3.15 := Real.pi_lt_d2
  have hpi := Real.pi_pos
  have hmpos : (0 : ℝ) < (m : ℝ) := by linarith
  have hpi2 : Real.pi ^ 2 < 10 := by nlinarith
  have hq := Real.one_sub_sq_div_two_le_cos (x := Real.pi / m)
  have hsq : (Real.pi / m) ^ 2 / 2 ≤ 5 / (m : ℝ) ^ 2 := by
    rw [div_pow, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  linarith

/-- The cube bound is positive over the range, which every division by it needs.  Cleared of
denominators it is `3.14 m² > 3.15³/6`, and `m ≥ 3`. -/
theorem sin_pi_div_lb_pos (hm : 3 ≤ m) :
    0 < (314 : ℝ) / 100 / m - ((315 : ℝ) / 100 / m) ^ 3 / 6 := by
  have hm3 : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hmpos : (0 : ℝ) < (m : ℝ) := by linarith
  have h : (314 : ℝ) / 100 / m - ((315 : ℝ) / 100 / m) ^ 3 / 6
      = ((314 : ℝ) / 100 * (m : ℝ) ^ 2 - ((315 : ℝ) / 100) ^ 3 / 6) / (m : ℝ) ^ 3 := by
    field_simp
  rw [h]
  apply div_pos _ (by positivity)
  nlinarith

/-! ## The two `\sin(π/m)` cancellations -/

/-- `ϰ_m = \cos(π/m) - \cos(3π/m) = 2\sin(2π/m)\sin(π/m)`. -/
theorem mlGap_eq (m : ℕ) :
    mlGap m = 2 * Real.sin (2 * Real.pi / m) * Real.sin (Real.pi / m) := by
  rw [mlGap, Real.cos_sub_cos]
  have h1 : (Real.pi / m + 3 * Real.pi / m) / 2 = 2 * Real.pi / m := by ring
  have h2 : (Real.pi / m - 3 * Real.pi / m) / 2 = -(Real.pi / m) := by ring
  rw [h1, h2, Real.sin_neg]
  ring

/-- **The first cancellation.**  `σ = \sin(π/m)` divides out of `ϰ_m · \mathrm{firstEdge}(m)`,
leaving a quantity whose only transcendental is `\sin(2π/m)`. -/
theorem mlGap_mul_firstEdge (hm : 2 ≤ m) :
    mlGap m * firstEdge m
      = 2 * Real.sin (2 * Real.pi / m) * (Real.pi * (3 / 2 - 1 / (m : ℝ)) - 1 / 4) := by
  have hσ := sin_pi_div_pos hm
  have hpi := Real.pi_pos
  rw [mlGap_eq, firstEdge]
  field_simp

/-- The same quantity from below, through `sin_pi_div_lb` and `cos_pi_div_lb`. -/
theorem gap_mul_firstEdge_lb (hm : 3 ≤ m) :
    2 * (2 * ((314 : ℝ) / 100 / m - ((315 : ℝ) / 100 / m) ^ 3 / 6) * (1 - 5 / (m : ℝ) ^ 2))
          * ((314 : ℝ) / 100 * (3 / 2 - 1 / (m : ℝ)) - 1 / 4)
      ≤ mlGap m * firstEdge m := by
  have hm3 : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hmpos : (0 : ℝ) < (m : ℝ) := by linarith
  have hpl : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
  have hs := sin_pi_div_lb hm
  have hspos := sin_pi_div_lb_pos hm
  have hc := cos_pi_div_lb hm
  have hcpos : (0 : ℝ) < 1 - 5 / (m : ℝ) ^ 2 := by
    rw [sub_pos, div_lt_one (by positivity)]
    nlinarith
  have hcle : Real.cos (Real.pi / m) ≤ 1 := Real.cos_le_one _
  have hfac : (0 : ℝ) < (314 : ℝ) / 100 * (3 / 2 - 1 / (m : ℝ)) - 1 / 4 := by
    have : 1 / (m : ℝ) ≤ 1 / 3 := by
      rw [div_le_div_iff₀ hmpos (by norm_num)]; linarith
    nlinarith
  have hsn : (0 : ℝ) < Real.sin (Real.pi / m) := lt_of_lt_of_le hspos hs
  have hcn : (0 : ℝ) < Real.cos (Real.pi / m) := lt_of_lt_of_le hcpos hc
  rw [mlGap_mul_firstEdge (by omega), sin_two_pi_div_eq]
  have hfac' : (314 : ℝ) / 100 * (3 / 2 - 1 / (m : ℝ)) - 1 / 4
      ≤ Real.pi * (3 / 2 - 1 / (m : ℝ)) - 1 / 4 := by
    have : (0 : ℝ) < 3 / 2 - 1 / (m : ℝ) := by
      have : 1 / (m : ℝ) ≤ 1 / 3 := by
        rw [div_le_div_iff₀ hmpos (by norm_num)]; linarith
      linarith
    nlinarith
  gcongr

/-- **The arithmetic of the range.**  `17/5 + 1/(2\,\mathrm{sinLB}(m))` is under the crude
lower bound of `ϰ_m·\mathrm{firstEdge}(m)` for each of the seven values.  The tightest is
`m = 9`, where it clears by 8%. -/
theorem crude_circle_lt (h3 : 3 ≤ m) (h9 : m ≤ 9) :
    (17 : ℝ) / 5 + 1 / (2 * ((314 : ℝ) / 100 / m - ((315 : ℝ) / 100 / m) ^ 3 / 6))
      < 2 * (2 * ((314 : ℝ) / 100 / m - ((315 : ℝ) / 100 / m) ^ 3 / 6) * (1 - 5 / (m : ℝ) ^ 2))
          * ((314 : ℝ) / 100 * (3 / 2 - 1 / (m : ℝ)) - 1 / 4) := by
  interval_cases m <;> norm_num

/-! ## The two thresholds of `exists_Phi_zero_unique`, at `ρ' = 1/(4\sin(π/m))` -/

/-- `e^3 > 20`, off `Real.exp_one_gt_d9`. -/
theorem exp_three_gt : (20 : ℝ) < Real.exp 3 := by
  have he1 : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  have hepos : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
  have h : Real.exp 3 = Real.exp 1 * (Real.exp 1 * Real.exp 1) := by
    rw [← Real.exp_add, ← Real.exp_add]; norm_num
  rw [h]; nlinarith

/-- `\log(4(m-2)) < 17/5` for `m ≤ 9`.  `28 < e^3 e^{2/5}`, with `e^3 > 20.08` from
`Real.exp_one_gt_d9` and `e^{2/5} ≥ 1.49` from four Taylor terms. -/
theorem log_four_mul_sub_lt (h3 : 3 ≤ m) (h9 : m ≤ 9) :
    Real.log (4 * ((m : ℝ) - 2)) < 17 / 5 := by
  have hm9 : (m : ℝ) ≤ 9 := by exact_mod_cast h9
  have hm3 : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast h3
  have he3 : (20 : ℝ) < Real.exp 3 := exp_three_gt
  have he25 : (149 : ℝ) / 100 ≤ Real.exp (2 / 5) := by
    have h := Real.sum_le_exp_of_nonneg (x := (2 : ℝ) / 5) (by norm_num) 4
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    linarith
  have hexp : (28 : ℝ) < Real.exp (17 / 5) := by
    have h : Real.exp (17 / 5) = Real.exp 3 * Real.exp (2 / 5) := by
      rw [← Real.exp_add]; norm_num
    rw [h]; nlinarith [Real.exp_pos (3 : ℝ), Real.exp_pos ((2 : ℝ) / 5)]
  rw [Real.log_lt_iff_lt_exp (by linarith)]
  linarith

/-- **`mlCircleThreshold`.**  At `ρ' = 1/(4σ)` one has `2ρ'σ = 1/2`, so the argument of the
logarithm is `4(m-2)e^{2ρ'}` and the condition is `\log(4(m-2)) + 2ρ' < ϰ_m·\mathrm{firstEdge}(m)`.
Both sides are then free of `σ` except through `2ρ' = 1/(2σ)`, which `sin_pi_div_lb` caps. -/
theorem mlCircleThreshold_lt_firstEdge (h3 : 3 ≤ m) (h9 : m ≤ 9) :
    mlCircleThreshold m (1 / (4 * Real.sin (Real.pi / m))) < firstEdge m := by
  have hσ := sin_pi_div_pos (m := m) (by omega)
  have hs := sin_pi_div_lb h3
  have hspos := sin_pi_div_lb_pos h3
  have hκ := mlGap_pos h3
  have hm3 : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast h3
  have hmpos : (0 : ℝ) < (m : ℝ) := by linarith
  have hρ : 2 * (1 / (4 * Real.sin (Real.pi / m))) * Real.sin (Real.pi / m) = 1 / 2 := by
    field_simp
    norm_num
  -- the logarithm's argument collapses to `4(m-2)e^{2ρ'}`
  have harg : ((m : ℝ) - 2) * Real.exp (2 * (1 / (4 * Real.sin (Real.pi / m))))
      / (2 * (1 / (4 * Real.sin (Real.pi / m))) * Real.sin (Real.pi / m)
          * (1 - 2 * (1 / (4 * Real.sin (Real.pi / m))) * Real.sin (Real.pi / m)))
      = 4 * ((m : ℝ) - 2) * Real.exp (2 * (1 / (4 * Real.sin (Real.pi / m)))) := by
    rw [hρ]; ring
  have hlog : Real.log (4 * ((m : ℝ) - 2)
        * Real.exp (2 * (1 / (4 * Real.sin (Real.pi / m)))))
      = Real.log (4 * ((m : ℝ) - 2)) + 2 * (1 / (4 * Real.sin (Real.pi / m))) := by
    rw [Real.log_mul (by nlinarith) (Real.exp_ne_zero _), Real.log_exp]
  -- `2ρ' = 1/(2σ) ≤ 1/(2·sin_lb m)`
  have hcap : 2 * (1 / (4 * Real.sin (Real.pi / m)))
      ≤ 1 / (2 * ((314 : ℝ) / 100 / m - ((315 : ℝ) / 100 / m) ^ 3 / 6)) := by
    rw [show 2 * (1 / (4 * Real.sin (Real.pi / m))) = 1 / (2 * Real.sin (Real.pi / m)) by
      field_simp
      norm_num]
    gcongr
  have hcrude := crude_circle_lt h3 h9
  have hglb := gap_mul_firstEdge_lb h3
  rw [mlCircleThreshold, harg, hlog, div_lt_iff₀ hκ]
  have hlogb := log_four_mul_sub_lt h3 h9
  nlinarith

/-- **`mlThreshold`.**  At `ρ' = 1/(4σ)` one has `4ρ'σ = 1`, so the argument is `π(m-2)`; since
`π < 4` and `2ρ' > 0` this is implied by the circle condition. -/
theorem mlThreshold_lt_firstEdge (h3 : 3 ≤ m) (h9 : m ≤ 9) :
    mlThreshold m (1 / (4 * Real.sin (Real.pi / m))) < firstEdge m := by
  have hσ := sin_pi_div_pos (m := m) (by omega)
  have hκ := mlGap_pos h3
  have hm3 : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast h3
  have hpu : Real.pi < 3.15 := Real.pi_lt_d2
  have hpl : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
  have hρpos : (0 : ℝ) < 1 / (4 * Real.sin (Real.pi / m)) := by positivity
  have harg : Real.pi * ((m : ℝ) - 2)
      / (4 * (1 / (4 * Real.sin (Real.pi / m))) * Real.sin (Real.pi / m))
      = Real.pi * ((m : ℝ) - 2) := by
    rw [show 4 * (1 / (4 * Real.sin (Real.pi / m))) * Real.sin (Real.pi / m) = 1 by field_simp]
    ring
  have hle : Real.log (Real.pi * ((m : ℝ) - 2)) ≤ Real.log (4 * ((m : ℝ) - 2)) := by
    apply Real.log_le_log (by nlinarith)
    nlinarith
  have hlogb := log_four_mul_sub_lt h3 h9
  have hcrude := crude_circle_lt h3 h9
  have hglb := gap_mul_firstEdge_lb h3
  have hcap : (0 : ℝ) < 1 / (2 * ((314 : ℝ) / 100 / m - ((315 : ℝ) / 100 / m) ^ 3 / 6)) := by
    have := sin_pi_div_lb_pos h3; positivity
  rw [mlThreshold, harg, div_lt_iff₀ hκ]
  nlinarith

/-! ## The three criteria of `align_from`, at `k_0 = 1` -/

/-- **The `σ`-free exponent at `s_1 + ρ_m`.**  `rate_mul_mlZero` and `rate_mul_rho` between them
put it at `(\cos(π/m)/m)(8π(3/2 - 1/m) + 1)`, and `3` is under that for every `m` in the range.
`\sin(1/8) > 383/3072` needs only `e^E > 1 + 3072/383 = 9.03`, so `3` is generous. -/
theorem rate_small_gap_ge (h3 : 3 ≤ m) (h9 : m ≤ 9) :
    (3 : ℝ)
      ≤ 4 * Real.sin (2 * Real.pi / m) * (mlZero m 1 + (8 * Real.sin (Real.pi / m))⁻¹) / m := by
  have hm3 : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast h3
  have hmpos : (0 : ℝ) < (m : ℝ) := by linarith
  have hpl : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
  have hc := cos_pi_div_lb h3
  have hcpos : (0 : ℝ) < 1 - 5 / (m : ℝ) ^ 2 := by
    rw [sub_pos, div_lt_one (by positivity)]; nlinarith
  have hsplit : 4 * Real.sin (2 * Real.pi / m)
        * (mlZero m 1 + (8 * Real.sin (Real.pi / m))⁻¹) / m
      = 4 * Real.sin (2 * Real.pi / m) * mlZero m 1 / m
        + 4 * Real.sin (2 * Real.pi / m) * (8 * Real.sin (Real.pi / m))⁻¹ / m := by ring
  rw [hsplit, rate_mul_mlZero (by omega) 1, rate_mul_rho (by omega)]
  have hfrac : (0 : ℝ) < 3 / 2 - 1 / (m : ℝ) := by
    have : 1 / (m : ℝ) ≤ 1 / 3 := by rw [div_le_div_iff₀ hmpos (by norm_num)]; linarith
    linarith
  have harith : (3 : ℝ)
      ≤ (1 - 5 / (m : ℝ) ^ 2) / m * (8 * (314 / 100) * (3 / 2 - 1 / (m : ℝ)) + 1) := by
    interval_cases m <;> norm_num
  have hB : (0 : ℝ) < 8 * (314 / 100) * (3 / 2 - 1 / (m : ℝ)) + 1 := by nlinarith
  have hBD : 8 * (314 / 100) * (3 / 2 - 1 / (m : ℝ)) + 1
      ≤ 8 * Real.pi * (3 / 2 - 1 / (m : ℝ)) + 1 := by nlinarith
  have hprod := mul_le_mul hc hBD hB.le (hcpos.le.trans hc)
  have hgoal : 8 * Real.pi * Real.cos (Real.pi / m) / m * (((1 : ℕ) : ℝ) + 1 / 2 - 1 / (m : ℝ))
        + Real.cos (Real.pi / m) / m
      = Real.cos (Real.pi / m) * (8 * Real.pi * (3 / 2 - 1 / (m : ℝ)) + 1) / m := by
    push_cast; field_simp; ring
  rw [hgoal]
  calc (3 : ℝ)
      ≤ (1 - 5 / (m : ℝ) ^ 2) / m * (8 * (314 / 100) * (3 / 2 - 1 / (m : ℝ)) + 1) := harith
    _ = (1 - 5 / (m : ℝ) ^ 2) * (8 * (314 / 100) * (3 / 2 - 1 / (m : ℝ)) + 1) / m := by ring
    _ ≤ Real.cos (Real.pi / m) * (8 * Real.pi * (3 / 2 - 1 / (m : ℝ)) + 1) / m := by gcongr

/-- **The `σ`-free exponent at `s_2 - ρ_m`**, `(\cos(π/m)/m)(8π(5/2 - 1/m) - 1)`.  The circle
criterion needs `e^E > 20`, so the same constant `3` carries it. -/
theorem rate_small_circ_ge (h3 : 3 ≤ m) (h9 : m ≤ 9) :
    (3 : ℝ)
      ≤ 4 * Real.sin (2 * Real.pi / m) * (mlZero m 2 - (8 * Real.sin (Real.pi / m))⁻¹) / m := by
  have hm3 : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast h3
  have hmpos : (0 : ℝ) < (m : ℝ) := by linarith
  have hpl : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
  have hc := cos_pi_div_lb h3
  have hcpos : (0 : ℝ) < 1 - 5 / (m : ℝ) ^ 2 := by
    rw [sub_pos, div_lt_one (by positivity)]; nlinarith
  have hcle : Real.cos (Real.pi / m) ≤ 1 := Real.cos_le_one _
  have hsplit : 4 * Real.sin (2 * Real.pi / m)
        * (mlZero m 2 - (8 * Real.sin (Real.pi / m))⁻¹) / m
      = 4 * Real.sin (2 * Real.pi / m) * mlZero m 2 / m
        - 4 * Real.sin (2 * Real.pi / m) * (8 * Real.sin (Real.pi / m))⁻¹ / m := by ring
  rw [hsplit, rate_mul_mlZero (by omega) 2, rate_mul_rho (by omega)]
  have hinv : 1 / (m : ℝ) ≤ 1 / 3 := by rw [div_le_div_iff₀ hmpos (by norm_num)]; linarith
  have hfrac : (0 : ℝ) < 5 / 2 - 1 / (m : ℝ) := by linarith
  have harith : (3 : ℝ)
      ≤ (1 - 5 / (m : ℝ) ^ 2) / m * (8 * (314 / 100) * (5 / 2 - 1 / (m : ℝ)) - 1) := by
    interval_cases m <;> norm_num
  have hB : (0 : ℝ) < 8 * (314 / 100) * (5 / 2 - 1 / (m : ℝ)) - 1 := by nlinarith
  have hBD : 8 * (314 / 100) * (5 / 2 - 1 / (m : ℝ)) - 1
      ≤ 8 * Real.pi * (5 / 2 - 1 / (m : ℝ)) - 1 := by nlinarith
  have hprod := mul_le_mul hc hBD hB.le (hcpos.le.trans hc)
  have hgoal : 8 * Real.pi * Real.cos (Real.pi / m) / m * (((2 : ℕ) : ℝ) + 1 / 2 - 1 / (m : ℝ))
        - Real.cos (Real.pi / m) / m
      = Real.cos (Real.pi / m) * (8 * Real.pi * (5 / 2 - 1 / (m : ℝ)) - 1) / m := by
    push_cast; field_simp; ring
  rw [hgoal]
  calc (3 : ℝ)
      ≤ (1 - 5 / (m : ℝ) ^ 2) / m * (8 * (314 / 100) * (5 / 2 - 1 / (m : ℝ)) - 1) := harith
    _ = (1 - 5 / (m : ℝ) ^ 2) * (8 * (314 / 100) * (5 / 2 - 1 / (m : ℝ)) - 1) / m := by ring
    _ ≤ Real.cos (Real.pi / m) * (8 * Real.pi * (5 / 2 - 1 / (m : ℝ)) - 1) / m := by gcongr

/-- **`hside` at `k_0 = 1`.** -/
theorem side_small (h3 : 3 ≤ m) (h9 : m ≤ 9) :
    (8 * Real.sin (Real.pi / m))⁻¹
      ≤ (mlZero m 2 - (8 * Real.sin (Real.pi / m))⁻¹) * Real.sin (Real.pi / m) := by
  have hσ := sin_pi_div_pos (m := m) (by omega)
  have hm3 : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast h3
  have hm9 : (m : ℝ) ≤ 9 := by exact_mod_cast h9
  have hpl : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
  have hzero : mlZero m 2 * Real.sin (Real.pi / m) = Real.pi * (5 / 2 - 1 / (m : ℝ)) := by
    rw [mlZero]
    push_cast
    field_simp
    ring
  have hsub : (mlZero m 2 - (8 * Real.sin (Real.pi / m))⁻¹) * Real.sin (Real.pi / m)
      = mlZero m 2 * Real.sin (Real.pi / m) - 1 / 8 := by
    rw [sub_mul, rho_mul_sin (by omega)]
  have hrho := rho_le (m := m) (by omega)
  have hfrac : 1 / (m : ℝ) ≤ 1 / 3 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  rw [hsub, hzero]
  nlinarith

/-- **`hcritgap` at `k_0 = 1`.** -/
theorem critgap_small (h3 : 3 ≤ m) (h9 : m ≤ 9) :
    mlGeom m (mlZero m 1 + (8 * Real.sin (Real.pi / m))⁻¹)
        / (1 - mlGeom m (mlZero m 1 + (8 * Real.sin (Real.pi / m))⁻¹))
      < Real.sin ((8 * Real.sin (Real.pi / m))⁻¹ * Real.sin (Real.pi / m)) := by
  have hu : mlGeom m (mlZero m 1 + (8 * Real.sin (Real.pi / m))⁻¹) < 1 / 10 := by
    rw [mlGeom]
    refine exp_neg_lt (by norm_num) ?_
    have h1 := Real.exp_le_exp.mpr (rate_small_gap_ge h3 h9)
    have h2 := exp_three_gt
    rw [show (1 : ℝ) / (1 / 10) = 10 by norm_num]
    linarith
  have hmono := div_one_sub_mono hu.le (by norm_num : (1 : ℝ) / 10 < 1)
  have hval : (1 : ℝ) / 10 / (1 - 1 / 10) = 1 / 9 := by norm_num
  rw [rho_mul_sin (by omega)]
  have hsin := Real.sin_gt_sub_cube (x := 1 / 8) (by norm_num)
  have hnum : (1 : ℝ) / 8 - (1 / 8) ^ 3 / 6 = 383 / 3072 := by norm_num
  rw [hnum] at hsin
  rw [hval] at hmono
  linarith

/-- **`hcritcirc` at `k_0 = 1`.** -/
theorem critcirc_small (h3 : 3 ≤ m) (h9 : m ≤ 9) :
    2 * Real.exp (2 * (8 * Real.sin (Real.pi / m))⁻¹ * Real.sin (2 * Real.pi / m))
        * (mlGeom m (mlZero m 2 - (8 * Real.sin (Real.pi / m))⁻¹)
            / (1 - mlGeom m (mlZero m 2 - (8 * Real.sin (Real.pi / m))⁻¹)))
      < 2 * (8 * Real.sin (Real.pi / m))⁻¹ * Real.sin (Real.pi / m)
          * (1 - 2 * (8 * Real.sin (Real.pi / m))⁻¹ * Real.sin (Real.pi / m)) := by
  have hσ := sin_pi_div_pos (m := m) (by omega)
  have hcos1 : Real.cos (Real.pi / m) ≤ 1 := Real.cos_le_one _
  have hrhs : 2 * (8 * Real.sin (Real.pi / m))⁻¹ * Real.sin (Real.pi / m)
      * (1 - 2 * (8 * Real.sin (Real.pi / m))⁻¹ * Real.sin (Real.pi / m)) = 3 / 16 := by
    have h := rho_mul_sin (m := m) (by omega)
    have h2 : 2 * (8 * Real.sin (Real.pi / m))⁻¹ * Real.sin (Real.pi / m) = 1 / 4 := by
      rw [mul_assoc, h]; ring
    rw [h2]; norm_num
  have hfac : 2 * (8 * Real.sin (Real.pi / m))⁻¹ * Real.sin (2 * Real.pi / m)
      = Real.cos (Real.pi / m) / 2 := by
    rw [sin_two_pi_div_eq]; field_simp; ring
  have hexpfac : Real.exp (2 * (8 * Real.sin (Real.pi / m))⁻¹ * Real.sin (2 * Real.pi / m))
      < 33 / 20 := by
    rw [hfac]
    refine lt_of_le_of_lt (Real.exp_le_exp.mpr ?_) exp_half_lt
    linarith
  have hu : mlGeom m (mlZero m 2 - (8 * Real.sin (Real.pi / m))⁻¹) < 1 / 20 := by
    rw [mlGeom]
    refine exp_neg_lt (by norm_num) ?_
    have h1 := Real.exp_le_exp.mpr (rate_small_circ_ge h3 h9)
    have h2 := exp_three_gt
    rw [show (1 : ℝ) / (1 / 20) = 20 by norm_num]
    linarith
  have hmono := div_one_sub_mono hu.le (by norm_num : (1 : ℝ) / 20 < 1)
  have hval : (1 : ℝ) / 20 / (1 - 1 / 20) = 1 / 19 := by norm_num
  rw [hval] at hmono
  have hgpos : 0 ≤ mlGeom m (mlZero m 2 - (8 * Real.sin (Real.pi / m))⁻¹)
      / (1 - mlGeom m (mlZero m 2 - (8 * Real.sin (Real.pi / m))⁻¹)) :=
    div_nonneg (mlGeom_pos m _).le (by linarith)
  have hepos := Real.exp_pos (2 * (8 * Real.sin (Real.pi / m))⁻¹ * Real.sin (2 * Real.pi / m))
  rw [hrhs]
  nlinarith

/-! ## The disc identification, and the base at `k_0 = 1` -/

/-- **The first Rouché disc holds exactly one zero of `Φ_m(s^m)`**, at the radius
`ρ'_m = 1/(4\sin(π/m))`.  This is `exists_Phi_zero_unique` at `j = 1`, whose two threshold
hypotheses are what the section above discharges. -/
theorem first_disc_zero (h3 : 3 ≤ m) (h9 : m ≤ 9) :
    ∃ s : ℝ, |s - mlZero m 1| < 1 / (4 * Real.sin (Real.pi / m)) ∧ 0 < s ∧
      Phi m ((s : ℂ) ^ m) = 0 ∧
      ∀ z : ℂ, z ∈ Metric.ball ((mlZero m 1 : ℝ) : ℂ) (1 / (4 * Real.sin (Real.pi / m))) →
        Phi m (z ^ m) = 0 → z = (s : ℂ) := by
  have hσ := sin_pi_div_pos (m := m) (by omega)
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hρ : (0 : ℝ) < 1 / (4 * Real.sin (Real.pi / m)) := by positivity
  have hrs : 1 / (4 * Real.sin (Real.pi / m)) * Real.sin (Real.pi / m) = 1 / 4 := by
    field_simp
  have hρ1 : 1 / (4 * Real.sin (Real.pi / m)) < Real.pi / Real.sin (Real.pi / m) := by
    rw [lt_div_iff₀ hσ]; nlinarith
  have hρ2 : 2 * (1 / (4 * Real.sin (Real.pi / m))) * Real.sin (Real.pi / m) < 1 := by
    rw [mul_assoc, hrs]; norm_num
  have hedge : mlZero m 1 - 1 / (4 * Real.sin (Real.pi / m)) = firstEdge m :=
    (firstEdge_eq_mlZero_sub (by omega)).symm
  have hle : 1 / (4 * Real.sin (Real.pi / m)) ≤ mlZero m 1 := by
    have hz : mlZero m 1 * Real.sin (Real.pi / m) = Real.pi * (3 / 2 - 1 / (m : ℝ)) := by
      rw [mlZero]; push_cast; field_simp; ring
    have hm3 : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast h3
    have hinv : 1 / (m : ℝ) ≤ 1 / 3 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
    nlinarith
  refine exists_Phi_zero_unique h3 1 hρ hρ1 hρ2 hle ?_ ?_
  · rw [hedge]; exact mlCircleThreshold_lt_firstEdge h3 h9
  · rw [hedge]; exact mlThreshold_lt_firstEdge h3 h9

namespace MLSpectrumData

/-- **`w_0` is the zero the first Rouché disc holds.**  Some zero of `Φ_m(s^m)` sits within
`ρ'_m = 1/(4\sin(π/m))` of `s_1`, and `MLPowerSum.firstEdge_lt_rpow_w_ge_three` puts every zero
above `s_1 - ρ'_m`; the smallest is then trapped between the two. -/
theorem abs_rpow_w_zero_sub_lt (D : MLSpectrumData m) (h3 : 3 ≤ m) (h9 : m ≤ 9) :
    |D.w 0 ^ ((m : ℝ))⁻¹ - mlZero m 1| < 1 / (4 * Real.sin (Real.pi / m)) := by
  obtain ⟨s, habs, hpos, hzero, -⟩ := first_disc_zero h3 h9
  obtain ⟨i, hi⟩ := D.exists_index_of_zero hpos hzero
  have hlow := D.firstEdge_lt_rpow_w_ge_three h3 0
  rw [firstEdge_eq_mlZero_sub (by omega)] at hlow
  have hle : D.w 0 ^ ((m : ℝ))⁻¹ ≤ s := by
    rw [hi]; exact D.rpow_w_strictMono.monotone (Nat.zero_le i)
  have := abs_lt.mp habs
  rw [abs_lt]
  constructor <;> linarith

/-- **`w_1` is beyond that disc.**  Uniqueness in the disc, against `w_0` already being in it. -/
theorem le_rpow_w_one (D : MLSpectrumData m) (h3 : 3 ≤ m) (h9 : m ≤ 9) :
    mlZero m 1 + 1 / (4 * Real.sin (Real.pi / m)) ≤ D.w 1 ^ ((m : ℝ))⁻¹ := by
  obtain ⟨s, -, -, -, huniq⟩ := first_disc_zero h3 h9
  have hσ := sin_pi_div_pos (m := m) (by omega)
  have hmem : ∀ t : ℝ, |t - mlZero m 1| < 1 / (4 * Real.sin (Real.pi / m)) →
      ((t : ℝ) : ℂ) ∈ Metric.ball ((mlZero m 1 : ℝ) : ℂ) (1 / (4 * Real.sin (Real.pi / m))) := by
    intro t ht
    rw [Metric.mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs]
    exact ht
  by_contra hcon
  push Not at hcon
  have hlow := D.firstEdge_lt_rpow_w_ge_three h3 1
  rw [firstEdge_eq_mlZero_sub (by omega)] at hlow
  have h1 : |D.w 1 ^ ((m : ℝ))⁻¹ - mlZero m 1| < 1 / (4 * Real.sin (Real.pi / m)) :=
    abs_lt.mpr ⟨by linarith, by linarith⟩
  have e0 := huniq _ (hmem _ (D.abs_rpow_w_zero_sub_lt h3 h9)) (D.Phi_rpow_w 0)
  have e1 := huniq _ (hmem _ h1) (D.Phi_rpow_w 1)
  have : D.w 0 ^ ((m : ℝ))⁻¹ = D.w 1 ^ ((m : ℝ))⁻¹ := by
    exact_mod_cast e0.trans e1.symm
  exact absurd this (ne_of_lt (D.rpow_w_strictMono (by norm_num)))

/-- **The base of the induction at `k_0 = 1`**, from the two placements above. -/
theorem align_base_one (D : MLSpectrumData m) (h3 : 3 ≤ m) (h9 : m ≤ 9) :
    |D.w 1 ^ ((m : ℝ))⁻¹ - mlZero m 2| < (8 * Real.sin (Real.pi / m))⁻¹ := by
  have hσ := sin_pi_div_pos (m := m) (by omega)
  have hρ : (0 : ℝ) < (8 * Real.sin (Real.pi / m))⁻¹ := rho_pos (by omega)
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hdouble : 1 / (4 * Real.sin (Real.pi / m)) = 2 * (8 * Real.sin (Real.pi / m))⁻¹ := by
    field_simp
    norm_num
  have hsp : 2 * (8 * Real.sin (Real.pi / m))⁻¹ < Real.pi / Real.sin (Real.pi / m) := by
    rw [lt_div_iff₀ hσ]
    have := rho_mul_sin (m := m) (by omega)
    nlinarith
  have hρ' : (8 * Real.sin (Real.pi / m))⁻¹ * Real.sin (Real.pi / m) ≤ Real.pi / 2 := by
    rw [rho_mul_sin (by omega)]; linarith
  have hS₀ : (0 : ℝ) < mlZero m 1 + (8 * Real.sin (Real.pi / m))⁻¹ := by
    linarith [mlZero_pos h3 1]
  have hlowprev : mlZero m 1 + (8 * Real.sin (Real.pi / m))⁻¹ < D.w 1 ^ ((m : ℝ))⁻¹ := by
    have := D.le_rpow_w_one h3 h9
    rw [hdouble] at this
    linarith
  have hupprev : D.w 0 ^ ((m : ℝ))⁻¹ < mlZero m 2 - (8 * Real.sin (Real.pi / m))⁻¹ := by
    have h := abs_lt.mp (D.abs_rpow_w_zero_sub_lt h3 h9)
    rw [hdouble] at h
    have hsucc : mlZero m 2 = mlZero m 1 + Real.pi / Real.sin (Real.pi / m) := mlZero_succ m 1
    have hgap : 3 * (8 * Real.sin (Real.pi / m))⁻¹ < Real.pi / Real.sin (Real.pi / m) := by
      rw [lt_div_iff₀ hσ]
      have := rho_mul_sin (m := m) (by omega)
      nlinarith
    rw [hsucc]
    linarith [h.2]
  exact D.align_base h3 hρ hS₀ hsp hρ' (critgap_small h3 h9) le_rfl le_rfl hlowprev hupprev

/-- **The index alignment for `3 ≤ m ≤ 9`.**  From `k_0 = 1` on, with the same radius
`ρ_m = 1/(8\sin(π/m))` that `AlignDischarge` uses above `m = 10`. -/
theorem align_small (D : MLSpectrumData m) (h3 : 3 ≤ m) (h9 : m ≤ 9) :
    ∀ j, 1 ≤ j → |D.w j ^ ((m : ℝ))⁻¹ - mlZero m (j + 1)| < (8 * Real.sin (Real.pi / m))⁻¹ := by
  have hσ := sin_pi_div_pos (m := m) (by omega)
  have hρ : (0 : ℝ) < (8 * Real.sin (Real.pi / m))⁻¹ := rho_pos (by omega)
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hrs := rho_mul_sin (m := m) (by omega)
  have hρ1 : (8 * Real.sin (Real.pi / m))⁻¹ < Real.pi / Real.sin (Real.pi / m) := by
    rw [lt_div_iff₀ hσ]; nlinarith
  have hρ2 : 2 * (8 * Real.sin (Real.pi / m))⁻¹ * Real.sin (Real.pi / m) < 1 := by
    rw [mul_assoc, hrs]; norm_num
  have hρ' : (8 * Real.sin (Real.pi / m))⁻¹ * Real.sin (Real.pi / m) ≤ Real.pi / 2 := by
    rw [hrs]; linarith
  have hsp : 2 * (8 * Real.sin (Real.pi / m))⁻¹ < Real.pi / Real.sin (Real.pi / m) := by
    rw [lt_div_iff₀ hσ]; nlinarith
  exact D.align_from h3 hρ hρ1 hρ2 hρ' hsp (side_small h3 h9) (critgap_small h3 h9)
    (critcirc_small h3 h9) (D.align_base_one h3 h9)

/-- **The index alignment for every `m ≥ 3`**, the two routes joined at `m = 10`: the Hadamard-gap
count above, the first Rouché disc below. -/
theorem align_holds_of_three_le (D : MLSpectrumData m) (hm : 3 ≤ m) :
    ∀ᶠ j : ℕ in atTop,
      |D.w j ^ ((m : ℝ))⁻¹ - mlZero m (j + 1)| < (8 * Real.sin (Real.pi / m))⁻¹ := by
  rcases Nat.lt_or_ge m 10 with h10 | h10
  · exact eventually_atTop.mpr ⟨1, D.align_small hm (by omega)⟩
  · exact D.align_holds h10

/-! ## `eq:ML-zero-asymptotic` at the sharp radius -/

/-- **`eq:ML-zero-asymptotic`.**  For all large `j` the `j`-th zero satisfies
`|w_j^{1/m} - s_{j+1}| < mlRadius m (j+1)`, which is the theorem's `O_m(e^{-ϰ_ms_j})`.

The `j+1` is the paper's own indexing, not a correction to it: `eq:ML-zero-asymptotic` runs from
`j = 1`, the index `j = 0` carrying no zero, while a Lean enumeration starts at `0`.

The alignment at the *fixed* radius is no longer assumed either: `align_holds_of_three_le`
supplies it at `ρ_m = 1/(8\sin(π/m))`.  `exists_Phi_zero_radius` places *a* zero within
`mlRadius m (j+1)`, `exists_Phi_zero_unique` says the fixed disc holds only one, and the two
zeros are therefore the same one. -/
theorem zero_asymptotic (D : MLSpectrumData m) (hm : 3 ≤ m) :
    ∀ᶠ j : ℕ in atTop, |D.w j ^ ((m : ℝ)⁻¹) - mlZero m (j + 1)| < mlRadius m (j + 1) := by
  have hσ := sin_pi_div_pos (m := m) (by omega)
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hrs := rho_mul_sin (m := m) (by omega)
  set ρ : ℝ := (8 * Real.sin (Real.pi / m))⁻¹ with hρdef
  have hρpos : 0 < ρ := rho_pos (by omega)
  have hρlt : ρ < Real.pi / Real.sin (Real.pi / m) := by
    rw [lt_div_iff₀ hσ]; nlinarith
  have hρsin : 2 * ρ * Real.sin (Real.pi / m) < 1 := by
    rw [mul_assoc, hrs]; norm_num
  have halignD := D.align_holds_of_three_le hm
  have hshift : Tendsto (fun j : ℕ => j + 1) atTop atTop := tendsto_add_atTop_nat 1
  have hbig : Tendsto (fun j : ℕ => mlZero m j) atTop atTop := tendsto_mlZero (by omega)
  have h1 : ∀ᶠ j : ℕ in atTop, ρ ≤ mlZero m j :=
    hbig.eventually (eventually_ge_atTop ρ)
  have h2 : ∀ᶠ j : ℕ in atTop, mlCircleThreshold m ρ < mlZero m j - ρ := by
    filter_upwards [hbig.eventually
      (eventually_gt_atTop (mlCircleThreshold m ρ + ρ))] with j hj
    linarith
  have h3 : ∀ᶠ j : ℕ in atTop, mlThreshold m ρ < mlZero m j - ρ := by
    filter_upwards [hbig.eventually
      (eventually_gt_atTop (mlThreshold m ρ + ρ))] with j hj
    linarith
  have h4 : ∀ᶠ j : ℕ in atTop, mlRadius m j ≤ ρ :=
    (tendsto_mlRadius hm).eventually (eventually_le_nhds hρpos)
  filter_upwards [halignD, hshift.eventually h1, hshift.eventually h2, hshift.eventually h3,
    hshift.eventually h4, hshift.eventually (eventually_exists_Phi_zero_radius hm)]
    with j halign hle hcirc hthr hrad hsharp
  set s : ℝ := D.w j ^ ((m : ℝ)⁻¹) with hsdef
  have hsm : ((s : ℝ) : ℂ) ^ m = ((D.w j : ℝ) : ℂ) := by
    have hpow : s ^ m = D.w j := by
      rw [hsdef]
      exact Real.rpow_inv_natCast_pow (D.pos j).le (by omega)
    rw [← Complex.ofReal_pow, hpow]
  have hsPhi : Phi m (((s : ℝ) : ℂ) ^ m) = 0 := by rw [hsm]; exact D.Phi_eq_zero j
  obtain ⟨s₀, habs₀, hpos₀, hzero₀, huniq⟩ :=
    exists_Phi_zero_unique hm (j + 1) hρpos hρlt hρsin hle hcirc hthr
  obtain ⟨s₁, habs₁, hpos₁, hzero₁⟩ := hsharp
  have hmem : ∀ t : ℝ, |t - mlZero m (j + 1)| < ρ →
      ((t : ℝ) : ℂ) ∈ ball ((mlZero m (j + 1) : ℝ) : ℂ) ρ := by
    intro t ht
    rw [mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    exact ht
  have hs_eq : ((s : ℝ) : ℂ) = ((s₀ : ℝ) : ℂ) := huniq _ (hmem s halign) hsPhi
  have hs₁_eq : ((s₁ : ℝ) : ℂ) = ((s₀ : ℝ) : ℂ) :=
    huniq _ (hmem s₁ (lt_of_lt_of_le habs₁ hrad)) hzero₁
  have hss : s = s₁ := by
    have hcast := hs_eq.trans hs₁_eq.symm
    exact_mod_cast hcast
  rw [hss]
  exact habs₁

end MLSpectrumData

end NewtonBoundary
