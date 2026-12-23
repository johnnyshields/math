/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johnny Shields
-/
import NewtonBoundary.IndexAlign

/-!
# The alignment criteria, discharged

`IndexAlign.align_of` proves the index alignment of `thm:ML-spectrum` over three inequalities
in `m` that the caller supplies: `hside`, `hcritgap`, `hcritcirc`.  This module discharges all
three, so `MLSpectrumData.align_holds` carries no numeric hypothesis at all.

The radius is
\[
  \rho_m = \frac{1}{8\sin(\pi/m)}, \qquad\text{so}\qquad 2\rho_m\sin(\pi/m) = \tfrac14 ,
\]
exactly the cap `DiscPlacement` is stated at, and the starting index is
`k_0 = \lfloor m/5\rfloor - 1`, exactly the largest `InteriorCount` allows.  Nothing moves.

Two facts do the work.  The first is that `\sin(π/m)` cancels out of the geometric exponent at
a two-term zero:
\[
  \frac{4\sin(2\pi/m)}{m}\,s_k = \frac{8\pi\cos(\pi/m)}{m}\Bigl(k + \tfrac12 - \tfrac1m\Bigr),
\]
so both criteria are inequalities in `(k + 1/2 - 1/m)/m` alone, with no transcendental left but
`\cos(\pi/m) \ge 19/20`.

The second is that `k_0 = \lfloor m/5\rfloor - 1` satisfies **both** `1 ≤ k_0` and
`5k_0 \ge m - 9`, and a convex combination of the two beats either.  Weight `1/2` gives
`k_0 + 1/2 - 1/m \ge m/10`, weight `4/5` gives `k_0 + 3/2 - 1/m \ge (4m+4)/25`; each clears its
criterion by a fixed factor.  The floor bound alone does not: `k_0 + 1/2 - 1/m \ge (m-7)/5`
leaves the gap exponent below what it needs at `m = 10, 11, 12` and 2% above it at `m = 13`,
which no crude `\exp` bound survives.  `scripts/check_ml_align_discharge.py` measures both.

## Main results

* `index_gap_ge`, `index_circ_ge` — the two convex-combination bounds.
* `rate_mul_mlZero` — the `\sin(π/m)`-free form of the exponent.
* `side_of`, `critgap_of`, `critcirc_of` — the three hypotheses of `align_of`.
* `MLSpectrumData.align_holds` — the index alignment, for every `m ≥ 10`, unconditionally.
-/

open Filter

namespace NewtonBoundary

variable {m : ℕ}

/-! ## Elementary bounds at `π/m` -/

/-- `\cos(π/m) ≥ 19/20` for `m ≥ 10`, off the quadratic lower bound and `π < 3.15`. -/
theorem cos_pi_div_ge (hm : 10 ≤ m) : (19 : ℝ) / 20 ≤ Real.cos (Real.pi / m) := by
  have hm10 : (10 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hpu : Real.pi < 3.15 := Real.pi_lt_d2
  have hpi := Real.pi_pos
  have hle : Real.pi / m ≤ Real.pi / 10 := by
    apply div_le_div_of_nonneg_left hpi.le (by norm_num) hm10
  have hnn : 0 ≤ Real.pi / m := by positivity
  have hsq : (Real.pi / m) ^ 2 ≤ (Real.pi / 10) ^ 2 := by
    apply pow_le_pow_left₀ hnn hle
  have h := Real.one_sub_sq_div_two_le_cos (x := Real.pi / m)
  nlinarith

/-- `2/m ≤ \sin(π/m)`, Jordan's inequality at the first index. -/
theorem two_div_le_sin (hm : 3 ≤ m) : (2 : ℝ) / m ≤ Real.sin (Real.pi / m) := by
  have h := two_mul_div_le_sin (m := m) (μ := 1) hm (by omega)
  simpa using h

/-- The doubling identity at `2π/m`. -/
theorem sin_two_pi_div_eq (m : ℕ) :
    Real.sin (2 * Real.pi / m) = 2 * Real.sin (Real.pi / m) * Real.cos (Real.pi / m) := by
  rw [mul_div_assoc, Real.sin_two_mul]

/-! ## The index bounds -/

/-- **Weight `1/2`.**  With `1 ≤ k` and `m ≤ 5k + 9` — both true of `k_0 = ⌊m/5⌋ - 1` — the
gap criterion's index factor is at least `m/10`. -/
theorem index_gap_ge (hm : 10 ≤ m) {k : ℕ} (hk : 1 ≤ k) (hlow : m ≤ 5 * k + 9) :
    (m : ℝ) / 10 ≤ (k : ℝ) + 1 / 2 - 1 / m := by
  have hnat : m ≤ 10 * k + 4 := by omega
  have h1 : (m : ℝ) ≤ 10 * (k : ℝ) + 4 := by exact_mod_cast hnat
  have hm10 : (10 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have h2 : 1 / (m : ℝ) ≤ 1 / 10 := by
    apply one_div_le_one_div_of_le (by norm_num) hm10
  linarith

/-- **Weight `4/5`.**  The circle criterion's index factor is at least `(4m+4)/25`. -/
theorem index_circ_ge (hm : 10 ≤ m) {k : ℕ} (hk : 1 ≤ k) (hlow : m ≤ 5 * k + 9) :
    (4 * (m : ℝ) + 4) / 25 ≤ (k : ℝ) + 3 / 2 - 1 / m := by
  have hnat : 4 * m ≤ 25 * k + 31 := by omega
  have h1 : 4 * (m : ℝ) ≤ 25 * (k : ℝ) + 31 := by exact_mod_cast hnat
  have hm10 : (10 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have h2 : 1 / (m : ℝ) ≤ 1 / 10 := by
    apply one_div_le_one_div_of_le (by norm_num) hm10
  linarith

/-! ## The exponent -/

/-- **`\sin(π/m)` cancels.**  The geometric exponent at `s_k` is `8π\cos(π/m)(k+1/2-1/m)/m`. -/
theorem rate_mul_mlZero (hm : 2 ≤ m) (k : ℕ) :
    4 * Real.sin (2 * Real.pi / m) * mlZero m k / m
      = 8 * Real.pi * Real.cos (Real.pi / m) / m * ((k : ℝ) + 1 / 2 - 1 / m) := by
  have hσ : Real.sin (Real.pi / m) ≠ 0 := (sin_pi_div_pos hm).ne'
  have hm0 : (m : ℝ) ≠ 0 := by
    have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  rw [sin_two_pi_div_eq, mlZero]
  field_simp
  ring

/-- The exponent at the radius: `4\sin(2π/m)ρ_m/m = \cos(π/m)/m`. -/
theorem rate_mul_rho (hm : 2 ≤ m) :
    4 * Real.sin (2 * Real.pi / m) * (8 * Real.sin (Real.pi / m))⁻¹ / m
      = Real.cos (Real.pi / m) / m := by
  have hσ : Real.sin (Real.pi / m) ≠ 0 := (sin_pi_div_pos hm).ne'
  have hm0 : (m : ℝ) ≠ 0 := by
    have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  rw [sin_two_pi_div_eq]
  field_simp
  ring

/-- **The gap exponent.**  `4\sin(2π/m)s_{k}/m ≥ 19π/25`, uniformly in `m ≥ 10`. -/
theorem rate_mlZero_ge (hm : 10 ≤ m) {k : ℕ} (hk : 1 ≤ k) (hlow : m ≤ 5 * k + 9) :
    19 * Real.pi / 25 ≤ 4 * Real.sin (2 * Real.pi / m) * mlZero m k / m := by
  have hm10 : (10 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hpi := Real.pi_pos
  have hcos := cos_pi_div_ge hm
  have hidx := index_gap_ge hm hk hlow
  rw [rate_mul_mlZero (by omega)]
  have hA : 8 * Real.pi * ((19 : ℝ) / 20) / m ≤ 8 * Real.pi * Real.cos (Real.pi / m) / m := by
    gcongr
  have hB : (0 : ℝ) ≤ 8 * Real.pi * ((19 : ℝ) / 20) / m := by positivity
  have hC : (0 : ℝ) ≤ (m : ℝ) / 10 := by positivity
  have := mul_le_mul hA hidx hC (le_trans hB hA)
  have heq : 8 * Real.pi * ((19 : ℝ) / 20) / m * ((m : ℝ) / 10) = 19 * Real.pi / 25 := by
    field_simp
    ring
  linarith [heq ▸ this]

/-- **The circle exponent.**  `4\sin(2π/m)(s_{k+1} - ρ_m)/m ≥ 152π/125`. -/
theorem rate_mlZero_succ_sub_ge (hm : 10 ≤ m) {k : ℕ} (hk : 1 ≤ k) (hlow : m ≤ 5 * k + 9) :
    152 * Real.pi / 125
      ≤ 4 * Real.sin (2 * Real.pi / m)
          * (mlZero m (k + 1) - (8 * Real.sin (Real.pi / m))⁻¹) / m := by
  have hm10 : (10 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hpi := Real.pi_pos
  have hcos := cos_pi_div_ge hm
  have hcos1 : Real.cos (Real.pi / m) ≤ 1 := Real.cos_le_one _
  have hidx := index_circ_ge hm hk hlow
  have hsplit : 4 * Real.sin (2 * Real.pi / m)
        * (mlZero m (k + 1) - (8 * Real.sin (Real.pi / m))⁻¹) / m
      = 4 * Real.sin (2 * Real.pi / m) * mlZero m (k + 1) / m
        - 4 * Real.sin (2 * Real.pi / m) * (8 * Real.sin (Real.pi / m))⁻¹ / m := by ring
  rw [hsplit, rate_mul_rho (by omega), rate_mul_mlZero (by omega)]
  have hcast : ((k + 1 : ℕ) : ℝ) + 1 / 2 - 1 / m = (k : ℝ) + 3 / 2 - 1 / m := by push_cast; ring
  rw [hcast]
  have hA : 8 * Real.pi * ((19 : ℝ) / 20) / m ≤ 8 * Real.pi * Real.cos (Real.pi / m) / m := by
    gcongr
  have hB : (0 : ℝ) ≤ 8 * Real.pi * ((19 : ℝ) / 20) / m := by positivity
  have hC : (0 : ℝ) ≤ (4 * (m : ℝ) + 4) / 25 := by positivity
  have hmul := mul_le_mul hA hidx hC (le_trans hB hA)
  have heq : 8 * Real.pi * ((19 : ℝ) / 20) / m * ((4 * (m : ℝ) + 4) / 25)
      = 152 * Real.pi / 125 + 152 * Real.pi / 125 / m := by
    field_simp
    ring
  rw [heq] at hmul
  have hm0 : (0 : ℝ) < (m : ℝ) := by linarith
  have hlast : Real.cos (Real.pi / m) / m ≤ 152 * Real.pi / 125 / m := by
    gcongr
    nlinarith [Real.pi_gt_three]
  linarith

/-! ## The transcendental constants -/

/-- `e^{-E} < c` from `1/c < e^E`. -/
theorem exp_neg_lt {E c : ℝ} (hc : 0 < c) (h : 1 / c < Real.exp E) : Real.exp (-E) < c := by
  have hE : 0 < Real.exp E := Real.exp_pos E
  rw [div_lt_iff₀ hc] at h
  rw [Real.exp_neg, inv_eq_one_div, div_lt_iff₀ hE]
  nlinarith

/-- `10 < e^{19π/25}`: from `e^2 > 7.389` and `e^x ≥ 1 + x` on the remaining `0.38`. -/
theorem exp_gap_gt : (10 : ℝ) < Real.exp (19 * Real.pi / 25) := by
  have he : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  have hsq : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
  have he2 : (7.389 : ℝ) < Real.exp 2 := by nlinarith [Real.exp_pos 1]
  have hx : (2.38 : ℝ) ≤ 19 * Real.pi / 25 := by nlinarith [Real.pi_gt_d2]
  have hsplit : Real.exp (19 * Real.pi / 25)
      = Real.exp 2 * Real.exp (19 * Real.pi / 25 - 2) := by
    rw [← Real.exp_add]; ring_nf
  have hlin : (1 : ℝ) + (19 * Real.pi / 25 - 2) ≤ Real.exp (19 * Real.pi / 25 - 2) := by
    linarith [Real.add_one_le_exp (19 * Real.pi / 25 - 2)]
  rw [hsplit]
  nlinarith [Real.exp_pos (19 * Real.pi / 25 - 2)]

/-- `20 < e^{152π/125}`: from `e^3 > 20.08` and `e^x ≥ 1 + x` on the remaining `0.8`. -/
theorem exp_circ_gt : (20 : ℝ) < Real.exp (152 * Real.pi / 125) := by
  have he : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  have hsq : Real.exp 3 = Real.exp 1 * Real.exp 1 * Real.exp 1 := by
    rw [← Real.exp_add, ← Real.exp_add]; norm_num
  have he3 : (20.08 : ℝ) < Real.exp 3 := by nlinarith [Real.exp_pos 1]
  have hx : (3.8 : ℝ) ≤ 152 * Real.pi / 125 := by nlinarith [Real.pi_gt_d2]
  have hsplit : Real.exp (152 * Real.pi / 125)
      = Real.exp 3 * Real.exp (152 * Real.pi / 125 - 3) := by
    rw [← Real.exp_add]; ring_nf
  have hlin : (1 : ℝ) + (152 * Real.pi / 125 - 3) ≤ Real.exp (152 * Real.pi / 125 - 3) := by
    linarith [Real.add_one_le_exp (152 * Real.pi / 125 - 3)]
  rw [hsplit]
  nlinarith [Real.exp_pos (152 * Real.pi / 125 - 3)]

/-- `e^{1/2} < 33/20`, since `(33/20)^2 = 2.7225` clears `e`. -/
theorem exp_half_lt : Real.exp (1 / 2 : ℝ) < 33 / 20 := by
  have he : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  have hsq : Real.exp (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) = Real.exp 1 := by
    rw [← Real.exp_add]; norm_num
  nlinarith [Real.exp_pos (1 / 2 : ℝ)]

/-! ## The radius -/

/-- The radius `ρ_m = 1/(8\sin(π/m))` is positive. -/
theorem rho_pos (hm : 2 ≤ m) : 0 < (8 * Real.sin (Real.pi / m))⁻¹ := by
  have := sin_pi_div_pos hm
  positivity

/-- `ρ_m\sin(π/m) = 1/8`: the radius is a fixed fraction of the spacing. -/
theorem rho_mul_sin (hm : 2 ≤ m) :
    (8 * Real.sin (Real.pi / m))⁻¹ * Real.sin (Real.pi / m) = 1 / 8 := by
  have h := (sin_pi_div_pos hm).ne'
  field_simp

/-- `ρ_m ≤ m/16`, off Jordan's inequality. -/
theorem rho_le (hm : 3 ≤ m) : (8 * Real.sin (Real.pi / m))⁻¹ ≤ (m : ℝ) / 16 := by
  have hσ := sin_pi_div_pos (m := m) (by omega)
  have hm3 : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hj := two_div_le_sin hm
  rw [inv_le_iff_one_le_mul₀ (by linarith)]
  rw [div_le_iff₀ (by linarith)] at hj
  nlinarith

/-! ## The three hypotheses of `align_of` -/

/-- **`hside`.**  The disc about `s_{k+1}` clears the origin by more than its own radius. -/
theorem side_of (hm : 10 ≤ m) {k : ℕ} (hk : 1 ≤ k) (hlow : m ≤ 5 * k + 9) :
    (8 * Real.sin (Real.pi / m))⁻¹
      ≤ (mlZero m (k + 1) - (8 * Real.sin (Real.pi / m))⁻¹) * Real.sin (Real.pi / m) := by
  have hσ := sin_pi_div_pos (m := m) (by omega)
  have hm10 : (10 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hidx := index_circ_ge hm hk hlow
  have hzero : mlZero m (k + 1) * Real.sin (Real.pi / m)
      = Real.pi * ((k : ℝ) + 3 / 2 - 1 / m) := by
    rw [mlZero]
    push_cast
    field_simp
    ring
  have hsub : (mlZero m (k + 1) - (8 * Real.sin (Real.pi / m))⁻¹) * Real.sin (Real.pi / m)
      = mlZero m (k + 1) * Real.sin (Real.pi / m) - 1 / 8 := by
    rw [sub_mul, rho_mul_sin (by omega)]
  rw [hsub, hzero]
  have hlow' : Real.pi * ((4 * (m : ℝ) + 4) / 25) ≤ Real.pi * ((k : ℝ) + 3 / 2 - 1 / m) := by
    apply mul_le_mul_of_nonneg_left hidx (by linarith)
  have hrho := rho_le (m := m) (by omega)
  nlinarith

/-- **`hcritgap`.**  The remainder is below the dominant pair's clearance on the real axis
past `s_k + ρ_m`. -/
theorem critgap_of (hm : 10 ≤ m) {k : ℕ} (hk : 1 ≤ k) (hlow : m ≤ 5 * k + 9) :
    mlGeom m (mlZero m k + (8 * Real.sin (Real.pi / m))⁻¹)
        / (1 - mlGeom m (mlZero m k + (8 * Real.sin (Real.pi / m))⁻¹))
      < Real.sin ((8 * Real.sin (Real.pi / m))⁻¹ * Real.sin (Real.pi / m)) := by
  have hσ := sin_pi_div_pos (m := m) (by omega)
  have hm10 : (10 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hρ0 : (0 : ℝ) < (8 * Real.sin (Real.pi / m))⁻¹ := rho_pos (by omega)
  have hsin2 : 0 < Real.sin (2 * Real.pi / m) := by
    rw [sin_two_pi_div_eq]
    have := cos_pi_div_ge hm
    nlinarith
  have hexp : 19 * Real.pi / 25
      ≤ 4 * Real.sin (2 * Real.pi / m) * (mlZero m k + (8 * Real.sin (Real.pi / m))⁻¹) / m := by
    have h1 := rate_mlZero_ge hm hk hlow
    have h2 : 4 * Real.sin (2 * Real.pi / m) * (mlZero m k + (8 * Real.sin (Real.pi / m))⁻¹) / m
        = 4 * Real.sin (2 * Real.pi / m) * mlZero m k / m
          + 4 * Real.sin (2 * Real.pi / m) * (8 * Real.sin (Real.pi / m))⁻¹ / m := by ring
    have h3 : (0 : ℝ) ≤ 4 * Real.sin (2 * Real.pi / m) * (8 * Real.sin (Real.pi / m))⁻¹ / m := by
      positivity
    rw [h2]; linarith
  have hu : mlGeom m (mlZero m k + (8 * Real.sin (Real.pi / m))⁻¹) < 1 / 10 := by
    rw [mlGeom]
    refine exp_neg_lt (by norm_num) ?_
    have h1 := Real.exp_le_exp.mpr hexp
    have h2 := exp_gap_gt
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

/-- **`hcritcirc`.**  The same on the Rouché circle about `s_{k+1}`, where the summed bound
carries a factor `e^{2ρ\sin(2π/m)} = e^{\cos(π/m)/2}`. -/
theorem critcirc_of (hm : 10 ≤ m) {k : ℕ} (hk : 1 ≤ k) (hlow : m ≤ 5 * k + 9) :
    2 * Real.exp (2 * (8 * Real.sin (Real.pi / m))⁻¹ * Real.sin (2 * Real.pi / m))
        * (mlGeom m (mlZero m (k + 1) - (8 * Real.sin (Real.pi / m))⁻¹)
            / (1 - mlGeom m (mlZero m (k + 1) - (8 * Real.sin (Real.pi / m))⁻¹)))
      < 2 * (8 * Real.sin (Real.pi / m))⁻¹ * Real.sin (Real.pi / m)
          * (1 - 2 * (8 * Real.sin (Real.pi / m))⁻¹ * Real.sin (Real.pi / m)) := by
  have hσ := sin_pi_div_pos (m := m) (by omega)
  have hm10 : (10 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hcos1 : Real.cos (Real.pi / m) ≤ 1 := Real.cos_le_one _
  -- the right-hand side is `(1/4)(3/4) = 3/16`
  have hrhs : 2 * (8 * Real.sin (Real.pi / m))⁻¹ * Real.sin (Real.pi / m)
      * (1 - 2 * (8 * Real.sin (Real.pi / m))⁻¹ * Real.sin (Real.pi / m)) = 3 / 16 := by
    have h := rho_mul_sin (m := m) (by omega)
    have h2 : 2 * (8 * Real.sin (Real.pi / m))⁻¹ * Real.sin (Real.pi / m) = 1 / 4 := by
      rw [mul_assoc, h]; ring
    rw [h2]; norm_num
  -- the exponential factor
  have hfac : 2 * (8 * Real.sin (Real.pi / m))⁻¹ * Real.sin (2 * Real.pi / m)
      = Real.cos (Real.pi / m) / 2 := by
    rw [sin_two_pi_div_eq]
    field_simp
    ring
  have hexpfac : Real.exp (2 * (8 * Real.sin (Real.pi / m))⁻¹ * Real.sin (2 * Real.pi / m))
      < 33 / 20 := by
    rw [hfac]
    refine lt_of_le_of_lt (Real.exp_le_exp.mpr ?_) exp_half_lt
    linarith
  -- the geometric factor
  have hexp := rate_mlZero_succ_sub_ge hm hk hlow
  have hu : mlGeom m (mlZero m (k + 1) - (8 * Real.sin (Real.pi / m))⁻¹) < 1 / 20 := by
    rw [mlGeom]
    refine exp_neg_lt (by norm_num) ?_
    have h1 := Real.exp_le_exp.mpr hexp
    have h2 := exp_circ_gt
    rw [show (1 : ℝ) / (1 / 20) = 20 by norm_num]
    linarith
  have hupos : 0 < mlGeom m (mlZero m (k + 1) - (8 * Real.sin (Real.pi / m))⁻¹) := mlGeom_pos _ _
  have hmono := div_one_sub_mono hu.le (by norm_num : (1 : ℝ) / 20 < 1)
  have hval : (1 : ℝ) / 20 / (1 - 1 / 20) = 1 / 19 := by norm_num
  rw [hval] at hmono
  have hquot0 : 0 ≤ mlGeom m (mlZero m (k + 1) - (8 * Real.sin (Real.pi / m))⁻¹)
      / (1 - mlGeom m (mlZero m (k + 1) - (8 * Real.sin (Real.pi / m))⁻¹)) := by
    apply div_nonneg hupos.le
    linarith
  rw [hrhs]
  have hepos : 0 < Real.exp (2 * (8 * Real.sin (Real.pi / m))⁻¹ * Real.sin (2 * Real.pi / m)) :=
    Real.exp_pos _
  nlinarith

/-! ## The alignment, unconditionally -/

namespace MLSpectrumData

/-- **The index alignment at an admissible starting index.**  Every hypothesis of `align_of`
is discharged at `ρ_m = 1/(8\sin(π/m))`. -/
theorem align_discharge (D : MLSpectrumData m) (hm : 10 ≤ m) {k₀ : ℕ}
    (hk₀ : 1 ≤ k₀) (hup : 5 * (k₀ + 1) ≤ m) (hlow : m ≤ 5 * k₀ + 9) :
    ∀ j, k₀ ≤ j →
      |D.w j ^ ((m : ℝ))⁻¹ - mlZero m (j + 1)| < (8 * Real.sin (Real.pi / m))⁻¹ := by
  have hρc : 2 * (8 * Real.sin (Real.pi / m))⁻¹ * Real.sin (Real.pi / m) ≤ 1 / 4 := by
    have h := rho_mul_sin (m := m) (by omega)
    rw [mul_assoc, h]
    norm_num
  exact D.align_of hm hk₀ hup (rho_pos (by omega)) hρc (side_of hm hk₀ hlow)
    (critgap_of hm hk₀ hlow) (critcirc_of hm hk₀ hlow)

/-- **The index alignment of `thm:ML-spectrum`, with no numeric hypothesis.**  For every
`m ≥ 10`, eventually the `j`-th zero of `Φ_m` has `m`-th root within `1/(8\sin(π/m))` of the
`(j+1)`-st two-term zero — which is the form the `align` field carries. -/
theorem align_holds (D : MLSpectrumData m) (hm : 10 ≤ m) :
    ∀ᶠ j : ℕ in atTop,
      |D.w j ^ ((m : ℝ))⁻¹ - mlZero m (j + 1)| < (8 * Real.sin (Real.pi / m))⁻¹ := by
  refine eventually_atTop.mpr ⟨m / 5 - 1, D.align_discharge hm ?_ ?_ ?_⟩ <;> omega

end MLSpectrumData

end NewtonBoundary
