/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johnny Shields
-/
import NewtonBoundary.MittagLefflerAsymptotic

/-!
# The subdominant sum, summed rather than counted

`norm_mlSub_le` bounds the `m-2` subdominant terms of `eq:root-unity-ML` by `m-2` copies of the
largest, giving `(m-2)e^{-ϰ_ms}` against the dominant scale.  That factor of `m-2` is what pushes
the Rouché comparison out to `s ≳ m^2\log m`, since `ϰ_m ≍ m^{-2}`.

The terms do not all have the largest size.  Writing `μ = \min(ν, m-1-ν)`, the `ν`-th exponent is

\[
  \cos\tfrac\pi m - \cos a_\nu \;=\; 2\sin\tfrac{(\mu+1)\pi}{m}\sin\tfrac{\mu\pi}{m}
  \;\ge\; \frac{4\sin(2\pi/m)}{m}\,\mu ,
\]

by `sin((μ+1)π/m) ≥ sin(2π/m)` and Jordan's `sin(μπ/m) ≥ 2μ/m`.  So the terms decay
geometrically in `μ` with ratio `mlGeom m s`, and the sum is `2u/(1-u)` rather than `m-2` — a
bound with no `m` in front of it, and the `\log m` disappears from the threshold with it.

The reflection `ν ↦ m-1-ν` is a bijection of the index range, which is what turns the sum over
`μ` into twice a geometric series without any case split on the parity of `m`.

## Main results

* `cos_sub_cos_ge` — the exponent, bounded below linearly in `μ`.
* `norm_mlSub_le_geom` — the summed bound `2u/(1-u)` on the dominant scale.
-/

open Finset

namespace NewtonBoundary

variable {m : ℕ}

/-- The geometric ratio the subdominant terms decay by, in the pair index. -/
noncomputable def mlGeom (m : ℕ) (s : ℝ) : ℝ :=
  Real.exp (-(4 * Real.sin (2 * Real.pi / m) * s / m))

theorem mlGeom_pos (m : ℕ) (s : ℝ) : 0 < mlGeom m s := Real.exp_pos _

theorem mlGeom_lt_one (hm : 3 ≤ m) {s : ℝ} (hs : 0 < s) : mlGeom m s < 1 := by
  have hm2 : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have hpi := Real.pi_pos
  have hsin : 0 < Real.sin (2 * Real.pi / m) := by
    refine Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_
    rw [div_lt_iff₀ (by linarith)]
    nlinarith
  rw [mlGeom, Real.exp_lt_one_iff]
  have : 0 < 4 * Real.sin (2 * Real.pi / m) * s / m := by positivity
  linarith

/-- The exponent, factored: `\cos(π/m) - \cos a_ν = 2\sin((ν+1)π/m)\sin(νπ/m)`. -/
theorem cos_sub_cos_eq (m ν : ℕ) :
    Real.cos (Real.pi / m) - Real.cos (mlAngle m ν)
      = 2 * Real.sin (((ν : ℝ) + 1) * (Real.pi / m)) * Real.sin ((ν : ℝ) * (Real.pi / m)) := by
  have hφ : mlAngle m ν = (2 * (ν : ℝ) + 1) * (Real.pi / m) := by rw [mlAngle]; ring
  rw [hφ, Real.cos_sub_cos]
  have e1 : (Real.pi / m + (2 * (ν : ℝ) + 1) * (Real.pi / m)) / 2
      = ((ν : ℝ) + 1) * (Real.pi / m) := by ring
  have e2 : (Real.pi / m - (2 * (ν : ℝ) + 1) * (Real.pi / m)) / 2
      = -((ν : ℝ) * (Real.pi / m)) := by ring
  rw [e1, e2, Real.sin_neg]
  ring

/-- `\sin(2π/m) ≤ \sin((μ+1)π/m)` on the range the pair index runs over. -/
theorem sin_two_le_sin_succ (hm : 3 ≤ m) {μ : ℕ} (h1 : 1 ≤ μ) (h2 : 2 * μ ≤ m - 1) :
    Real.sin (2 * (Real.pi / m)) ≤ Real.sin (((μ : ℝ) + 1) * (Real.pi / m)) := by
  have hm3 : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have hpi := Real.pi_pos
  set c : ℝ := Real.pi / m with hc
  have hcpos : 0 < c := by positivity
  have hmc : (m : ℝ) * c = Real.pi := by rw [hc]; field_simp
  have hμ1 : (1 : ℝ) ≤ (μ : ℝ) := by exact_mod_cast h1
  have hμ2 : 2 * (μ : ℝ) ≤ (m : ℝ) - 1 := by
    have hle : (2 * μ : ℕ) ≤ m - 1 := h2
    have hcast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
      push_cast [Nat.cast_sub (by omega : 1 ≤ m)]; ring
    have := (Nat.cast_le (α := ℝ)).mpr hle
    rwa [hcast, Nat.cast_mul, Nat.cast_ofNat] at this
  rcases eq_or_lt_of_le hμ1 with heq | hlt
  · rw [show ((μ : ℝ) + 1) * c = 2 * c by rw [← heq]; ring]
  · have hμ2' : (2 : ℝ) ≤ (μ : ℝ) := by
      have : (2 : ℕ) ≤ μ := by exact_mod_cast hlt
      exact_mod_cast this
    have hm5 : (5 : ℝ) ≤ (m : ℝ) := by linarith
    have hlow : 2 * c ≤ ((μ : ℝ) + 1) * c := by nlinarith
    have hhigh : ((μ : ℝ) + 1) * c ≤ Real.pi - 2 * c := by nlinarith
    rcases le_or_gt (((μ : ℝ) + 1) * c) (Real.pi / 2) with hcase | hcase
    · exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) hcase hlow
    · rw [← Real.sin_pi_sub (((μ : ℝ) + 1) * c)]
      exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)

/-- Jordan's inequality in the form the pair index needs: `2μ/m ≤ \sin(μπ/m)`. -/
theorem two_mul_div_le_sin (hm : 3 ≤ m) {μ : ℕ} (h2 : 2 * μ ≤ m - 1) :
    2 * (μ : ℝ) / m ≤ Real.sin ((μ : ℝ) * (Real.pi / m)) := by
  have hm3 : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have hpi := Real.pi_pos
  set c : ℝ := Real.pi / m with hc
  have hcpos : 0 < c := by positivity
  have hmc : (m : ℝ) * c = Real.pi := by rw [hc]; field_simp
  have hμ0 : (0 : ℝ) ≤ (μ : ℝ) := Nat.cast_nonneg μ
  have hμ2 : 2 * (μ : ℝ) ≤ (m : ℝ) - 1 := by
    have hle : (2 * μ : ℕ) ≤ m - 1 := h2
    have hcast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
      push_cast [Nat.cast_sub (by omega : 1 ≤ m)]; ring
    have := (Nat.cast_le (α := ℝ)).mpr hle
    rwa [hcast, Nat.cast_mul, Nat.cast_ofNat] at this
  have hle : (μ : ℝ) * c ≤ Real.pi / 2 := by
    have hstep : ((m : ℝ) / 2) * c = Real.pi / 2 := by rw [← hmc]; ring
    calc (μ : ℝ) * c ≤ ((m : ℝ) / 2) * c := by nlinarith
      _ = Real.pi / 2 := hstep
  have hjor := Real.mul_le_sin (x := (μ : ℝ) * c) (by positivity) hle
  have heq : 2 / Real.pi * ((μ : ℝ) * c) = 2 * (μ : ℝ) / m := by
    rw [hc]; field_simp
  rwa [heq] at hjor

/-- **The exponent, bounded below linearly in the pair index.**  `cos(π/m) - cos a_ν` factors as
`2\sin((ν+1)π/m)\sin(νπ/m)`; the first factor is at least `\sin(2π/m)` and the second at least
`2ν/m` by Jordan's inequality. -/
theorem cos_sub_cos_ge (hm : 3 ≤ m) {ν : ℕ} (h1 : 1 ≤ ν) (h2 : 2 * ν ≤ m - 1) :
    4 * Real.sin (2 * Real.pi / m) * ν / m
      ≤ Real.cos (Real.pi / m) - Real.cos (mlAngle m ν) := by
  have hm3 : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by linarith
  have hpi := Real.pi_pos
  set c : ℝ := Real.pi / m with hc
  have hcpos : 0 < c := by positivity
  have hmc : (m : ℝ) * c = Real.pi := by rw [hc]; field_simp
  have hν1 : (1 : ℝ) ≤ (ν : ℝ) := by exact_mod_cast h1
  have hν2 : 2 * (ν : ℝ) ≤ (m : ℝ) - 1 := by
    have : (2 * ν : ℕ) ≤ m - 1 := h2
    have hcast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
      push_cast [Nat.cast_sub (by omega : 1 ≤ m)]; ring
    have := (Nat.cast_le (α := ℝ)).mpr this
    rwa [hcast, Nat.cast_mul, Nat.cast_ofNat] at this
  have hφ : mlAngle m ν = (2 * (ν : ℝ) + 1) * c := by rw [mlAngle, hc]; ring
  -- the product formula
  have hprod : Real.cos c - Real.cos ((2 * (ν : ℝ) + 1) * c)
      = 2 * Real.sin (((ν : ℝ) + 1) * c) * Real.sin ((ν : ℝ) * c) := by
    rw [Real.cos_sub_cos]
    have e1 : (c + (2 * (ν : ℝ) + 1) * c) / 2 = ((ν : ℝ) + 1) * c := by ring
    have e2 : (c - (2 * (ν : ℝ) + 1) * c) / 2 = -((ν : ℝ) * c) := by ring
    rw [e1, e2, Real.sin_neg]
    ring
  -- Jordan for the second factor
  have hJ : 2 * (ν : ℝ) / m ≤ Real.sin ((ν : ℝ) * c) := by
    have hle : (ν : ℝ) * c ≤ Real.pi / 2 := by
      have hstep : ((m : ℝ) / 2) * c = Real.pi / 2 := by rw [← hmc]; ring
      calc (ν : ℝ) * c ≤ ((m : ℝ) / 2) * c := by nlinarith
        _ = Real.pi / 2 := hstep
    have hjor := Real.mul_le_sin (x := (ν : ℝ) * c) (by positivity) hle
    have heq : 2 / Real.pi * ((ν : ℝ) * c) = 2 * (ν : ℝ) / m := by
      rw [hc]; field_simp
    rwa [heq] at hjor
  -- the first factor, against `sin 2c`
  have hS : Real.sin (2 * c) ≤ Real.sin (((ν : ℝ) + 1) * c) := by
    rcases eq_or_lt_of_le hν1 with heq | hlt
    · rw [show ((ν : ℝ) + 1) * c = 2 * c by rw [← heq]; ring]
    · -- `ν ≥ 2` forces `m ≥ 5`, and then `2c ≤ (ν+1)c ≤ π - 2c`
      have hν2' : (2 : ℝ) ≤ (ν : ℝ) := by
        have : (2 : ℕ) ≤ ν := by exact_mod_cast hlt
        exact_mod_cast this
      have hm5 : (5 : ℝ) ≤ (m : ℝ) := by linarith
      have hlow : 2 * c ≤ ((ν : ℝ) + 1) * c := by nlinarith
      have hhigh : ((ν : ℝ) + 1) * c ≤ Real.pi - 2 * c := by nlinarith
      rcases le_or_gt (((ν : ℝ) + 1) * c) (Real.pi / 2) with hcase | hcase
      · exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) hcase hlow
      · rw [← Real.sin_pi_sub (((ν : ℝ) + 1) * c)]
        exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
  have hSpos : 0 ≤ Real.sin (2 * c) := by
    refine Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) ?_
    nlinarith
  have h2c : Real.sin (2 * Real.pi / m) = Real.sin (2 * c) := by rw [hc]; ring_nf
  rw [hφ, hprod, h2c]
  have hJ0 : (0 : ℝ) ≤ 2 * (ν : ℝ) / m := by positivity
  calc 4 * Real.sin (2 * c) * (ν : ℝ) / m
      = 2 * Real.sin (2 * c) * (2 * (ν : ℝ) / m) := by ring
    _ ≤ 2 * Real.sin (((ν : ℝ) + 1) * c) * (2 * (ν : ℝ) / m) := by
        have : 0 ≤ 2 * (2 * (ν : ℝ) / m) := by positivity
        nlinarith
    _ ≤ 2 * Real.sin (((ν : ℝ) + 1) * c) * Real.sin ((ν : ℝ) * c) := by
        have hpos : 0 ≤ 2 * Real.sin (((ν : ℝ) + 1) * c) := by linarith
        nlinarith

/-- The reflection `ν ↦ m-1-ν` fixes the exponent. -/
theorem cos_mlAngle_reflect (hm : 1 ≤ m) {ν : ℕ} (hν : ν < m) :
    Real.cos (mlAngle m (m - 1 - ν)) = Real.cos (mlAngle m ν) := by
  rw [mlAngle_reflect hm hν, Real.cos_two_pi_sub]

/-- **The per-term bound.**  Each subdominant term is at most `u^ν + u^{m-1-ν}` times the
dominant scale, `u` being `mlGeom m s`; the exponent is governed by the smaller of the two
indices, and the reflection carries the other one. -/
theorem exp_cos_mlAngle_le (hm : 3 ≤ m) {ν : ℕ} (h1 : 1 ≤ ν) (h2 : ν ≤ m - 2) {s : ℝ}
    (hs : 0 ≤ s) :
    Real.exp (s * Real.cos (mlAngle m ν))
      ≤ (mlGeom m s ^ ν + mlGeom m s ^ (m - 1 - ν))
          * Real.exp (s * Real.cos (Real.pi / m)) := by
  have hm0 : (0 : ℝ) < m := by positivity
  -- the smaller index of the reflected pair
  have key : ∀ μ : ℕ, 1 ≤ μ → 2 * μ ≤ m - 1 →
      Real.cos (mlAngle m μ) = Real.cos (mlAngle m ν) →
      Real.exp (s * Real.cos (mlAngle m ν))
        ≤ mlGeom m s ^ μ * Real.exp (s * Real.cos (Real.pi / m)) := by
    intro μ hμ1 hμ2 hcos
    have hb := cos_sub_cos_ge hm hμ1 hμ2
    have hstep : s * Real.cos (mlAngle m ν)
        ≤ -(4 * Real.sin (2 * Real.pi / m) * s / m) * μ + s * Real.cos (Real.pi / m) := by
      rw [← hcos]
      have : s * (4 * Real.sin (2 * Real.pi / m) * (μ : ℝ) / m)
          ≤ s * (Real.cos (Real.pi / m) - Real.cos (mlAngle m μ)) := by
        exact mul_le_mul_of_nonneg_left hb hs
      have hrw : -(4 * Real.sin (2 * Real.pi / m) * s / m) * (μ : ℝ)
          = -(s * (4 * Real.sin (2 * Real.pi / m) * (μ : ℝ) / m)) := by ring
      rw [hrw]
      linarith [this]
    calc Real.exp (s * Real.cos (mlAngle m ν))
        ≤ Real.exp (-(4 * Real.sin (2 * Real.pi / m) * s / m) * μ
            + s * Real.cos (Real.pi / m)) := Real.exp_le_exp.mpr hstep
      _ = mlGeom m s ^ μ * Real.exp (s * Real.cos (Real.pi / m)) := by
          rw [Real.exp_add, mlGeom, ← Real.exp_nat_mul]
          ring_nf
  have hg0 : (0 : ℝ) ≤ mlGeom m s ^ ν := pow_nonneg (mlGeom_pos m s).le ν
  have hg1 : (0 : ℝ) ≤ mlGeom m s ^ (m - 1 - ν) := pow_nonneg (mlGeom_pos m s).le _
  have hE : (0 : ℝ) < Real.exp (s * Real.cos (Real.pi / m)) := Real.exp_pos _
  rcases le_or_gt (2 * ν) (m - 1) with hcase | hcase
  · refine le_trans (key ν h1 hcase rfl) ?_
    have : mlGeom m s ^ ν ≤ mlGeom m s ^ ν + mlGeom m s ^ (m - 1 - ν) := by linarith
    exact mul_le_mul_of_nonneg_right this hE.le
  · have hνm : ν < m := by omega
    have h1' : 1 ≤ m - 1 - ν := by omega
    have h2' : 2 * (m - 1 - ν) ≤ m - 1 := by omega
    refine le_trans (key (m - 1 - ν) h1' h2' (cos_mlAngle_reflect (by omega) hνm)) ?_
    have : mlGeom m s ^ (m - 1 - ν) ≤ mlGeom m s ^ ν + mlGeom m s ^ (m - 1 - ν) := by
      have := pow_nonneg (mlGeom_pos m s).le ν
      linarith
    exact mul_le_mul_of_nonneg_right this hE.le

/-- **The subdominant sum, summed.**  With the terms decaying geometrically in the pair index,
the whole remainder is `2u/(1-u)` on the dominant scale — no factor of `m`. -/
theorem norm_mlSub_le_geom (hm : 3 ≤ m) {s : ℝ} (hs : 0 < s) :
    ‖mlSub m ((s : ℝ) : ℂ)‖
      ≤ 2 * (mlGeom m s / (1 - mlGeom m s)) * Real.exp (s * Real.cos (Real.pi / m)) := by
  set u := mlGeom m s with hu
  have hupos : 0 < u := mlGeom_pos m s
  have hu1 : u < 1 := mlGeom_lt_one hm hs
  have hE : (0 : ℝ) < Real.exp (s * Real.cos (Real.pi / m)) := Real.exp_pos _
  -- termwise
  have hterm : ∀ ν ∈ Ico 1 (m - 1),
      ‖mlRoot m ν * Complex.exp (((s : ℝ) : ℂ) * mlRoot m ν)‖
        ≤ (u ^ ν + u ^ (m - 1 - ν)) * Real.exp (s * Real.cos (Real.pi / m)) := by
    intro ν hν
    rw [mem_Ico] at hν
    have hnorm : ‖mlRoot m ν * Complex.exp (((s : ℝ) : ℂ) * mlRoot m ν)‖
        = Real.exp (s * Real.cos (mlAngle m ν)) := by
      rw [norm_mul, norm_mlRoot, one_mul, Complex.norm_exp]
      congr 1
      simp [Complex.mul_re, mlRoot_re]
    rw [hnorm]
    exact exp_cos_mlAngle_le hm hν.1 (by omega) hs.le
  -- the reflection is a bijection of the index range
  have hrefl : ∑ ν ∈ Ico 1 (m - 1), u ^ (m - 1 - ν) = ∑ ν ∈ Ico 1 (m - 1), u ^ ν := by
    rw [Finset.sum_Ico_eq_sum_range, Finset.sum_Ico_eq_sum_range]
    have hn : m - 1 - 1 = m - 2 := by omega
    rw [hn]
    rw [← Finset.sum_range_reflect (fun i => u ^ (1 + i)) (m - 2)]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' : i < m - 2 := mem_range.mp hi
    congr 1
    omega
  have hgeo : ∑ ν ∈ Ico 1 (m - 1), u ^ ν ≤ u / (1 - u) := by
    rw [Finset.sum_Ico_eq_sum_range]
    have hstep : ∑ i ∈ range (m - 1 - 1), u ^ (1 + i) = u * ∑ i ∈ range (m - 1 - 1), u ^ i := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [hstep, div_eq_mul_inv]
    refine mul_le_mul_of_nonneg_left ?_ hupos.le
    rw [← tsum_geometric_of_lt_one hupos.le hu1]
    exact (summable_geometric_of_lt_one hupos.le hu1).sum_le_tsum _
      fun i _ => pow_nonneg hupos.le i
  calc ‖mlSub m ((s : ℝ) : ℂ)‖
      ≤ ∑ ν ∈ Ico 1 (m - 1), ‖mlRoot m ν * Complex.exp (((s : ℝ) : ℂ) * mlRoot m ν)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ ν ∈ Ico 1 (m - 1), (u ^ ν + u ^ (m - 1 - ν))
          * Real.exp (s * Real.cos (Real.pi / m)) := Finset.sum_le_sum hterm
    _ = (∑ ν ∈ Ico 1 (m - 1), u ^ ν + ∑ ν ∈ Ico 1 (m - 1), u ^ (m - 1 - ν))
          * Real.exp (s * Real.cos (Real.pi / m)) := by
        rw [← Finset.sum_add_distrib, Finset.sum_mul]
    _ = (2 * ∑ ν ∈ Ico 1 (m - 1), u ^ ν) * Real.exp (s * Real.cos (Real.pi / m)) := by
        rw [hrefl]; ring
    _ ≤ (2 * (u / (1 - u))) * Real.exp (s * Real.cos (Real.pi / m)) := by
        have : 2 * ∑ ν ∈ Ico 1 (m - 1), u ^ ν ≤ 2 * (u / (1 - u)) := by linarith
        exact mul_le_mul_of_nonneg_right this hE.le

/-! ### On a circle about a two-term zero

Rouché needs the same comparison on the circle `‖w‖ = ρ` about `s_j`, not just on the real axis.
Nothing changes structurally: the `ν`-th term is measured against the dominant one at the *same*
point, so the exponential scale cancels, and what is left is

`(S + Re w)(cos a_ν - cos a_0) - Im w (sin a_ν - sin a_0)
   ≤ -2 sin((μ+1)π/m)[(S-ρ) sin(μπ/m) - ρ]`,

because `|sin a_ν - sin a_0| = 2|cos((ν+1)π/m) sin(νπ/m)| ≤ 2 sin((μ+1)π/m)`.  The excursion off
the axis costs only the factor `e^{2ρ sin(2π/m)}`, which is `e^{2c cos(π/m)}` for
`c = 2ρ sin(π/m)` — bounded however large `ρ` is against `1/sin(π/m)`. -/

/-- `sin` is at least its value at the reflected endpoint, on `[x, π-x]`. -/
theorem sin_le_sin_of_le_of_le_pi_sub {x y : ℝ} (h1 : 0 ≤ x) (h2 : x ≤ y)
    (h3 : y ≤ Real.pi - x) : Real.sin x ≤ Real.sin y := by
  have hpi := Real.pi_pos
  rcases le_or_gt y (Real.pi / 2) with hcase | hcase
  · exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) hcase h2
  · rw [← Real.sin_pi_sub y]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)

section Index

variable {m : ℕ}

/-- `m·(π/m) = π`. -/
theorem mul_pi_div (hm : 1 ≤ m) : (m : ℝ) * (Real.pi / m) = Real.pi := by
  have : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp

/-- `sin(νπ/m) ≥ 0` for `ν ≤ m`. -/
theorem sin_index_nonneg (hm : 1 ≤ m) {ν : ℕ} (hν : ν ≤ m) :
    0 ≤ Real.sin ((ν : ℝ) * (Real.pi / m)) := by
  have hpi := Real.pi_pos
  have hm0 : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero (by omega)
  have hc : 0 < Real.pi / m := by positivity
  have hνm : (ν : ℝ) ≤ (m : ℝ) := by exact_mod_cast hν
  refine Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) ?_
  calc (ν : ℝ) * (Real.pi / m) ≤ (m : ℝ) * (Real.pi / m) :=
        mul_le_mul_of_nonneg_right hνm hc.le
    _ = Real.pi := mul_pi_div (by omega)

/-- `sin(νπ/m) = sin((m-ν)π/m)`, the reflection. -/
theorem sin_index_reflect (hm : 1 ≤ m) {ν : ℕ} (hν : ν ≤ m) :
    Real.sin (((m - ν : ℕ) : ℝ) * (Real.pi / m)) = Real.sin ((ν : ℝ) * (Real.pi / m)) := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hcast : ((m - ν : ℕ) : ℝ) = (m : ℝ) - (ν : ℝ) := by
    push_cast [Nat.cast_sub hν]; ring
  rw [hcast, show ((m : ℝ) - (ν : ℝ)) * (Real.pi / m)
      = Real.pi - (ν : ℝ) * (Real.pi / m) by field_simp, Real.sin_pi_sub]

/-- `sin(π/m) ≤ sin(μπ/m)` for `1 ≤ μ` with `2μ ≤ m-1`. -/
theorem sin_le_sin_index (hm : 3 ≤ m) {μ : ℕ} (h1 : 1 ≤ μ) (h2 : 2 * μ ≤ m - 1) :
    Real.sin (Real.pi / m) ≤ Real.sin ((μ : ℝ) * (Real.pi / m)) := by
  have hpi := Real.pi_pos
  have hm0 : (0 : ℝ) < m := by
    have : (3 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  have hc : 0 < Real.pi / m := by positivity
  have hμ1 : (1 : ℝ) ≤ (μ : ℝ) := by exact_mod_cast h1
  have hμm : (μ : ℝ) ≤ (m : ℝ) - 1 := by
    have : μ ≤ m - 1 := by omega
    have hcast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
      push_cast [Nat.cast_sub (by omega : 1 ≤ m)]; ring
    have := (Nat.cast_le (α := ℝ)).mpr this
    rwa [hcast] at this
  refine sin_le_sin_of_le_of_le_pi_sub hc.le ?_ ?_
  · nlinarith [hc]
  · calc (μ : ℝ) * (Real.pi / m) ≤ ((m : ℝ) - 1) * (Real.pi / m) :=
          mul_le_mul_of_nonneg_right hμm hc.le
      _ = Real.pi - Real.pi / m := by
          rw [sub_mul, mul_pi_div (by omega : 1 ≤ m), one_mul]

/-- `sin(νπ/m) ≤ sin((ν+1)π/m)` while `2ν+1 ≤ m`. -/
theorem sin_index_le_succ (hm : 1 ≤ m) {ν : ℕ} (h : 2 * ν + 1 ≤ m) :
    Real.sin ((ν : ℝ) * (Real.pi / m)) ≤ Real.sin (((ν : ℝ) + 1) * (Real.pi / m)) := by
  have hpi := Real.pi_pos
  have hm0 : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero (by omega)
  have hc : 0 < Real.pi / m := by positivity
  have hcast : 2 * (ν : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast h
  refine sin_le_sin_of_le_of_le_pi_sub (by positivity) (by nlinarith [hc]) ?_
  have hstep : ((ν : ℝ) + 1) * (Real.pi / m) + (ν : ℝ) * (Real.pi / m)
      = (2 * (ν : ℝ) + 1) * (Real.pi / m) := by ring
  have hle : (2 * (ν : ℝ) + 1) * (Real.pi / m) ≤ (m : ℝ) * (Real.pi / m) :=
    mul_le_mul_of_nonneg_right hcast hc.le
  rw [mul_pi_div (by omega : 1 ≤ m)] at hle
  linarith [hstep, hle]

/-- `|sin a_ν - sin(π/m)| ≤ 2 sin(νπ/m)`. -/
theorem abs_sin_mlAngle_sub_le (hm : 1 ≤ m) {ν : ℕ} (hν : ν ≤ m) :
    |Real.sin (mlAngle m ν) - Real.sin (Real.pi / m)|
      ≤ 2 * Real.sin ((ν : ℝ) * (Real.pi / m)) := by
  have hνc : 0 ≤ Real.sin ((ν : ℝ) * (Real.pi / m)) := sin_index_nonneg hm hν
  have hφ : mlAngle m ν = (2 * (ν : ℝ) + 1) * (Real.pi / m) := by rw [mlAngle]; ring
  have hid : Real.sin (mlAngle m ν) - Real.sin (Real.pi / m)
      = 2 * Real.sin ((ν : ℝ) * (Real.pi / m))
          * Real.cos (((ν : ℝ) + 1) * (Real.pi / m)) := by
    rw [hφ, Real.sin_sub_sin]
    congr 2
    · ring_nf
    · ring
  rw [hid, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_of_nonneg hνc]
  have hcos : |Real.cos (((ν : ℝ) + 1) * (Real.pi / m))| ≤ 1 := Real.abs_cos_le_one _
  nlinarith [hνc, hcos]

end Index

section Circle

variable {m : ℕ}

/-- **The exponent difference on the circle**, at the smaller of the two reflected indices. -/
theorem exponent_le_of_index (hm : 3 ≤ m) {ν μ : ℕ} (hμ1 : 1 ≤ μ) (hμ2 : 2 * μ ≤ m - 1)
    (hcos : Real.cos (mlAngle m ν) = Real.cos (mlAngle m μ))
    (hsin : |Real.sin (mlAngle m ν) - Real.sin (Real.pi / m)|
        ≤ 2 * Real.sin (((μ : ℝ) + 1) * (Real.pi / m)))
    {S ρ : ℝ} (hρ0 : 0 ≤ ρ) (hSρ : 0 < S - ρ)
    (hside : ρ ≤ (S - ρ) * Real.sin (Real.pi / m)) {w : ℂ} (hw : ‖w‖ ≤ ρ) :
    (S + w.re) * Real.cos (mlAngle m ν) - w.im * Real.sin (mlAngle m ν)
      ≤ 2 * ρ * Real.sin (2 * Real.pi / m)
        + (μ : ℝ) * (-(4 * Real.sin (2 * Real.pi / m) * (S - ρ) / m))
        + ((S + w.re) * Real.cos (Real.pi / m) - w.im * Real.sin (Real.pi / m)) := by
  have hm0 : (0 : ℝ) < m := by
    have : (3 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  have hσ : 0 < Real.sin (Real.pi / m) := sin_pi_div_pos (by omega)
  have hTeq : Real.sin (2 * Real.pi / m) = Real.sin (2 * (Real.pi / m)) := by ring_nf
  have hTP : Real.sin (2 * Real.pi / m) ≤ Real.sin (((μ : ℝ) + 1) * (Real.pi / m)) := by
    rw [hTeq]; exact sin_two_le_sin_succ hm hμ1 hμ2
  have hQlow : Real.sin (Real.pi / m) ≤ Real.sin ((μ : ℝ) * (Real.pi / m)) :=
    sin_le_sin_index hm hμ1 hμ2
  have hQjor : 2 * (μ : ℝ) / m ≤ Real.sin ((μ : ℝ) * (Real.pi / m)) :=
    two_mul_div_le_sin hm hμ2
  have hT0 : 0 ≤ Real.sin (2 * Real.pi / m) := by
    rw [hTeq]
    refine Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) ?_
    have h3 : (3 : ℝ) ≤ m := by exact_mod_cast hm
    have hmp := mul_pi_div (m := m) (by omega : 1 ≤ m)
    nlinarith [Real.pi_pos]
  set P : ℝ := Real.sin (((μ : ℝ) + 1) * (Real.pi / m)) with hPdef
  set Q : ℝ := Real.sin ((μ : ℝ) * (Real.pi / m)) with hQdef
  set T : ℝ := Real.sin (2 * Real.pi / m) with hTdef
  have hQ0 : 0 ≤ Q := le_trans hσ.le hQlow
  have hP0 : 0 ≤ P := le_trans hT0 hTP
  have hre : -ρ ≤ w.re := (abs_le.mp (le_trans (Complex.abs_re_le_norm w) hw)).1
  have him : |w.im| ≤ ρ := le_trans (Complex.abs_im_le_norm w) hw
  have hbr : 0 ≤ (S - ρ) * Q - ρ := by nlinarith [hSρ, hside, hQlow]
  have hPQ : Real.cos (Real.pi / m) - Real.cos (mlAngle m μ) = 2 * P * Q := cos_sub_cos_eq m μ
  -- the cosine part
  have hD1 : (S + w.re) * Real.cos (mlAngle m ν) - (S + w.re) * Real.cos (Real.pi / m)
      ≤ -((S - ρ) * (2 * P * Q)) := by
    rw [hcos]
    have hne : (S + w.re) * Real.cos (mlAngle m μ) - (S + w.re) * Real.cos (Real.pi / m)
        = -((S + w.re) * (2 * P * Q)) := by
      rw [← hPQ]; ring
    rw [hne]
    have hnn : 0 ≤ 2 * P * Q := by positivity
    have hge : S - ρ ≤ S + w.re := by linarith
    nlinarith [hnn, hge]
  -- the sine part
  have hD2 : -(w.im * Real.sin (mlAngle m ν)) + w.im * Real.sin (Real.pi / m) ≤ ρ * (2 * P) := by
    have habs : |w.im * (Real.sin (mlAngle m ν) - Real.sin (Real.pi / m))| ≤ ρ * (2 * P) := by
      rw [abs_mul]
      exact mul_le_mul him hsin (abs_nonneg _) hρ0
    have hlow := (abs_le.mp habs).1
    nlinarith [hlow]
  -- combine
  have hmid : -((S - ρ) * (2 * P * Q)) + ρ * (2 * P) ≤ -(2 * T * ((S - ρ) * Q - ρ)) := by
    nlinarith [hbr, hTP, hP0]
  have hlast : -(2 * T * ((S - ρ) * Q - ρ))
      ≤ 2 * ρ * T + (μ : ℝ) * (-(4 * T * (S - ρ) / m)) := by
    have hstep : 2 * (μ : ℝ) / m * (S - ρ) ≤ Q * (S - ρ) :=
      mul_le_mul_of_nonneg_right hQjor hSρ.le
    have hmne : (m : ℝ) ≠ 0 := ne_of_gt hm0
    have hkey : (μ : ℝ) * (4 * T * (S - ρ) / m) ≤ 2 * T * ((S - ρ) * Q) := by
      have h2 : 2 * T * (2 * (μ : ℝ) / m * (S - ρ)) ≤ 2 * T * (Q * (S - ρ)) :=
        mul_le_mul_of_nonneg_left hstep (by linarith)
      have hL : (μ : ℝ) * (4 * T * (S - ρ) / m) = 2 * T * (2 * (μ : ℝ) / m * (S - ρ)) := by
        field_simp
        ring
      rw [hL]
      calc 2 * T * (2 * (μ : ℝ) / m * (S - ρ)) ≤ 2 * T * (Q * (S - ρ)) := h2
        _ = 2 * T * ((S - ρ) * Q) := by ring
    linarith
  calc (S + w.re) * Real.cos (mlAngle m ν) - w.im * Real.sin (mlAngle m ν)
      = ((S + w.re) * Real.cos (mlAngle m ν) - (S + w.re) * Real.cos (Real.pi / m))
        + (-(w.im * Real.sin (mlAngle m ν)) + w.im * Real.sin (Real.pi / m))
        + ((S + w.re) * Real.cos (Real.pi / m) - w.im * Real.sin (Real.pi / m)) := by ring
    _ ≤ -((S - ρ) * (2 * P * Q)) + ρ * (2 * P)
        + ((S + w.re) * Real.cos (Real.pi / m) - w.im * Real.sin (Real.pi / m)) := by
        linarith [hD1, hD2]
    _ ≤ -(2 * T * ((S - ρ) * Q - ρ))
        + ((S + w.re) * Real.cos (Real.pi / m) - w.im * Real.sin (Real.pi / m)) := by
        linarith [hmid]
    _ ≤ 2 * ρ * T + (μ : ℝ) * (-(4 * T * (S - ρ) / m))
        + ((S + w.re) * Real.cos (Real.pi / m) - w.im * Real.sin (Real.pi / m)) := by
        linarith [hlast]

/-- **The per-term bound on a circle.**  Each subdominant term is at most
`e^{2ρ\sin(2π/m)}(u^ν + u^{m-1-ν})` times the dominant one at the same point. -/
theorem exp_re_le_circle (hm : 3 ≤ m) {ν : ℕ} (h1 : 1 ≤ ν) (h2 : ν ≤ m - 2)
    {S ρ : ℝ} (hρ0 : 0 ≤ ρ) (hSρ : 0 < S - ρ)
    (hside : ρ ≤ (S - ρ) * Real.sin (Real.pi / m)) {w : ℂ} (hw : ‖w‖ ≤ ρ) :
    Real.exp ((S + w.re) * Real.cos (mlAngle m ν) - w.im * Real.sin (mlAngle m ν))
      ≤ Real.exp (2 * ρ * Real.sin (2 * Real.pi / m))
          * (mlGeom m (S - ρ) ^ ν + mlGeom m (S - ρ) ^ (m - 1 - ν))
          * Real.exp ((S + w.re) * Real.cos (Real.pi / m)
              - w.im * Real.sin (Real.pi / m)) := by
  have hgpos : 0 < mlGeom m (S - ρ) := mlGeom_pos m (S - ρ)
  have hE : (0 : ℝ) < Real.exp ((S + w.re) * Real.cos (Real.pi / m)
      - w.im * Real.sin (Real.pi / m)) := Real.exp_pos _
  have hEfac : (0 : ℝ) ≤ Real.exp (2 * ρ * Real.sin (2 * Real.pi / m)) := (Real.exp_pos _).le
  have habs : |Real.sin (mlAngle m ν) - Real.sin (Real.pi / m)|
      ≤ 2 * Real.sin ((ν : ℝ) * (Real.pi / m)) :=
    abs_sin_mlAngle_sub_le (by omega) (by omega)
  have key : ∀ μ : ℕ, 1 ≤ μ → 2 * μ ≤ m - 1 →
      Real.cos (mlAngle m ν) = Real.cos (mlAngle m μ) →
      |Real.sin (mlAngle m ν) - Real.sin (Real.pi / m)|
        ≤ 2 * Real.sin (((μ : ℝ) + 1) * (Real.pi / m)) →
      Real.exp ((S + w.re) * Real.cos (mlAngle m ν) - w.im * Real.sin (mlAngle m ν))
        ≤ Real.exp (2 * ρ * Real.sin (2 * Real.pi / m)) * mlGeom m (S - ρ) ^ μ
            * Real.exp ((S + w.re) * Real.cos (Real.pi / m)
                - w.im * Real.sin (Real.pi / m)) := by
    intro μ hμ1 hμ2 hcos hsin
    have hstep := exponent_le_of_index hm hμ1 hμ2 hcos hsin hρ0 hSρ hside hw
    calc Real.exp ((S + w.re) * Real.cos (mlAngle m ν) - w.im * Real.sin (mlAngle m ν))
        ≤ Real.exp (2 * ρ * Real.sin (2 * Real.pi / m)
            + (μ : ℝ) * (-(4 * Real.sin (2 * Real.pi / m) * (S - ρ) / m))
            + ((S + w.re) * Real.cos (Real.pi / m)
                - w.im * Real.sin (Real.pi / m))) := Real.exp_le_exp.mpr hstep
      _ = Real.exp (2 * ρ * Real.sin (2 * Real.pi / m)) * mlGeom m (S - ρ) ^ μ
            * Real.exp ((S + w.re) * Real.cos (Real.pi / m)
                - w.im * Real.sin (Real.pi / m)) := by
          rw [Real.exp_add, Real.exp_add, mlGeom, ← Real.exp_nat_mul]
  rcases le_or_gt (2 * ν) (m - 1) with hcase | hcase
  · have hsucc : Real.sin ((ν : ℝ) * (Real.pi / m))
        ≤ Real.sin (((ν : ℝ) + 1) * (Real.pi / m)) :=
      sin_index_le_succ (by omega) (by omega)
    refine le_trans (key ν h1 hcase rfl (le_trans habs (by linarith))) ?_
    have hle : mlGeom m (S - ρ) ^ ν
        ≤ mlGeom m (S - ρ) ^ ν + mlGeom m (S - ρ) ^ (m - 1 - ν) := by
      have := pow_nonneg hgpos.le (m - 1 - ν)
      linarith
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle hEfac) hE.le
  · have hνm : ν < m := by omega
    have hμ1 : 1 ≤ m - 1 - ν := by omega
    have hμ2 : 2 * (m - 1 - ν) ≤ m - 1 := by omega
    have hrefl : Real.cos (mlAngle m ν) = Real.cos (mlAngle m (m - 1 - ν)) :=
      (cos_mlAngle_reflect (by omega) hνm).symm
    have hsineq : Real.sin ((((m - 1 - ν : ℕ) : ℝ) + 1) * (Real.pi / m))
        = Real.sin ((ν : ℝ) * (Real.pi / m)) := by
      have hcast : (((m - 1 - ν : ℕ) : ℝ) + 1) = ((m - ν : ℕ) : ℝ) := by
        have h1' : ν ≤ m - 1 := by omega
        have h2' : ν ≤ m := by omega
        push_cast [Nat.cast_sub h1', Nat.cast_sub h2', Nat.cast_sub (by omega : 1 ≤ m)]
        ring
      rw [hcast]
      exact sin_index_reflect (by omega) (by omega)
    refine le_trans (key (m - 1 - ν) hμ1 hμ2 hrefl (by rw [hsineq]; exact habs)) ?_
    have hle : mlGeom m (S - ρ) ^ (m - 1 - ν)
        ≤ mlGeom m (S - ρ) ^ ν + mlGeom m (S - ρ) ^ (m - 1 - ν) := by
      have := pow_nonneg hgpos.le ν
      linarith
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle hEfac) hE.le

/-- **The subdominant sum on a circle about `s_j`.**  No factor of `m`: the terms decay
geometrically in the pair index, and the excursion off the axis costs only
`e^{2ρ\sin(2π/m)}`. -/
theorem norm_mlSub_le_geom_circle (hm : 3 ≤ m) {S ρ : ℝ} (hρ0 : 0 ≤ ρ) (hSρ : 0 < S - ρ)
    (hside : ρ ≤ (S - ρ) * Real.sin (Real.pi / m)) {w : ℂ} (hw : ‖w‖ ≤ ρ) :
    ‖mlSub m (((S : ℝ) : ℂ) + w)‖
      ≤ 2 * Real.exp (2 * ρ * Real.sin (2 * Real.pi / m))
          * (mlGeom m (S - ρ) / (1 - mlGeom m (S - ρ)))
          * Real.exp ((S + w.re) * Real.cos (Real.pi / m)
              - w.im * Real.sin (Real.pi / m)) := by
  set u := mlGeom m (S - ρ) with hu
  have hupos : 0 < u := mlGeom_pos m (S - ρ)
  have hu1 : u < 1 := mlGeom_lt_one hm hSρ
  have hE : (0 : ℝ) < Real.exp ((S + w.re) * Real.cos (Real.pi / m)
      - w.im * Real.sin (Real.pi / m)) := Real.exp_pos _
  have hEfac : (0 : ℝ) ≤ Real.exp (2 * ρ * Real.sin (2 * Real.pi / m)) := (Real.exp_pos _).le
  have hgs : Summable fun n : ℕ => u ^ n := summable_geometric_of_lt_one hupos.le hu1
  have hgt : ∑' n : ℕ, u ^ n = (1 - u)⁻¹ := tsum_geometric_of_lt_one hupos.le hu1
  have hterm : ∀ ν ∈ Ico 1 (m - 1),
      ‖mlRoot m ν * Complex.exp ((((S : ℝ) : ℂ) + w) * mlRoot m ν)‖
        ≤ Real.exp (2 * ρ * Real.sin (2 * Real.pi / m)) * (u ^ ν + u ^ (m - 1 - ν))
            * Real.exp ((S + w.re) * Real.cos (Real.pi / m)
                - w.im * Real.sin (Real.pi / m)) := by
    intro ν hν
    rw [mem_Ico] at hν
    have hnorm : ‖mlRoot m ν * Complex.exp ((((S : ℝ) : ℂ) + w) * mlRoot m ν)‖
        = Real.exp ((S + w.re) * Real.cos (mlAngle m ν) - w.im * Real.sin (mlAngle m ν)) := by
      rw [norm_mul, norm_mlRoot, one_mul, Complex.norm_exp]
      congr 1
      simp only [mlRoot, Complex.exp_mul_I, Complex.add_re, Complex.add_im, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.mul_I_im,
        ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      ring
    rw [hnorm]
    exact exp_re_le_circle hm hν.1 (by omega) hρ0 hSρ hside hw
  have hrefl : ∑ ν ∈ Ico 1 (m - 1), u ^ (m - 1 - ν) = ∑ ν ∈ Ico 1 (m - 1), u ^ ν := by
    rw [Finset.sum_Ico_eq_sum_range, Finset.sum_Ico_eq_sum_range]
    have hn : m - 1 - 1 = m - 2 := by omega
    rw [hn, ← Finset.sum_range_reflect (fun i => u ^ (1 + i)) (m - 2)]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' : i < m - 2 := mem_range.mp hi
    congr 1
    omega
  have hgeo : ∑ ν ∈ Ico 1 (m - 1), u ^ ν ≤ u / (1 - u) := by
    rw [Finset.sum_Ico_eq_sum_range]
    have hstep : ∑ i ∈ range (m - 1 - 1), u ^ (1 + i) = u * ∑ i ∈ range (m - 1 - 1), u ^ i := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [hstep, div_eq_mul_inv]
    refine mul_le_mul_of_nonneg_left ?_ hupos.le
    rw [← hgt]
    exact hgs.sum_le_tsum _ fun i _ => pow_nonneg hupos.le i
  calc ‖mlSub m (((S : ℝ) : ℂ) + w)‖
      ≤ ∑ ν ∈ Ico 1 (m - 1), ‖mlRoot m ν * Complex.exp ((((S : ℝ) : ℂ) + w) * mlRoot m ν)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ ν ∈ Ico 1 (m - 1), Real.exp (2 * ρ * Real.sin (2 * Real.pi / m))
          * (u ^ ν + u ^ (m - 1 - ν))
          * Real.exp ((S + w.re) * Real.cos (Real.pi / m)
              - w.im * Real.sin (Real.pi / m)) := Finset.sum_le_sum hterm
    _ = Real.exp (2 * ρ * Real.sin (2 * Real.pi / m))
          * (∑ ν ∈ Ico 1 (m - 1), u ^ ν + ∑ ν ∈ Ico 1 (m - 1), u ^ (m - 1 - ν))
          * Real.exp ((S + w.re) * Real.cos (Real.pi / m)
              - w.im * Real.sin (Real.pi / m)) := by
        rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
    _ = Real.exp (2 * ρ * Real.sin (2 * Real.pi / m))
          * (2 * ∑ ν ∈ Ico 1 (m - 1), u ^ ν)
          * Real.exp ((S + w.re) * Real.cos (Real.pi / m)
              - w.im * Real.sin (Real.pi / m)) := by rw [hrefl]; ring
    _ ≤ 2 * Real.exp (2 * ρ * Real.sin (2 * Real.pi / m)) * (u / (1 - u))
          * Real.exp ((S + w.re) * Real.cos (Real.pi / m)
              - w.im * Real.sin (Real.pi / m)) := by
        have h2 : 2 * ∑ ν ∈ Ico 1 (m - 1), u ^ ν ≤ 2 * (u / (1 - u)) := by linarith
        have := mul_le_mul_of_nonneg_left h2 hEfac
        nlinarith [hE, this, hEfac]

/-- `mlGeom` decreases in `s`: the further out, the faster the subdominant terms die. -/
theorem mlGeom_anti (hm : 3 ≤ m) {s s' : ℝ} (h : s ≤ s') : mlGeom m s' ≤ mlGeom m s := by
  have hm3 : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have hpi := Real.pi_pos
  have hsin : 0 < Real.sin (2 * Real.pi / m) := by
    refine Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_
    rw [div_lt_iff₀ (by linarith)]
    nlinarith
  rw [mlGeom, mlGeom, Real.exp_le_exp]
  have hm0 : (0 : ℝ) < m := by linarith
  have hnum : 4 * Real.sin (2 * Real.pi / m) * s ≤ 4 * Real.sin (2 * Real.pi / m) * s' := by
    nlinarith [hsin]
  have hdiv : 4 * Real.sin (2 * Real.pi / m) * s / m
      ≤ 4 * Real.sin (2 * Real.pi / m) * s' / m := by
    gcongr
  linarith

end Circle

end NewtonBoundary
