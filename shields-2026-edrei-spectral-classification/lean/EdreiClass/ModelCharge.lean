/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
-/
import EdreiClass.InterfaceCharge

/-!
# The interface charge in the linear model

`InterfaceCharge` proves the *dichotomy* of `prop:collision-filter`: the mean-value defect
`circleAverage 𝒰 c R - 𝒰 c` vanishes where one sheet dominates the whole disc and is strictly
positive where the two exchange dominance.  What it does not deliver is the **density**, and the
obstruction is measured rather than estimated: the textbook route wants the divergence theorem on a
`C¹` domain, which Mathlib has only on a box, and the co-area formula, which Mathlib does not have
at all.

This module computes the defect in the **linear model**, which is the leading order at a Morse
interface, and so pins what any general proof must produce.  Writing `potential = max vp vm` and
`d = vp - vm`, the identity `max vp vm = vm + ½(d + |d|)` isolates the whole non-harmonic
contribution as `½|d|`: `vm` and `d` are harmonic, so they contribute nothing to the defect.  With
`d` linear the average of `½|d|` is available in closed form.

The answer is `(s/π)|R|` for `d(w) = s·Re w`, **linear in `R`** — which is the signature of a
one-dimensional density, a two-dimensional one giving `R²` — with the universal constant `1/π`
coming from `∫₀^{2π}|cos| = 4`.

* `integral_abs_cos_two_pi` — `∫₀^{2π}|cos θ| dθ = 4`, which Mathlib does not carry.  Three pieces,
  the sign of the cosine being available on each.
* `circleAverage_abs_re` — the circle average of `|Re w|`, namely `(2/π)|R|`.
* `circleAverage_half_abs_linear` — the defect in the model, `(s/π)|R|`.

A rotation reduces a general linear `d(w) = Re(āw)` to this one, `|Re(āw)| = ‖a‖·|Re(w')|` after
turning the coordinate; the statement is left in the turned coordinate rather than carrying an
argument through `Complex.arg`.

Sorry-free.
-/

open scoped Real
open Real intervalIntegral MeasureTheory

namespace EdreiClass

/-- `∫₀^{2π}|cos θ| dθ = 4`.  Split at `π/2` and `3π/2`, where the cosine changes sign; the middle
piece is the one with a sign, and it contributes `2` against `1` from each end. -/
theorem integral_abs_cos_two_pi : (∫ θ in (0:ℝ)..(2 * π), |Real.cos θ|) = 4 := by
  have hc : Continuous fun θ : ℝ => |Real.cos θ| := Real.continuous_cos.abs
  have hint : ∀ a b : ℝ, IntervalIntegrable (fun θ : ℝ => |Real.cos θ|) volume a b :=
    fun a b => hc.intervalIntegrable a b
  -- the three pieces
  have h1 : (∫ θ in (0:ℝ)..(π / 2), |Real.cos θ|) = 1 := by
    have hcongr : (∫ θ in (0:ℝ)..(π / 2), |Real.cos θ|)
        = ∫ θ in (0:ℝ)..(π / 2), Real.cos θ := by
      refine intervalIntegral.integral_congr fun θ hθ => ?_
      rw [Set.uIcc_of_le (by positivity)] at hθ
      exact abs_of_nonneg (Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩)
    rw [hcongr, integral_cos]
    simp
  have h2 : (∫ θ in (π / 2)..(3 * π / 2), |Real.cos θ|) = 2 := by
    have hcongr : (∫ θ in (π / 2)..(3 * π / 2), |Real.cos θ|)
        = ∫ θ in (π / 2)..(3 * π / 2), -Real.cos θ := by
      refine intervalIntegral.integral_congr fun θ hθ => ?_
      rw [Set.uIcc_of_le (by linarith [Real.pi_pos])] at hθ
      exact abs_of_nonpos
        (Real.cos_nonpos_of_pi_div_two_le_of_le hθ.1 (by linarith [hθ.2]))
    rw [hcongr, intervalIntegral.integral_neg, integral_cos]
    have hs1 : Real.sin (3 * π / 2) = -1 := by
      have : (3 : ℝ) * π / 2 = π / 2 + π := by ring
      rw [this, Real.sin_add_pi, Real.sin_pi_div_two]
    rw [hs1, Real.sin_pi_div_two]
    norm_num
  have h3 : (∫ θ in (3 * π / 2)..(2 * π), |Real.cos θ|) = 1 := by
    have hcongr : (∫ θ in (3 * π / 2)..(2 * π), |Real.cos θ|)
        = ∫ θ in (3 * π / 2)..(2 * π), Real.cos θ := by
      refine intervalIntegral.integral_congr fun θ hθ => ?_
      rw [Set.uIcc_of_le (by linarith [Real.pi_pos])] at hθ
      refine abs_of_nonneg ?_
      have hshift : Real.cos θ = Real.cos (θ - 2 * π) := by
        rw [Real.cos_sub_two_pi]
      rw [hshift]
      refine Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1], by linarith [hθ.2, Real.pi_pos]⟩
    rw [hcongr, integral_cos]
    have hs1 : Real.sin (3 * π / 2) = -1 := by
      have : (3 : ℝ) * π / 2 = π / 2 + π := by ring
      rw [this, Real.sin_add_pi, Real.sin_pi_div_two]
    rw [hs1, Real.sin_two_pi]
    norm_num
  have hsplit1 : (∫ θ in (0:ℝ)..(3 * π / 2), |Real.cos θ|)
      = (∫ θ in (0:ℝ)..(π / 2), |Real.cos θ|) + ∫ θ in (π / 2)..(3 * π / 2), |Real.cos θ| :=
    (intervalIntegral.integral_add_adjacent_intervals (hint _ _) (hint _ _)).symm
  have hsplit2 : (∫ θ in (0:ℝ)..(2 * π), |Real.cos θ|)
      = (∫ θ in (0:ℝ)..(3 * π / 2), |Real.cos θ|) + ∫ θ in (3 * π / 2)..(2 * π), |Real.cos θ| :=
    (intervalIntegral.integral_add_adjacent_intervals (hint _ _) (hint _ _)).symm
  rw [hsplit2, hsplit1, h1, h2, h3]
  norm_num

/-- The circle average of `|Re w|` about the origin: `(2/π)|R|`. -/
theorem circleAverage_abs_re (R : ℝ) :
    circleAverage (fun w : ℂ => |w.re|) 0 R = 2 / π * |R| := by
  have hre : ∀ θ : ℝ, ((circleMap 0 R θ).re) = R * Real.cos θ := by
    intro θ
    simp [circleMap, Complex.exp_mul_I, Complex.cos_ofReal_re]
  have hval : (∫ θ in (0:ℝ)..(2 * π), |(circleMap 0 R θ).re|)
      = |R| * ∫ θ in (0:ℝ)..(2 * π), |Real.cos θ| := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    rw [hre θ, abs_mul]
  rw [circleAverage_def, smul_eq_mul, hval, integral_abs_cos_two_pi]
  have hπ : π ≠ 0 := Real.pi_ne_zero
  field_simp
  ring

/-- **The mean-value defect in the linear model.**  `potential = max vp vm = vm + ½(d + |d|)` with
`vm` and `d` harmonic, so the whole defect is that of `½|d|`; at `d(w) = s·Re w` it is `(s/π)|R|`,
linear in `R` with the universal constant `1/π`.

Linear in `R` is the content: a two-dimensional charge density would give `R²`.  So the model
confirms the charge is carried on the interface curve, and pins the constant any general co-area
computation must produce. -/
theorem circleAverage_half_abs_linear (s R : ℝ) :
    circleAverage (fun w : ℂ => s / 2 * |w.re|) 0 R = s / π * |R| := by
  have hfun : (fun w : ℂ => s / 2 * |w.re|) = (s / 2) • fun w : ℂ => |w.re| := by
    funext w
    simp [smul_eq_mul]
  rw [hfun, circleAverage_smul, circleAverage_abs_re R, smul_eq_mul]
  have hπ : π ≠ 0 := Real.pi_ne_zero
  field_simp

/-! ### Axiom footprint -/

/-- info: 'EdreiClass.integral_abs_cos_two_pi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms integral_abs_cos_two_pi

/-- info: 'EdreiClass.circleAverage_abs_re' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms circleAverage_abs_re

/-- info: 'EdreiClass.circleAverage_half_abs_linear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms circleAverage_half_abs_linear

end EdreiClass
