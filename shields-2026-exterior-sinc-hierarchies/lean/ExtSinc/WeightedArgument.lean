/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
-/
import ExtSinc.NestedCount

/-!
# The argument principle with a weight

`ArgumentPrinciple.circleIntegral_logDeriv_eq_of_factoredOn` integrates `F'/F` and counts the
zeros.  Inserting an analytic weight `g` turns the same integral into a *sum of values*,
\[
  \frac1{2\pi i}\oint_{\partial U} g(t)\,\frac{F'(t)}{F(t)}\,dt=\sum_{j} g(a_j),
\]
which is `eq:packet-power-sums` of `../shields-2026-exterior-sinc-hierarchies.tex`, §6
`lem:packet-regularization` — at `F = f - c` and `g = h^\ell` it is the `\ell`-th power sum of
the values of `h` on the solutions of `f(t) = c` in the packet, with multiplicity.

The proof is the unweighted one with one substitution.  The logarithmic derivative still splits
as `∑_j (t-a_j)^{-1} + G'/G`; the weighted simple-pole term is now Cauchy's integral formula
rather than a residue count, and the weighted zero-free term still integrates to zero because
`g·G'/G` is analytic on the disk.

## Main results

* `circleIntegral_weight_logDeriv_eq_zero` — the zero-free factor contributes nothing, weighted.
* `circleIntegral_weight_logDeriv_eq_of_factoredOn` — **`eq:packet-power-sums`**.
* `circleIntegral_weight_logDeriv_one` — the unweighted count is the case `g = 1`, so nothing is
  lost relative to `ArgumentPrinciple`.

Sorry-free.
-/

open Complex Finset Metric Set

namespace ExtSinc

/-- **The zero-free factor contributes nothing, against any analytic weight.**  `g·G'/G` is
analytic on the closed disk, so Cauchy's theorem applies exactly as in the unweighted case. -/
theorem circleIntegral_weight_logDeriv_eq_zero {c : ℂ} {R : ℝ} (hR : 0 ≤ R) (g G : ℂ → ℂ)
    (hg : AnalyticOnNhd ℂ g (Metric.closedBall c R))
    (hG : AnalyticOnNhd ℂ G (Metric.closedBall c R))
    (hGne : ∀ z ∈ Metric.closedBall c R, G z ≠ 0) :
    (∮ z in C(c, R), g z * (deriv G z / G z)) = 0 := by
  have hlog : AnalyticOnNhd ℂ (fun z => g z * (deriv G z / G z)) (Metric.closedBall c R) :=
    fun z hz => (hg z hz).fun_mul ((hG.deriv z hz).div (hG z hz) (hGne z hz))
  refine circleIntegral_eq_zero_of_differentiable_on_off_countable hR
    Set.countable_empty hlog.continuousOn ?_
  intro z hz
  exact (hlog z (Metric.ball_subset_closedBall hz.1)).differentiableAt

/-- **The weighted simple-pole term is Cauchy's integral formula.** -/
theorem circleIntegral_weight_sub_inv {c : ℂ} {R : ℝ} (g : ℂ → ℂ)
    (hg : AnalyticOnNhd ℂ g (Metric.closedBall c R)) {w : ℂ} (hw : w ∈ Metric.ball c R) :
    (∮ z in C(c, R), g z * (z - w)⁻¹) = g w * (2 * Real.pi * I) := by
  have hcf :=
    Complex.two_pi_I_inv_smul_circleIntegral_sub_inv_smul_of_differentiable_on_off_countable
      (f := g) (s := ∅) Set.countable_empty hw hg.continuousOn
      (fun x hx => (hg x (Metric.ball_subset_closedBall hx.1)).differentiableAt)
  have hR : 0 < R := lt_of_le_of_lt dist_nonneg (Metric.mem_ball.mp hw)
  have hswap : (∮ z in C(c, R), g z * (z - w)⁻¹) = ∮ z in C(c, R), (z - w)⁻¹ * g z :=
    circleIntegral.integral_congr hR.le fun z _ => mul_comm _ _
  have h2pi : (2 * (Real.pi : ℂ) * I) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  simp only [smul_eq_mul] at hcf
  have key : (∮ z in C(c, R), (z - w)⁻¹ * g z) = g w * (2 * Real.pi * I) := by
    rw [← hcf]
    field_simp
  rw [hswap, key]

/-- **Paper §6 `eq:packet-power-sums`.**  Against an analytic weight the argument principle
returns the sum of the weight's values on the displayed roots, with multiplicity — the
unweighted count being the case `g = 1`. -/
theorem circleIntegral_weight_logDeriv_eq_of_factoredOn {c : ℂ} {R : ℝ} (hR : 0 < R) {F : ℂ → ℂ}
    {n : ℕ} {a : ℕ → ℂ} {G : ℂ → ℂ} (h : FactoredOn F c R n a G) {g : ℂ → ℂ}
    (hg : AnalyticOnNhd ℂ g (Metric.closedBall c R)) :
    (∮ z in C(c, R), g z * (deriv F z / F z))
      = (∑ j ∈ Finset.range n, g (a j)) * (2 * Real.pi * I) := by
  have hsub : ∀ z ∈ Metric.sphere c R, ∀ j < n, z - a j ≠ 0 := by
    intro z hz j hj hzero
    rw [sub_eq_zero] at hzero
    rw [hzero] at hz
    exact absurd (Metric.mem_sphere.mp hz) (ne_of_lt (Metric.mem_ball.mp (h.mem_ball j hj)))
  have hsplit : Set.EqOn (fun z => g z * (deriv F z / F z))
      (fun z => (∑ j ∈ Finset.range n, g z * (z - a j)⁻¹) + g z * (deriv G z / G z))
      (Metric.sphere c R) := by
    intro z hz
    have hzc : z ∈ Metric.closedBall c R := Metric.sphere_subset_closedBall hz
    have hGz : G z ≠ 0 := h.ne_zero z hzc
    have hPz : (∏ j ∈ Finset.range n, (z - a j)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j hj => hsub z hz j (Finset.mem_range.mp hj)
    have hPd : DifferentiableAt ℂ (fun w => ∏ j ∈ Finset.range n, (w - a j)) z := by fun_prop
    have hGd : DifferentiableAt ℂ G z := (h.analytic z hzc).differentiableAt
    have hFeq : F = fun w => (∏ j ∈ Finset.range n, (w - a j)) * G w := funext h.eq
    have hmul : logDeriv F z
        = logDeriv (fun w => ∏ j ∈ Finset.range n, (w - a j)) z + logDeriv G z := by
      rw [hFeq]
      exact logDeriv_mul z hPz hGz hPd hGd
    have hprod : logDeriv (fun w => ∏ j ∈ Finset.range n, (w - a j)) z
        = ∑ j ∈ Finset.range n, (z - a j)⁻¹ := by
      rw [logDeriv_fun_prod (f := fun j w => w - a j)
        (fun j hj => hsub z hz j (Finset.mem_range.mp hj)) (fun j _ => by fun_prop)]
      exact Finset.sum_congr rfl fun j _ => by simp [logDeriv_apply]
    rw [hprod] at hmul
    simp only [logDeriv_apply] at hmul
    simp only [hmul, mul_add, Finset.mul_sum]
  have hint₁ : CircleIntegrable (fun z => ∑ j ∈ Finset.range n, g z * (z - a j)⁻¹) c R := by
    refine ContinuousOn.circleIntegrable hR.le (continuousOn_finsetSum _ fun j hj => ?_)
    refine (hg.continuousOn.mono Metric.sphere_subset_closedBall).mul ?_
    exact (continuousOn_id.sub continuousOn_const).inv₀
      fun z hz => hsub z hz j (Finset.mem_range.mp hj)
  have hint₂ : CircleIntegrable (fun z => g z * (deriv G z / G z)) c R := by
    refine ContinuousOn.circleIntegrable hR.le ?_
    refine (hg.continuousOn.mono Metric.sphere_subset_closedBall).mul ?_
    exact (h.analytic.deriv.continuousOn.mono Metric.sphere_subset_closedBall).div
      (h.analytic.continuousOn.mono Metric.sphere_subset_closedBall)
      fun z hz => h.ne_zero z (Metric.sphere_subset_closedBall hz)
  rw [circleIntegral.integral_congr hR.le hsplit, circleIntegral.integral_add hint₁ hint₂,
    circleIntegral_weight_logDeriv_eq_zero hR.le g G hg h.analytic h.ne_zero, add_zero]
  rw [circleIntegral.integral_fun_sum fun j hj => by
    refine ContinuousOn.circleIntegrable hR.le
      ((hg.continuousOn.mono Metric.sphere_subset_closedBall).mul ?_)
    exact (continuousOn_id.sub continuousOn_const).inv₀
      fun z hz => hsub z hz j (Finset.mem_range.mp hj)]
  rw [Finset.sum_congr rfl fun j hj =>
    circleIntegral_weight_sub_inv g hg (h.mem_ball j (Finset.mem_range.mp hj))]
  rw [← Finset.sum_mul]

/-- The unweighted count is the case `g = 1`, so `eq:packet-power-sums` subsumes the argument
principle rather than sitting beside it. -/
theorem circleIntegral_weight_logDeriv_one {c : ℂ} {R : ℝ} (hR : 0 < R) {F : ℂ → ℂ}
    {n : ℕ} {a : ℕ → ℂ} {G : ℂ → ℂ} (h : FactoredOn F c R n a G) :
    (∮ z in C(c, R), (1 : ℂ) * (deriv F z / F z)) = (n : ℂ) * (2 * Real.pi * I) := by
  rw [circleIntegral_weight_logDeriv_eq_of_factoredOn hR h
    (g := fun _ => (1 : ℂ)) (fun _ _ => analyticAt_const)]
  simp

/-! ### Axiom footprint -/

/--
info: 'ExtSinc.circleIntegral_weight_sub_inv' depends on axioms: [propext,
Classical.choice,
Quot.sound]
-/
#guard_msgs in
#print axioms circleIntegral_weight_sub_inv

/--
info: 'ExtSinc.circleIntegral_weight_logDeriv_eq_of_factoredOn' depends on axioms: [propext,
Classical.choice,
Quot.sound]
-/
#guard_msgs in
#print axioms circleIntegral_weight_logDeriv_eq_of_factoredOn

end ExtSinc
