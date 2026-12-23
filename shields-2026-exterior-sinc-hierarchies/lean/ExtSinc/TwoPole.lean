/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
-/
import ExtSinc.PacketDeform
import ExtSinc.PencilCoefficients

/-!
# `lem:two-pole`: extracting the boundary pair's residue

§5 `lem:two-pole` of `../shields-2026-exterior-sinc-hierarchies.tex` states `eq:residue-extraction`:
when the pencil denominator has exactly two zeros `t_±(p)` inside `|t| < R_0` and none in a small
disk about the origin,
\[
  B_n(p)=\sum_{\pm}\operatorname*{Res}_{t=t_\pm(p)}\bigl(-F_p(t)t^{-n-1}\bigr)+O(R_0^{-n}),
\]
"the sum read as the total residue in `|t| < R_0`: on the simple-pole locus the sum over the two
distinct poles, and at `p = p_c`, where they merge into a double pole, the residue there,
equivalently the analytic continuation of the two-pole expression."

That reading is `dslope`.  `PacketDeform.circleIntegral_packet_deform` moves the coefficient
contour out to `|t| = R_0` past the pair for the cost of one divided difference, with no
distinctness hypothesis, so the identity below is a single statement covering both the
simple-pole locus and the collision — no continuation argument is needed, because nothing was
ever written that broke there.  `PencilCoefficients` supplies the left-hand side: `B_n(p)` *is*
the coefficient contour integral.

The `O(R_0^{-n})` is the ML bound on the deformed contour, `norm_outer_coeff_le`, and
`norm_pencilCoeff_sub_residue_le` is the two together — the lemma's conclusion with the implied
constant exhibited as the denominator's reciprocal bound on `|t| = R_0`.

## Main results

* `pencilCoeff_two_pole` — **`eq:residue-extraction`**, exactly, collision included.
* `norm_outer_coeff_le` — the remainder is `O(R_0^{-n})`.
* `norm_pencilCoeff_sub_residue_le` — the two combined, with explicit constants.

Sorry-free.
-/

open scoped Real
open Complex Filter Metric Set Topology

namespace ExtSinc

variable {d : ℕ → ℂ} {p : ℂ} {H u : ℂ → ℂ} {α β : ℂ}

/-- The numerator carried past the pair: the weight `t^{-n-1}` divided by the local unit. -/
noncomputable def twoPoleWeight (u : ℂ → ℂ) (n : ℕ) : ℂ → ℂ :=
  fun z => (u z)⁻¹ * z ^ (-(n : ℤ) - 1)

/-- **Paper §5 `eq:residue-extraction`.**  With the denominator factored as `(t-α)(t-β)u` on a
neighborhood of the annulus, the coefficient `B_n(p)` is the pair's total residue plus the
integral over the outer contour.  The total residue appears as a divided difference, so the
identity holds on the simple-pole locus and at the collision alike — the lemma's "equivalently the
analytic continuation of the two-pole expression" is a property of `dslope`, not a separate step. -/
theorem pencilCoeff_two_pole {ρ R₀ : ℝ} (hρ : 0 < ρ) (hρR : ρ ≤ R₀) {U : Set ℂ}
    (hU : IsOpen U) (hUsub : Metric.closedBall 0 R₀ \ Metric.ball 0 ρ ⊆ U) (hU0 : (0 : ℂ) ∉ U)
    (huD : DifferentiableOn ℂ u U) (hune : ∀ t ∈ U, u t ≠ 0)
    (hα : ρ < ‖α‖ ∧ ‖α‖ < R₀) (hβ : ρ < ‖β‖ ∧ ‖β‖ < R₀)
    (hH : Differentiable ℂ H) (hHcoeff : ∀ j, taylorCoeff H j = PowerSeries.coeff j (hSeries d))
    (hne : ∀ t ∈ Metric.closedBall (0 : ℂ) ρ, 1 - p * H t ≠ 0)
    (hden : ∀ t, 1 - p * H t = (t - α) * (t - β) * u t) (n : ℕ) :
    pencilCoeff p d n
      = -dslope (twoPoleWeight u n) α β
        + (2 * Real.pi * I)⁻¹ * ∮ t in C(0, R₀), (1 - p * H t)⁻¹ * t ^ (-(n : ℤ) - 1) := by
  have hR₀ : 0 < R₀ := lt_of_lt_of_le hρ hρR
  have h2pi : (2 * (Real.pi : ℂ) * I) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
  -- The weight is holomorphic on the annulus neighborhood.
  have hW : DifferentiableOn ℂ (twoPoleWeight u n) U := by
    refine DifferentiableOn.mul ?_ ?_
    · exact fun z hz => ((huD z hz).inv (hune z hz))
    · exact fun z hz =>
        (differentiableAt_id.zpow (Or.inl fun h0 => hU0 (h0 ▸ hz))).differentiableWithinAt
  -- On each circle the integrand is the packet form.
  have hcong : ∀ r : ℝ, (∀ z ∈ Metric.sphere (0 : ℂ) r, z ≠ α ∧ z ≠ β ∧ u z ≠ 0) → 0 ≤ r →
      (∮ t in C(0, r), (1 - p * H t)⁻¹ * t ^ (-(n : ℤ) - 1))
        = ∮ t in C(0, r), twoPoleWeight u n t / ((t - α) * (t - β)) := by
    intro r hr hr0
    refine circleIntegral.integral_congr hr0 fun z hz => ?_
    obtain ⟨hzα, hzβ, hzu⟩ := hr z hz
    rw [hden z, twoPoleWeight]
    field_simp
  have hsphρ : ∀ z ∈ Metric.sphere (0 : ℂ) ρ, z ≠ α ∧ z ≠ β ∧ u z ≠ 0 := by
    intro z hz
    have hzn : ‖z‖ = ρ := by simpa [Complex.dist_eq] using hz
    have hzU : z ∈ U := by
      refine hUsub ⟨?_, ?_⟩
      · simp only [mem_closedBall, dist_zero_right, hzn]; exact hρR
      · simp only [mem_ball, dist_zero_right, hzn]; exact lt_irrefl ρ
    exact ⟨fun h0 => absurd (h0 ▸ hzn) (ne_of_gt hα.1), fun h0 => absurd (h0 ▸ hzn) (ne_of_gt hβ.1),
      hune z hzU⟩
  have hsphR : ∀ z ∈ Metric.sphere (0 : ℂ) R₀, z ≠ α ∧ z ≠ β ∧ u z ≠ 0 := by
    intro z hz
    have hzn : ‖z‖ = R₀ := by simpa [Complex.dist_eq] using hz
    have hzU : z ∈ U := by
      refine hUsub ⟨?_, ?_⟩
      · simp only [mem_closedBall, dist_zero_right, hzn]; exact le_rfl
      · simp only [mem_ball, dist_zero_right, hzn, not_lt]; exact hρR
    exact ⟨fun h0 => absurd (h0 ▸ hzn) (ne_of_lt hα.2), fun h0 => absurd (h0 ▸ hzn) (ne_of_lt hβ.2),
      hune z hzU⟩
  -- The coefficient, the deformation, and the identity.
  have hcoeff' : pencilCoeff p d (n : ℤ)
      = (2 * Real.pi * I)⁻¹ * ∮ t in C(0, ρ), (1 - p * H t)⁻¹ * t ^ (-(n : ℤ) - 1) :=
    pencilCoeff_eq_circleIntegral (p := p) (d := d) hρ hH hHcoeff hne (n : ℤ)
  have hdef := circleIntegral_packet_deform (W := twoPoleWeight u n) hρ hρR hU hUsub hW hα hβ
  have hdefR : (∮ t in C(0, ρ), (1 - p * H t)⁻¹ * t ^ (-(n : ℤ) - 1))
      = (∮ t in C(0, R₀), (1 - p * H t)⁻¹ * t ^ (-(n : ℤ) - 1))
        - 2 * Real.pi * I * dslope (twoPoleWeight u n) α β := by
    rw [hcong ρ hsphρ hρ.le, hcong R₀ hsphR hR₀.le]
    exact hdef
  rw [hcoeff', hdefR, mul_sub,
    show (2 * (Real.pi : ℂ) * I)⁻¹ * (2 * Real.pi * I * dslope (twoPoleWeight u n) α β)
      = dslope (twoPoleWeight u n) α β by field_simp]
  ring

/-- **The remainder is `O(R_0^{-n})`.**  The ML bound on the deformed contour: the denominator's
reciprocal is bounded there by hypothesis, and the weight contributes `R_0^{-n-1}`. -/
theorem norm_outer_coeff_le {R₀ M : ℝ} (hR₀ : 0 < R₀)
    (hbd : ∀ t ∈ Metric.sphere (0 : ℂ) R₀, ‖(1 - p * H t)⁻¹‖ ≤ M) (n : ℕ) :
    ‖(2 * Real.pi * I)⁻¹ * ∮ t in C(0, R₀), (1 - p * H t)⁻¹ * t ^ (-(n : ℤ) - 1)‖
      ≤ M * R₀ ^ (-(n : ℤ)) := by
  have hbd' : ∀ t ∈ Metric.sphere (0 : ℂ) R₀,
      ‖(1 - p * H t)⁻¹ * t ^ (-(n : ℤ) - 1)‖ ≤ M * R₀ ^ (-(n : ℤ) - 1) := by
    intro t ht
    have htn : ‖t‖ = R₀ := by simpa [Complex.dist_eq] using ht
    rw [norm_mul, norm_zpow, htn]
    exact mul_le_mul_of_nonneg_right (hbd t ht) (zpow_nonneg hR₀.le _)
  have hML := circleIntegral.norm_integral_le_of_norm_le_const hR₀.le hbd'
  have h2pi : ‖(2 * (Real.pi : ℂ) * I)⁻¹‖ = (2 * Real.pi)⁻¹ := by
    rw [norm_inv]
    simp [abs_of_pos Real.pi_pos]
  rw [norm_mul, h2pi]
  have hstep : (2 * Real.pi)⁻¹ * (2 * Real.pi * R₀ * (M * R₀ ^ (-(n : ℤ) - 1)))
      = M * R₀ ^ (-(n : ℤ)) := by
    rw [show (-(n : ℤ)) = (-(n : ℤ) - 1) + 1 by ring, zpow_add₀ (ne_of_gt hR₀), zpow_one]
    field_simp
    ring_nf
  calc (2 * Real.pi)⁻¹ * ‖∮ t in C(0, R₀), (1 - p * H t)⁻¹ * t ^ (-(n : ℤ) - 1)‖
      ≤ (2 * Real.pi)⁻¹ * (2 * Real.pi * R₀ * (M * R₀ ^ (-(n : ℤ) - 1))) := by
        refine mul_le_mul_of_nonneg_left hML (by positivity)
    _ = M * R₀ ^ (-(n : ℤ)) := hstep

/-- **`lem:two-pole`, assembled.**  `B_n(p)` differs from the pair's total residue by at most
`M R_0^{-n}`, uniformly in `n`, with `M` the bound on the reciprocal denominator over the outer
circle — the lemma's `O(R_0^{-n})` with its constant exhibited. -/
theorem norm_pencilCoeff_sub_residue_le {ρ R₀ M : ℝ} (hρ : 0 < ρ) (hρR : ρ ≤ R₀)
    {U : Set ℂ} (hU : IsOpen U) (hUsub : Metric.closedBall 0 R₀ \ Metric.ball 0 ρ ⊆ U)
    (hU0 : (0 : ℂ) ∉ U) (huD : DifferentiableOn ℂ u U) (hune : ∀ t ∈ U, u t ≠ 0)
    (hα : ρ < ‖α‖ ∧ ‖α‖ < R₀) (hβ : ρ < ‖β‖ ∧ ‖β‖ < R₀)
    (hH : Differentiable ℂ H) (hHcoeff : ∀ j, taylorCoeff H j = PowerSeries.coeff j (hSeries d))
    (hne : ∀ t ∈ Metric.closedBall (0 : ℂ) ρ, 1 - p * H t ≠ 0)
    (hden : ∀ t, 1 - p * H t = (t - α) * (t - β) * u t)
    (hbd : ∀ t ∈ Metric.sphere (0 : ℂ) R₀, ‖(1 - p * H t)⁻¹‖ ≤ M) (n : ℕ) :
    ‖pencilCoeff p d n + dslope (twoPoleWeight u n) α β‖ ≤ M * R₀ ^ (-(n : ℤ)) := by
  have heq := pencilCoeff_two_pole hρ hρR hU hUsub hU0 huD hune hα hβ hH hHcoeff hne hden n
  have hsimp : (-dslope (twoPoleWeight u n) α β
        + (2 * Real.pi * I)⁻¹ * ∮ t in C(0, R₀), (1 - p * H t)⁻¹ * t ^ (-(n : ℤ) - 1))
      + dslope (twoPoleWeight u n) α β
      = (2 * Real.pi * I)⁻¹ * ∮ t in C(0, R₀), (1 - p * H t)⁻¹ * t ^ (-(n : ℤ) - 1) := by ring
  rw [heq, hsimp]
  exact norm_outer_coeff_le (lt_of_lt_of_le hρ hρR) hbd n

/-! ### Axiom footprint -/

/--
info: 'ExtSinc.pencilCoeff_two_pole' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms pencilCoeff_two_pole

/--
info: 'ExtSinc.norm_outer_coeff_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms norm_outer_coeff_le

/--
info: 'ExtSinc.norm_pencilCoeff_sub_residue_le' depends on axioms: [propext,
Classical.choice,
Quot.sound]
-/
#guard_msgs in
#print axioms norm_pencilCoeff_sub_residue_le

end ExtSinc
