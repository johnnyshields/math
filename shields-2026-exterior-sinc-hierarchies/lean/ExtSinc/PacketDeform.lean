/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
-/
import ExtSinc.PacketIntegral

/-!
# Deforming a contour past a packet

`ResidueDeform` moves a contour outward past a cluster of **simple** poles, by subtracting one
principal part `b_i/(z - a_i)` per pole and filling the removable singularities.  That is what the
collision breaks: when two solutions merge there is no such decomposition, and the residues `b_i`
blow up individually while their contribution stays finite.

This module supplies the replacement for one packet.  The mechanism is the same — subtract a
principal part, leave a regular remainder, apply Cauchy--Goursat on the annulus — but the
principal part is the **Hermite interpolant** of the numerator at the two nodes rather than a sum
of simple ones, and the remainder is the **second divided difference**:
\[
  W(z)=\underbrace{W(\alpha)+(z-\alpha)[\alpha,\beta]W}_{\text{principal}}
       +(z-\alpha)(z-\beta)\,[\alpha,\beta,z]W .
\]
That identity is `packet_newton`, and it holds pointwise with no hypotheses at all — `dslope` is
the divided difference with the coincident case filled in, so the decomposition never divides by
`α - β`.  Dividing through by `(z-\alpha)(z-\beta)`, the remainder is holomorphic wherever `W` is,
including at the nodes, and the principal part is a rational function whose two circle integrals
are computed by `PacketIntegral.circleIntegral_div_packet`, which is itself collision-safe.

The conclusion, `circleIntegral_packet_deform`, therefore carries **no distinctness hypothesis**:
moving the contour from `|z| = ρ` out to `|z| = R` past a packet costs `2πi[α,β]W`, whether the
two solutions are distinct or have merged.  Against a monomial weight it is
`circleIntegral_zpow_deform_packet`, which is the shape every slot of the expanded staircase
integral takes and the collision-safe counterpart of
`ClusterResidue.circleIntegral_zpow_deform`.

## Main results

* `packet_newton` — the two-node Newton form, hypothesis-free.
* `analyticOnNhd_dslope`, `analyticOnNhd_packetQuot` — the remainder is holomorphic across the
  nodes.
* `dslope_packetInterp` — the principal part's own divided difference is `[α,β]W`.
* `circleIntegral_packet_deform` — **the deformation**, no distinctness hypothesis.
* `circleIntegral_zpow_deform_packet` — the same against a monomial weight.

Sorry-free.
-/

open scoped Real
open Complex Filter Metric Set Topology

namespace ExtSinc

variable {W : ℂ → ℂ} {α β : ℂ}

/-! ### The two-node Newton form -/

/-- The Hermite interpolant of `W` at the packet `{α, β}`: the degree-one polynomial agreeing
with `W` at both nodes, and tangent to it when they coincide.  `dslope` supplies the coincident
case, so no distinctness enters. -/
noncomputable def packetInterp (W : ℂ → ℂ) (α β : ℂ) : ℂ → ℂ :=
  fun z => W α + (z - α) * dslope W α β

/-- The second divided difference `[α, β, z]W`, as a function of `z`. -/
noncomputable def packetQuot (W : ℂ → ℂ) (α β : ℂ) : ℂ → ℂ :=
  dslope (dslope W α) β

/-- **The two-node Newton form.**  Holds at every point, for every function, with no
distinctness and no regularity hypothesis: each step is one application of
`sub_smul_dslope`. -/
theorem packet_newton (W : ℂ → ℂ) (α β z : ℂ) :
    W z = packetInterp W α β z + (z - α) * (z - β) * packetQuot W α β z := by
  have h1 : (z - α) * dslope W α z = W z - W α := by
    simpa [smul_eq_mul] using sub_smul_dslope W α z
  have h2 : (z - β) * dslope (dslope W α) β z = dslope W α z - dslope W α β := by
    simpa [smul_eq_mul] using sub_smul_dslope (dslope W α) β z
  simp only [packetInterp, packetQuot]
  linear_combination -h1 - (z - α) * h2

/-- Away from the nodes the Newton form is a decomposition of the integrand. -/
theorem packet_split (W : ℂ → ℂ) (α β : ℂ) {z : ℂ} (hα : z - α ≠ 0) (hβ : z - β ≠ 0) :
    W z / ((z - α) * (z - β))
      = packetInterp W α β z / ((z - α) * (z - β)) + packetQuot W α β z := by
  rw [packet_newton W α β z]
  field_simp

/-- The principal part's own divided difference on the packet is `[α, β]W`, which is what makes
the deformation's cost the divided difference of `W` itself. -/
theorem dslope_packetInterp (W : ℂ → ℂ) (α β : ℂ) :
    dslope (packetInterp W α β) β α = dslope W α β := by
  rcases eq_or_ne α β with rfl | hne
  · rw [dslope_same]
    have h0 : HasDerivAt (fun z : ℂ => W α + (z - α) * dslope W α α) (1 * dslope W α α) α :=
      (((hasDerivAt_id α).sub_const α).mul_const (dslope W α α)).const_add (W α)
    rw [one_mul] at h0
    exact h0.deriv
  · rw [dslope_of_ne _ hne, slope_def_field]
    simp only [packetInterp, sub_self, zero_mul, add_zero]
    field_simp
    ring

/-! ### The remainder is holomorphic across the nodes -/

/-- `dslope f a` is analytic wherever `f` is, the node included — where the power series of `f`
shifts down by one. -/
theorem analyticOnNhd_dslope {s : Set ℂ} (hs : IsOpen s) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f s) {a : ℂ} (ha : a ∈ s) :
    AnalyticOnNhd ℂ (dslope f a) s := by
  intro z hz
  rcases eq_or_ne z a with rfl | hne
  · obtain ⟨p, hp⟩ := hf.analyticAt (hs.mem_nhds ha)
    exact ⟨p.fslope, hp.has_fpower_series_dslope_fslope⟩
  · have hopen : IsOpen (s \ {a}) := hs.sdiff isClosed_singleton
    have hdiff : DifferentiableOn ℂ (dslope f a) (s \ {a}) := by
      intro w hw
      have hwa : w ≠ a := by simpa using hw.2
      exact ((differentiableAt_dslope_of_ne hwa).mpr
        (hf.differentiableAt (hs.mem_nhds hw.1))).differentiableWithinAt
    exact hdiff.analyticAt (hopen.mem_nhds ⟨hz, by simpa using hne⟩)

/-- The second divided difference is analytic on any open set carrying `W` and both nodes. -/
theorem analyticOnNhd_packetQuot {s : Set ℂ} (hs : IsOpen s) (hW : DifferentiableOn ℂ W s)
    (hα : α ∈ s) (hβ : β ∈ s) : AnalyticOnNhd ℂ (packetQuot W α β) s :=
  analyticOnNhd_dslope hs (analyticOnNhd_dslope hs hW hα).differentiableOn hβ

/-! ### The deformation -/

private theorem mem_annulus_of_norm {ρ R : ℝ} {w : ℂ} (h : ρ < ‖w‖ ∧ ‖w‖ < R) :
    w ∈ Metric.closedBall (0 : ℂ) R \ Metric.ball 0 ρ := by
  constructor
  · simp only [mem_closedBall, dist_zero_right]; exact h.2.le
  · simp only [mem_ball, dist_zero_right, not_lt]; exact h.1.le

private theorem sub_ne_zero_of_sphere {r : ℝ} {w z : ℂ} (hz : z ∈ Metric.sphere (0 : ℂ) r)
    (hw : ‖w‖ ≠ r) : z - w ≠ 0 := by
  intro h0
  rw [sub_eq_zero] at h0
  exact hw (by rw [← h0]; simpa [Complex.dist_eq] using hz)

/-- **Deforming a contour outward past a packet.**  The two solutions need not be distinct: the
cost is `2πi` times the first divided difference of the numerator on the packet, which `dslope`
defines on both sides of the collision.

`ClusterResidue.circleIntegral_zpow_deform` is the corresponding statement for a set of simple
poles; it subtracts one principal part per pole and cannot be applied when two merge. -/
theorem circleIntegral_packet_deform {ρ R : ℝ} (hρ : 0 < ρ) (hρR : ρ ≤ R) {U : Set ℂ}
    (hU : IsOpen U) (hUsub : Metric.closedBall 0 R \ Metric.ball 0 ρ ⊆ U)
    (hW : DifferentiableOn ℂ W U)
    (hα : ρ < ‖α‖ ∧ ‖α‖ < R) (hβ : ρ < ‖β‖ ∧ ‖β‖ < R) :
    (∮ z in C(0, ρ), W z / ((z - α) * (z - β)))
      = (∮ z in C(0, R), W z / ((z - α) * (z - β))) - 2 * π * I * dslope W α β := by
  have hR : 0 < R := lt_of_lt_of_le hρ hρR
  have hαU : α ∈ U := hUsub (mem_annulus_of_norm hα)
  have hβU : β ∈ U := hUsub (mem_annulus_of_norm hβ)
  have hQ : AnalyticOnNhd ℂ (packetQuot W α β) U := analyticOnNhd_packetQuot hU hW hαU hβU
  -- The nodes as a two-element cluster, for `PacketIntegral`.
  set a : ℕ → ℂ := fun j => if j = 0 then α else β with ha
  have ha0 : a 0 = α := by simp [ha]
  have ha1 : a 1 = β := by simp [ha]
  have hfac : FactoredOn (fun t => (t - α) * (t - β) - 0) 0 R 2 a (fun _ => (1 : ℂ)) := by
    refine ⟨fun j hj => ?_, fun _ _ => analyticAt_const, fun _ _ => one_ne_zero, fun z => ?_⟩
    · interval_cases j
      · simpa [ha0, Complex.dist_eq] using hα.2
      · simpa [ha1, Complex.dist_eq] using hβ.2
    · rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_zero, one_mul,
        ha0, ha1]
      ring
  -- The principal part, on the outer circle.
  have hinterp : (∮ z in C(0, R), packetInterp W α β z / ((z - α) * (z - β)))
      = 2 * π * I * dslope W α β := by
    have hH : Differentiable ℂ (packetInterp W α β) := by
      unfold packetInterp; fun_prop
    have h := circleIntegral_div_packet (H := packetInterp W α β) (u := fun _ => (1 : ℂ))
      hR hH (by fun_prop) hfac
    rw [ha0, ha1] at h
    have hcong : (∮ z in C(0, R), packetInterp W α β z / ((z - α) * (z - β)))
        = ∮ z in C(0, R), packetInterp W α β z / ((z - α) * (z - β) - 0) :=
      circleIntegral.integral_congr hR.le fun z _ => by rw [sub_zero]
    rw [hcong, h]
    congr 1
    have : (fun t => packetInterp W α β t / (1 : ℂ)) = packetInterp W α β := by
      funext t; rw [div_one]
    rw [this, dslope_packetInterp]
  -- The principal part, on the inner circle: both poles are outside it.
  have hinner : (∮ z in C(0, ρ), packetInterp W α β z / ((z - α) * (z - β))) = 0 := by
    have hne : ∀ z ∈ Metric.closedBall (0 : ℂ) ρ, (z - α) * (z - β) ≠ 0 := by
      intro z hz
      have hzn : ‖z‖ ≤ ρ := by simpa [Complex.dist_eq] using hz
      exact mul_ne_zero
        (fun h0 => absurd (by rw [← sub_eq_zero.mp h0]; exact hzn) (not_le.mpr hα.1))
        (fun h0 => absurd (by rw [← sub_eq_zero.mp h0]; exact hzn) (not_le.mpr hβ.1))
    have hH : Differentiable ℂ (packetInterp W α β) := by unfold packetInterp; fun_prop
    refine Complex.circleIntegral_eq_zero_of_differentiable_on_off_countable hρ.le
      Set.countable_empty ?_ ?_
    · exact hH.continuous.continuousOn.div
        ((continuousOn_id.sub continuousOn_const).mul (continuousOn_id.sub continuousOn_const)) hne
    · intro z hz
      exact (hH z).div (((differentiableAt_id.sub_const α)).mul (differentiableAt_id.sub_const β))
        (hne z (Metric.ball_subset_closedBall hz.1))
  -- The remainder moves freely between the circles.
  have hquot : (∮ z in C(0, R), packetQuot W α β z) = ∮ z in C(0, ρ), packetQuot W α β z := by
    refine Complex.circleIntegral_eq_of_differentiable_on_annulus_off_countable hρ hρR
      Set.countable_empty ((hQ.mono hUsub).continuousOn) fun z hz => ?_
    refine (hQ z (hUsub ⟨Metric.ball_subset_closedBall hz.1.1, ?_⟩)).differentiableAt
    exact fun hb => hz.1.2 (Metric.ball_subset_closedBall hb)
  -- Integrability of the two pieces on each circle.
  have hintP : ∀ r : ℝ, 0 < r → (∀ z ∈ Metric.sphere (0 : ℂ) r, (z - α) * (z - β) ≠ 0) →
      CircleIntegrable (fun z => packetInterp W α β z / ((z - α) * (z - β))) 0 r := by
    intro r hr hne
    have hH : Differentiable ℂ (packetInterp W α β) := by unfold packetInterp; fun_prop
    exact ContinuousOn.circleIntegrable hr.le (hH.continuous.continuousOn.div
      ((continuousOn_id.sub continuousOn_const).mul (continuousOn_id.sub continuousOn_const)) hne)
  have hintQ : ∀ r : ℝ, 0 < r → Metric.sphere (0 : ℂ) r ⊆ U →
      CircleIntegrable (packetQuot W α β) 0 r :=
    fun r hr hsub => ContinuousOn.circleIntegrable hr.le ((hQ.mono hsub).continuousOn)
  have hsphρ : Metric.sphere (0 : ℂ) ρ ⊆ U := by
    intro z hz
    have hzn : ‖z‖ = ρ := by simpa [Complex.dist_eq] using hz
    refine hUsub ⟨?_, ?_⟩
    · simp only [mem_closedBall, dist_zero_right, hzn]; exact hρR
    · simp only [mem_ball, dist_zero_right, hzn]; exact lt_irrefl ρ
  have hsphR : Metric.sphere (0 : ℂ) R ⊆ U := by
    intro z hz
    have hzn : ‖z‖ = R := by simpa [Complex.dist_eq] using hz
    refine hUsub ⟨?_, ?_⟩
    · simp only [mem_closedBall, dist_zero_right, hzn]; exact le_rfl
    · simp only [mem_ball, dist_zero_right, hzn, not_lt]; exact hρR
  have hneρ : ∀ z ∈ Metric.sphere (0 : ℂ) ρ, (z - α) * (z - β) ≠ 0 := fun z hz =>
    mul_ne_zero (sub_ne_zero_of_sphere hz (ne_of_gt hα.1))
      (sub_ne_zero_of_sphere hz (ne_of_gt hβ.1))
  have hneR : ∀ z ∈ Metric.sphere (0 : ℂ) R, (z - α) * (z - β) ≠ 0 := fun z hz =>
    mul_ne_zero (sub_ne_zero_of_sphere hz (ne_of_lt hα.2))
      (sub_ne_zero_of_sphere hz (ne_of_lt hβ.2))
  -- Split each integral and assemble.
  have hsplitρ : (∮ z in C(0, ρ), W z / ((z - α) * (z - β)))
      = (∮ z in C(0, ρ), packetInterp W α β z / ((z - α) * (z - β)))
        + ∮ z in C(0, ρ), packetQuot W α β z := by
    rw [← circleIntegral.integral_add (hintP ρ hρ hneρ) (hintQ ρ hρ hsphρ)]
    exact circleIntegral.integral_congr hρ.le fun z hz =>
      packet_split W α β (sub_ne_zero_of_sphere hz (ne_of_gt hα.1))
        (sub_ne_zero_of_sphere hz (ne_of_gt hβ.1))
  have hsplitR : (∮ z in C(0, R), W z / ((z - α) * (z - β)))
      = (∮ z in C(0, R), packetInterp W α β z / ((z - α) * (z - β)))
        + ∮ z in C(0, R), packetQuot W α β z := by
    rw [← circleIntegral.integral_add (hintP R hR hneR) (hintQ R hR hsphR)]
    exact circleIntegral.integral_congr hR.le fun z hz =>
      packet_split W α β (sub_ne_zero_of_sphere hz (ne_of_lt hα.2))
        (sub_ne_zero_of_sphere hz (ne_of_lt hβ.2))
  rw [hsplitρ, hsplitR, hinner, hinterp, ← hquot]
  ring

/-- **The deformation against a monomial weight**, the shape every slot of the expanded staircase
integral takes.  The weight is regular on the closed annulus, so it multiplies the packet's
divided difference exactly as it multiplies a residue in the simple-pole case. -/
theorem circleIntegral_zpow_deform_packet {ρ R : ℝ} (hρ : 0 < ρ) (hρR : ρ ≤ R) {U : Set ℂ}
    (hU : IsOpen U) (hUsub : Metric.closedBall 0 R \ Metric.ball 0 ρ ⊆ U) (hU0 : (0 : ℂ) ∉ U)
    {V : ℂ → ℂ} (hV : DifferentiableOn ℂ V U)
    (hα : ρ < ‖α‖ ∧ ‖α‖ < R) (hβ : ρ < ‖β‖ ∧ ‖β‖ < R) (m : ℤ) :
    (∮ z in C(0, ρ), V z * z ^ m / ((z - α) * (z - β)))
      = (∮ z in C(0, R), V z * z ^ m / ((z - α) * (z - β)))
        - 2 * π * I * dslope (fun z => V z * z ^ m) α β := by
  refine circleIntegral_packet_deform hρ hρR hU hUsub ?_ hα hβ
  exact hV.mul fun z hz =>
    (differentiableAt_id.zpow (Or.inl fun h0 => hU0 (h0 ▸ hz))).differentiableWithinAt

/-! ### Axiom footprint -/

/--
info: 'ExtSinc.packet_newton' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms packet_newton

/--
info: 'ExtSinc.analyticOnNhd_packetQuot' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms analyticOnNhd_packetQuot

/--
info: 'ExtSinc.circleIntegral_packet_deform' depends on axioms: [propext,
Classical.choice,
Quot.sound]
-/
#guard_msgs in
#print axioms circleIntegral_packet_deform

/--
info: 'ExtSinc.circleIntegral_zpow_deform_packet' depends on axioms: [propext,
Classical.choice,
Quot.sound]
-/
#guard_msgs in
#print axioms circleIntegral_zpow_deform_packet

end ExtSinc
