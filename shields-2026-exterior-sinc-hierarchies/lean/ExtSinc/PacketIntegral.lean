/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
-/
import ExtSinc.PacketWeight

/-!
# The packet integral, through the collision

Formalizes the residue evaluation that the collision case of §6
`thm:exterior-cluster` of `../shields-2026-exterior-sinc-hierarchies.tex` needs at one packet:
the weighted integral of `H/(f - c)` over a contour enclosing exactly two solutions of
`f(t) = c` is
\[
  \oint \frac{H(t)}{f(t)-c}\,dt = 2\pi i\;\mathrm{dslope}\Bigl(\frac Hu\Bigr)(\xi_-,\xi_+),
\]
the first divided difference of `H/u` on the packet.  `ClusterResidue` evaluates such an
integral as a sum of residues at *simple* poles, which is what the collision breaks; the form
above never separates the two.

**The identity holds on both sides of the collision, and it is one statement, not two.**  When
the solutions are distinct, partial fractions splits the integrand into two simple poles and
Cauchy's integral formula evaluates each; the divided difference is what the two residues sum
to.  When they have collided, `f - c = (t-σ)²u` and the same integral is Cauchy's formula *for
the derivative*, which is exactly what `dslope` fills in at coincident nodes.  So no hypothesis
that the two solutions are distinct appears, and the right-hand side is continuous through the
collision by construction rather than by a limit.

## Main results

* `circleIntegral_div_packet_of_ne` — the distinct case, by partial fractions.
* `circleIntegral_div_packet_of_eq` — the coalesced case, by Cauchy's formula for the
  derivative.
* `circleIntegral_div_packet` — **both at once**, with no distinctness hypothesis.

What the collision case of `thm:exterior-cluster` still needs beyond this is the *deformation*.
`ClusterResidue.circleIntegral_zpow_deform` moves one slot's contour past a set of simple poles
by subtracting one principal part `b_i/(z - a_i)` per pole, and a packet's principal part is not
of that shape; replacing it means subtracting a Hermite principal part per packet and rebuilding
`circleIntegralPow_cluster_split` on top.  The amplitude that split produces is separately
collision-safe — `ClusterDiscriminant.prod_deriv_eq` evaluates its residue--Vandermonde weight in
a form carrying no difference of nodes — so the deformation is what remains.

Sorry-free.
-/

open Complex Filter Metric Set Topology

namespace ExtSinc

variable {z₀ : ℂ} {R : ℝ} {f H u : ℂ → ℂ} {c : ℂ} {a : ℕ → ℂ}

/-! ### The quotient `H/u` is differentiable where the cofactor is nonzero -/

private theorem isOpen_cofactor_ne (hu : Differentiable ℂ u) :
    IsOpen {t : ℂ | u t ≠ 0} :=
  isOpen_compl_singleton.preimage hu.continuous

private theorem closedBall_subset_cofactor_ne
    (hfac : FactoredOn (fun t => f t - c) z₀ R 2 a u) :
    Metric.closedBall z₀ R ⊆ {t : ℂ | u t ≠ 0} :=
  fun t ht => hfac.ne_zero t ht

private theorem differentiableOn_div_cofactor (hH : Differentiable ℂ H)
    (hu : Differentiable ℂ u) :
    DifferentiableOn ℂ (fun t => H t / u t) {t : ℂ | u t ≠ 0} :=
  fun t ht => ((hH t).div (hu t) ht).differentiableWithinAt

private theorem analyticOnNhd_div_cofactor (hH : Differentiable ℂ H) (hu : Differentiable ℂ u)
    (hfac : FactoredOn (fun t => f t - c) z₀ R 2 a u) :
    AnalyticOnNhd ℂ (fun t => H t / u t) (Metric.closedBall z₀ R) := fun t ht =>
  (hH.analyticAt t).div (hu.analyticAt t) (hfac.ne_zero t ht)

/-! ### The packet factorization, unfolded -/

private theorem packet_eq (hfac : FactoredOn (fun t => f t - c) z₀ R 2 a u) (t : ℂ) :
    f t - c = (t - a 0) * (t - a 1) * u t := by
  have h := hfac.eq t
  rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_zero, one_mul] at h
  exact h

private theorem sub_ne_zero_on_sphere (hfac : FactoredOn (fun t => f t - c) z₀ R 2 a u)
    {t : ℂ} (ht : t ∈ Metric.sphere z₀ R) {j : ℕ} (hj : j < 2) : t - a j ≠ 0 := by
  intro h0
  rw [sub_eq_zero] at h0
  rw [h0] at ht
  exact absurd (Metric.mem_sphere.mp ht) (ne_of_lt (Metric.mem_ball.mp (hfac.mem_ball j hj)))

/-! ### The two solutions distinct: partial fractions -/

/-- **The packet integral when the two solutions are distinct.**  Partial fractions splits the
integrand into two simple poles, and Cauchy's integral formula evaluates each. -/
theorem circleIntegral_div_packet_of_ne (hR : 0 < R) (hH : Differentiable ℂ H)
    (hu : Differentiable ℂ u) (hfac : FactoredOn (fun t => f t - c) z₀ R 2 a u)
    (hne : a 0 ≠ a 1) :
    (∮ t in C(z₀, R), H t / (f t - c))
      = (2 * Real.pi * I) * dslope (fun t => H t / u t) (a 1) (a 0) := by
  have hsub : a 0 - a 1 ≠ 0 := sub_ne_zero.mpr hne
  have hgan : AnalyticOnNhd ℂ (fun t => H t / u t) (Metric.closedBall z₀ R) :=
    analyticOnNhd_div_cofactor hH hu hfac
  have hsplit : Set.EqOn (fun t => H t / (f t - c))
      (fun t => (a 0 - a 1)⁻¹ * (H t / u t * (t - a 0)⁻¹)
        - (a 0 - a 1)⁻¹ * (H t / u t * (t - a 1)⁻¹)) (Metric.sphere z₀ R) := by
    intro t ht
    have h0 : t - a 0 ≠ 0 := sub_ne_zero_on_sphere hfac ht (by omega)
    have h1 : t - a 1 ≠ 0 := sub_ne_zero_on_sphere hfac ht (by omega)
    have hut : u t ≠ 0 := hfac.ne_zero t (Metric.sphere_subset_closedBall ht)
    change H t / (f t - c) = _
    rw [packet_eq hfac t]
    field_simp
    ring
  have hint : ∀ j : ℕ, j < 2 →
      CircleIntegrable (fun t => (a 0 - a 1)⁻¹ * (H t / u t * (t - a j)⁻¹)) z₀ R := by
    intro j hj
    refine ContinuousOn.circleIntegrable hR.le (continuousOn_const.mul ?_)
    refine (hgan.continuousOn.mono Metric.sphere_subset_closedBall).mul ?_
    exact (continuousOn_id.sub continuousOn_const).inv₀
      fun t ht => sub_ne_zero_on_sphere hfac ht hj
  rw [circleIntegral.integral_congr hR.le hsplit,
    circleIntegral.integral_sub (hint 0 (by omega)) (hint 1 (by omega)),
    circleIntegral.integral_const_mul, circleIntegral.integral_const_mul,
    circleIntegral_weight_sub_inv _ hgan (hfac.mem_ball 0 (by omega)),
    circleIntegral_weight_sub_inv _ hgan (hfac.mem_ball 1 (by omega)),
    ← packet_omit_one_dslope (fun t => H t / u t) (a 0) (a 1) hne]
  field_simp

/-! ### The two solutions coalesced: Cauchy's formula for the derivative -/

/-- **The packet integral at the collision.**  With `f - c = (t-σ)²u` the integral is Cauchy's
formula for the derivative of `H/u`, which is exactly what `dslope` fills in at coincident
nodes. -/
theorem circleIntegral_div_packet_of_eq (hR : 0 < R) (hH : Differentiable ℂ H)
    (hu : Differentiable ℂ u) (hfac : FactoredOn (fun t => f t - c) z₀ R 2 a u)
    (heq : a 0 = a 1) :
    (∮ t in C(z₀, R), H t / (f t - c))
      = (2 * Real.pi * I) * dslope (fun t => H t / u t) (a 1) (a 0) := by
  have hcong : Set.EqOn (fun t => H t / (f t - c))
      (fun t => ((t - a 0) ^ 2)⁻¹ • (H t / u t)) (Metric.sphere z₀ R) := by
    intro t ht
    have h0 : t - a 0 ≠ 0 := sub_ne_zero_on_sphere hfac ht (by omega)
    have hut : u t ≠ 0 := hfac.ne_zero t (Metric.sphere_subset_closedBall ht)
    change H t / (f t - c) = ((t - a 0) ^ 2)⁻¹ • (H t / u t)
    rw [packet_eq hfac t, ← heq, smul_eq_mul]
    field_simp
  have hcauchy := Complex.two_pi_I_inv_smul_circleIntegral_sub_sq_inv_smul_of_differentiable
    (U := {t : ℂ | u t ≠ 0}) (isOpen_cofactor_ne hu) (closedBall_subset_cofactor_ne hfac)
    (differentiableOn_div_cofactor hH hu) (hfac.mem_ball 0 (by omega))
  have h2pi : (2 * (Real.pi : ℂ) * I) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  rw [circleIntegral.integral_congr hR.le hcong, ← heq, dslope_same]
  rw [smul_eq_mul] at hcauchy
  rw [← hcauchy]
  field_simp

/-! ### Both at once -/

/-- **Paper §6, the packet integral.**  A weighted integral over a packet carrying two solutions
of `f(t) = c` is `2πi` times the first divided difference of `H/u` on them, whether or not the
two solutions have collided.  This is the collision-safe form of a residue evaluation: nothing
in the statement separates the two poles, so nothing blows up when they merge. -/
theorem circleIntegral_div_packet (hR : 0 < R) (hH : Differentiable ℂ H)
    (hu : Differentiable ℂ u) (hfac : FactoredOn (fun t => f t - c) z₀ R 2 a u) :
    (∮ t in C(z₀, R), H t / (f t - c))
      = (2 * Real.pi * I) * dslope (fun t => H t / u t) (a 1) (a 0) := by
  rcases eq_or_ne (a 0) (a 1) with heq | hne
  · exact circleIntegral_div_packet_of_eq hR hH hu hfac heq
  · exact circleIntegral_div_packet_of_ne hR hH hu hfac hne

/-! ### Axiom footprint -/

/--
info: 'ExtSinc.circleIntegral_div_packet_of_ne' depends on axioms: [propext,
Classical.choice,
Quot.sound]
-/
#guard_msgs in
#print axioms circleIntegral_div_packet_of_ne

/--
info: 'ExtSinc.circleIntegral_div_packet_of_eq' depends on axioms: [propext,
Classical.choice,
Quot.sound]
-/
#guard_msgs in
#print axioms circleIntegral_div_packet_of_eq

/--
info: 'ExtSinc.circleIntegral_div_packet' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms circleIntegral_div_packet

end ExtSinc
