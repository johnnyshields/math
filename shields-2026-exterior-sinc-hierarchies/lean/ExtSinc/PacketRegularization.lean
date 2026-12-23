/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
-/
import ExtSinc.ClusterUniform
import ExtSinc.NestedCount
import ExtSinc.PacketSum

/-!
# Confluence facts for a two-solution packet

Formalizes `../shields-2026-exterior-sinc-hierarchies.tex`, §6 `lem:packet-regularization`,
clauses (ii) and (iii): the local normal form at a packet carrying two solutions of `f(t) = c`,
and the geometric bound that transfers from a circle to the disk and to the derivative.

**(ii) is the analytic step `PacketSum` names and leaves open.**  `PacketSum.packet_omit_one`
proves `eq:packet-omit-one` over any field *given* `eq:packet-residue-derivative`,
\[
  f'(\xi_+) = u(\xi_+)(\xi_+-\xi_-),\qquad f'(\xi_-) = u(\xi_-)(\xi_--\xi_+),
\]
and records that deriving those two from the factorization is what remains.  They come from
`ArgumentPrinciple.exists_factoredOn`, which already writes `f(t) - c = u(t)(t-\xi_+)(t-\xi_-)`
with `u` analytic and zero-free on the closed disk — no coalescence hypothesis needed — followed
by one differentiation.  `eq:packet-discriminant` is then algebra, and at a coalesced packet the
same differentiation gives `f'(σ) = 0` and `f''(σ) = 2u(σ)`, so `f''(σ) ≠ 0` is exactly
zero-freeness of the cofactor.

**(iii) is the maximum principle and a Cauchy estimate.**  A holomorphic function bounded by
`Cq^n` on the bounding circle is bounded by `Cq^n` on the disk, and its derivative on the
concentric disk of radius `ρ` is bounded by `Cq^n/(R-ρ)` — sharper than the paper's
`R(R-ρ)^{-2}Cq^n`, and the paper's bound follows.

## Main results

* `deriv_eq_cofactor_mul_sub`, `deriv_eq_cofactor_mul_sub'` —
  **`eq:packet-residue-derivative`**, the hypothesis `PacketSum` takes.
* `packet_discriminant_of_factoredOn` — **`eq:packet-discriminant`**.
* `packet_omit_one_of_factoredOn` — **`eq:packet-omit-one`** with its hypotheses discharged.
* `deriv_eq_zero_of_double`, `second_deriv_eq_two_mul` — the coalesced case: `f'(σ) = 0`,
  `f''(σ) = 2u(σ) ≠ 0`.
* `norm_le_of_norm_le_on_sphere`, `norm_deriv_le_of_norm_le_on_sphere`,
  `norm_deriv_le_paper_bound` — **clause (iii)**.

What clause (i) needs — that the symmetric weight `𝒱(c) = Δ(S(c))²/∏f'(t)` extends
holomorphically in `c` — is not here.  It runs on `eq:packet-power-sums`, a contour integral in
`t` differentiated in the parameter `c`, and that differentiation under the integral sign is the
piece still missing.

Sorry-free.
-/

open Complex Filter Metric Set Topology

namespace ExtSinc

/-! ### The local normal form at a two-solution packet -/

variable {F : ℂ → ℂ} {c : ℂ} {R : ℝ} {a : ℕ → ℂ} {u : ℂ → ℂ}

/-- **The derivative at a displayed root of a two-root factorization.**  Differentiating
`F = (t - a₀)(t - a₁)u` at `a₀` leaves one surviving term. -/
theorem deriv_eq_cofactor_mul_sub (h : FactoredOn F c R 2 a u) (hu : Differentiable ℂ u) :
    deriv F (a 0) = u (a 0) * (a 0 - a 1) := by
  have hFeq : F = fun t => (t - a 0) * ((t - a 1) * u t) := by
    funext t
    rw [h.eq t, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_zero]
    ring
  have h1 : HasDerivAt (fun t : ℂ => t - a 0) 1 (a 0) := (hasDerivAt_id' (x := a 0)).sub_const _
  have h2 : HasDerivAt (fun t : ℂ => (t - a 1) * u t)
      (1 * u (a 0) + (a 0 - a 1) * deriv u (a 0)) (a 0) :=
    ((hasDerivAt_id' (x := a 0)).sub_const _).fun_mul (hu (a 0)).hasDerivAt
  have h3 := h1.fun_mul h2
  rw [hFeq, h3.deriv]
  ring

/-- The same at the other root. -/
theorem deriv_eq_cofactor_mul_sub' (h : FactoredOn F c R 2 a u) (hu : Differentiable ℂ u) :
    deriv F (a 1) = u (a 1) * (a 1 - a 0) := by
  have hFeq : F = fun t => (t - a 1) * ((t - a 0) * u t) := by
    funext t
    rw [h.eq t, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_zero]
    ring
  have h1 : HasDerivAt (fun t : ℂ => t - a 1) 1 (a 1) := (hasDerivAt_id' (x := a 1)).sub_const _
  have h2 : HasDerivAt (fun t : ℂ => (t - a 0) * u t)
      (1 * u (a 1) + (a 1 - a 0) * deriv u (a 1)) (a 1) :=
    ((hasDerivAt_id' (x := a 1)).sub_const _).fun_mul (hu (a 1)).hasDerivAt
  have h3 := h1.fun_mul h2
  rw [hFeq, h3.deriv]
  ring

/-- **Paper §6 `eq:packet-discriminant`.**  The discriminant weight of a two-solution packet is
`-1/(u(ξ₊)u(ξ₋))`, which stays finite and nonzero as the two solutions coalesce — where the
naive expression is `0/0`. -/
theorem packet_discriminant_of_factoredOn (h : FactoredOn F c R 2 a u) (hu : Differentiable ℂ u)
    (hne : a 0 ≠ a 1) (hR : a 0 ∈ Metric.closedBall c R) (hR' : a 1 ∈ Metric.closedBall c R) :
    (a 0 - a 1) ^ 2 / (deriv F (a 0) * deriv F (a 1)) = -(1 / (u (a 0) * u (a 1))) := by
  have hu0 : u (a 0) ≠ 0 := h.ne_zero _ hR
  have hu1 : u (a 1) ≠ 0 := h.ne_zero _ hR'
  have hsub : a 0 - a 1 ≠ 0 := sub_ne_zero.mpr hne
  rw [deriv_eq_cofactor_mul_sub h hu, deriv_eq_cofactor_mul_sub' h hu]
  field_simp
  ring

/-- **Paper §6 `eq:packet-omit-one`.**  The two-term residue sum is the divided difference of
`H/u` on the packet — an expression with no `f'` in it, and so no `0/0` at coalescence. -/
theorem packet_omit_one_of_factoredOn (h : FactoredOn F c R 2 a u) (hu : Differentiable ℂ u)
    (hne : a 0 ≠ a 1) (hR : a 0 ∈ Metric.closedBall c R) (hR' : a 1 ∈ Metric.closedBall c R)
    (H : ℂ → ℂ) :
    H (a 0) / deriv F (a 0) + H (a 1) / deriv F (a 1)
      = dslope (fun t => H t / u t) (a 1) (a 0) :=
  packet_omit_one_eq_dslope H u (deriv F (a 0)) (deriv F (a 1)) (a 0) (a 1) hne
    (h.ne_zero _ hR) (h.ne_zero _ hR')
    (deriv_eq_cofactor_mul_sub h hu) (deriv_eq_cofactor_mul_sub' h hu)

/-! ### The coalesced packet

At `c = c_∗` the two solutions have merged, so the factorization displays `σ` twice.  The order
is then exactly two, which is what `f''(σ) ≠ 0` says. -/

/-- At a coalesced packet the derivative vanishes. -/
theorem deriv_eq_zero_of_double {σ : ℂ} (h : FactoredOn F c R 2 (fun _ => σ) u)
    (hu : Differentiable ℂ u) : deriv F σ = 0 := by
  have := deriv_eq_cofactor_mul_sub h hu
  simpa using this

/-- **Paper §6 `lem:packet-regularization` (ii).**  At a coalesced packet `f''(σ) = 2u(σ)`, so
`f''(σ) ≠ 0` is exactly zero-freeness of the cofactor — which the factorization already
carries. -/
theorem second_deriv_eq_two_mul {σ : ℂ} (h : FactoredOn F c R 2 (fun _ => σ) u)
    (hu : Differentiable ℂ u) (hu' : Differentiable ℂ (deriv u)) :
    deriv (deriv F) σ = 2 * u σ := by
  have hFeq : F = fun t => (t - σ) ^ 2 * u t := by
    funext t
    rw [h.eq t, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_zero]
    ring
  have hd1 : deriv F = fun t : ℂ => 2 * (t - σ) * u t + (t - σ) ^ 2 * deriv u t := by
    funext t
    have hd := (((hasDerivAt_id' (x := t)).sub_const σ).fun_pow 2).fun_mul (hu t).hasDerivAt
    rw [hFeq, hd.deriv]
    ring
  have hA : HasDerivAt (fun t : ℂ => (2 : ℂ) * (t - σ)) ((2 : ℂ) * 1) σ :=
    ((hasDerivAt_id' (x := σ)).sub_const _).const_mul (2 : ℂ)
  have hB := hA.fun_mul (hu σ).hasDerivAt
  have hC := ((hasDerivAt_id' (x := σ)).sub_const σ).fun_pow 2
  have hD := hC.fun_mul (hu' σ).hasDerivAt
  rw [hd1, (hB.fun_add hD).deriv]
  simp

/-- At a coalesced packet the second derivative is nonzero. -/
theorem second_deriv_ne_zero_of_double {σ : ℂ} (h : FactoredOn F c R 2 (fun _ => σ) u)
    (hu : Differentiable ℂ u) (hu' : Differentiable ℂ (deriv u))
    (hσ : σ ∈ Metric.closedBall c R) : deriv (deriv F) σ ≠ 0 := by
  rw [second_deriv_eq_two_mul h hu hu']
  exact mul_ne_zero two_ne_zero (h.ne_zero σ hσ)

/-! ### Clause (iii): from the circle to the disk, and to the derivative -/

/-- **Paper §6 `lem:packet-regularization` (iii), first half.**  A geometric bound on the
bounding circle is a geometric bound on the whole disk. -/
theorem norm_le_of_norm_le_on_sphere {g : ℂ → ℂ} {z₀ : ℂ} {r B : ℝ} (hr : 0 < r)
    (hg : DiffContOnCl ℂ g (Metric.ball z₀ r))
    (hB : ∀ w ∈ Metric.sphere z₀ r, ‖g w‖ ≤ B) {z : ℂ} (hz : z ∈ Metric.closedBall z₀ r) :
    ‖g z‖ ≤ B := by
  refine Complex.norm_le_of_forall_mem_frontier_norm_le (isBounded_ball) hg ?_ ?_
  · intro w hw
    exact hB w (by rwa [frontier_ball z₀ (ne_of_gt hr)] at hw)
  · rwa [closure_ball z₀ (ne_of_gt hr)]

/-- **Paper §6 `lem:packet-regularization` (iii), second half**, in the sharper form
`Cq^n/(R-ρ)`: a Cauchy estimate on the disk of radius `R - ‖z - z₀‖` about `z`. -/
theorem norm_deriv_le_of_norm_le_on_sphere {g : ℂ → ℂ} {z₀ : ℂ} {r ρ B : ℝ} (hr : 0 < r)
    (_hρ0 : 0 ≤ ρ) (hρ : ρ < r) (hg : Differentiable ℂ g)
    (hB : ∀ w ∈ Metric.sphere z₀ r, ‖g w‖ ≤ B) {z : ℂ} (hz : z ∈ Metric.closedBall z₀ ρ) :
    ‖deriv g z‖ ≤ B / (r - ρ) := by
  have hzn : ‖z - z₀‖ ≤ ρ := by
    rw [← Complex.dist_eq]
    exact Metric.mem_closedBall.mp hz
  have hpos : 0 < r - ρ := by linarith
  have hdisk : ∀ w ∈ Metric.sphere z (r - ρ), ‖g w‖ ≤ B := by
    intro w hw
    refine norm_le_of_norm_le_on_sphere hr hg.diffContOnCl hB ?_
    rw [Metric.mem_closedBall, Complex.dist_eq]
    have h1 : ‖w - z‖ = r - ρ := by rw [← Complex.dist_eq]; exact Metric.mem_sphere.mp hw
    calc ‖w - z₀‖ = ‖(w - z) + (z - z₀)‖ := by ring_nf
      _ ≤ ‖w - z‖ + ‖z - z₀‖ := norm_add_le _ _
      _ ≤ (r - ρ) + ρ := by rw [h1]; linarith
      _ = r := by ring
  exact Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hpos hg.diffContOnCl hdisk

/-- The paper's stated form, `R(R-ρ)^{-2}`, which the sharper bound implies. -/
theorem norm_deriv_le_paper_bound {g : ℂ → ℂ} {z₀ : ℂ} {r ρ B : ℝ} (hr : 0 < r)
    (hρ0 : 0 ≤ ρ) (hρ : ρ < r) (_hB0 : 0 ≤ B) (hg : Differentiable ℂ g)
    (hB : ∀ w ∈ Metric.sphere z₀ r, ‖g w‖ ≤ B) {z : ℂ} (hz : z ∈ Metric.closedBall z₀ ρ) :
    ‖deriv g z‖ ≤ r * (r - ρ) ^ (-2 : ℤ) * B := by
  have hpos : 0 < r - ρ := by linarith
  have hsharp := norm_deriv_le_of_norm_le_on_sphere hr hρ0 hρ hg hB hz
  have hrw : r * (r - ρ) ^ (-2 : ℤ) * B = (r / (r - ρ)) * (B / (r - ρ)) := by
    rw [zpow_neg, zpow_two]
    field_simp
  rw [hrw]
  have h1 : (1 : ℝ) ≤ r / (r - ρ) := (one_le_div hpos).mpr (by linarith)
  have h2 : 0 ≤ B / (r - ρ) := by positivity
  nlinarith

/-! ### Axiom footprint -/

/--
info: 'ExtSinc.packet_discriminant_of_factoredOn' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms packet_discriminant_of_factoredOn

/--
info: 'ExtSinc.packet_omit_one_of_factoredOn' depends on axioms: [propext,
Classical.choice,
Quot.sound]
-/
#guard_msgs in
#print axioms packet_omit_one_of_factoredOn

/--
info: 'ExtSinc.second_deriv_ne_zero_of_double' depends on axioms: [propext,
Classical.choice,
Quot.sound]
-/
#guard_msgs in
#print axioms second_deriv_ne_zero_of_double

/--
info: 'ExtSinc.norm_le_of_norm_le_on_sphere' depends on axioms: [propext,
Classical.choice,
Quot.sound]
-/
#guard_msgs in
#print axioms norm_le_of_norm_le_on_sphere

/--
info: 'ExtSinc.norm_deriv_le_of_norm_le_on_sphere' depends on axioms: [propext,
Classical.choice,
Quot.sound]
-/
#guard_msgs in
#print axioms norm_deriv_le_of_norm_le_on_sphere

end ExtSinc
