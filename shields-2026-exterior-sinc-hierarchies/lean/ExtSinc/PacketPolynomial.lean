/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
-/
import ExtSinc.LevelHolomorphy
import ExtSinc.WeightedArgument

/-!
# The packet polynomial, and its coefficients as functions of the level

Formalizes the conclusion the proof of `lem:packet-regularization` (i) of
`../shields-2026-exterior-sinc-hierarchies.tex`, §6 draws from `eq:packet-power-sums`: *"the
monic `P_i(t,c) = ∏_{ξ∈S_i(c)}(t-ξ)` has coefficients holomorphic on `𝓑`."*

Two facts combine.  `WeightedArgument.circleIntegral_weight_logDeriv_eq_of_factoredOn` says the
contour integral **is** the power sum of the weight's values on the solutions, with
multiplicity; `LevelHolomorphy.hasDerivAt_circleIntegral_powerSum` says the same integral is
holomorphic in the level.  So the power sums are holomorphic *as functions of `c`* without ever
choosing a branch of the roots — the roots appear only in the evaluation at a fixed level.

For a packet carrying **two** solutions, which is the case §6 needs, Newton's identities are one
line each and no symmetric-function machinery is required:
\[
  e_1=p_1,\qquad e_2=\tfrac12(p_1^2-p_2),\qquad
  (\xi_+-\xi_-)^2 = 2p_2-p_1^2 .
\]
The same two identities at the weight `f'` give `f'(\xi_+)f'(\xi_-)`, so both the numerator and
the denominator of
\(\mathcal V=\Delta(S)^2/\prod f'\) are holomorphic in `c`, and their ratio is
`-1/(u(\xi_+)u(\xi_-))` by `PacketRegularization.packet_discriminant_of_factoredOn`.

## Main results

* `levelPowerSum` — the `ℓ`-th weighted power sum at level `c`, as a contour integral.
* `levelPowerSum_eq_sum` — **`eq:packet-power-sums`**: it is the power sum of the values.
* `differentiableAt_levelPowerSum` — it is holomorphic in the level.
* `packetE1`, `packetE2`, `packetPoly_eq` — the packet polynomial's coefficients, holomorphic,
  with `t² - e₁t + e₂ = (t-ξ₊)(t-ξ₋)`.
* `packetDisc`, `packetDerivProd` — the two halves of `𝒱`, holomorphic.
* `packet_weight_eq` — their ratio is `-1/(u(ξ₊)u(ξ₋))`.

What (i) still needs is that the *ratio* extends holomorphically and zero-free across the
collision level, where both halves vanish.  That is a removable-singularity statement about
`c ↦ u(ξ₊(c),c)u(ξ₋(c),c)`, whose weight depends on the level as well as on the point, so it is
not an instance of `levelPowerSum`.

Sorry-free.
-/

open Complex Filter Metric Set

namespace ExtSinc

/-! ### The weighted power sums at a level -/

/-- The `ℓ`-th power sum, at level `c`, of the values of `g` on the solutions of `f(t) = c`
inside the contour — written as the contour integral of `eq:packet-power-sums`, so that no
branch of the solutions is chosen. -/
noncomputable def levelPowerSum (z₀ : ℂ) (R : ℝ) (f g : ℂ → ℂ) (ℓ : ℕ) (c : ℂ) : ℂ :=
  (2 * Real.pi * I)⁻¹ * ∮ t in C(z₀, R), (g t ^ ℓ * deriv f t) * (f t - c)⁻¹

/-- **Paper §6 `eq:packet-power-sums`.**  The contour integral is the power sum of the values of
`g` on the solutions, counted with multiplicity. -/
theorem levelPowerSum_eq_sum {z₀ : ℂ} {R : ℝ} (hR : 0 < R) {f g : ℂ → ℂ} {c : ℂ}
    (hg : AnalyticOnNhd ℂ g (Metric.closedBall z₀ R)) {n : ℕ} {a : ℕ → ℂ} {G : ℂ → ℂ}
    (hfac : FactoredOn (fun t => f t - c) z₀ R n a G) (ℓ : ℕ) :
    levelPowerSum z₀ R f g ℓ c = ∑ j ∈ Finset.range n, g (a j) ^ ℓ := by
  have hEq : (∮ t in C(z₀, R), (g t ^ ℓ * deriv f t) * (f t - c)⁻¹)
      = ∮ t in C(z₀, R), (g t ^ ℓ)
          * (deriv (fun s => f s - c) t / ((fun s => f s - c) t) : ℂ) := by
    refine circleIntegral.integral_congr hR.le fun t _ => ?_
    simp only [deriv_sub_const]
    rw [div_eq_mul_inv]
    ring
  rw [levelPowerSum, hEq,
    circleIntegral_weight_logDeriv_eq_of_factoredOn hR hfac
      (g := fun z => g z ^ ℓ) (fun z hz => (hg z hz).fun_pow ℓ)]
  field_simp

/-- **The power sums are holomorphic in the level.**  This is the analytic clause of
`lem:packet-regularization` (i), transported from `LevelHolomorphy`. -/
theorem differentiableAt_levelPowerSum {z₀ c₀ : ℂ} {R : ℝ} (hR : 0 < R) {f g : ℂ → ℂ}
    (hf : ContinuousOn f (Metric.sphere z₀ R))
    (hf' : ContinuousOn (deriv f) (Metric.sphere z₀ R))
    (hg : ContinuousOn g (Metric.sphere z₀ R)) (ℓ : ℕ)
    (hne : ∀ t ∈ Metric.sphere z₀ R, f t - c₀ ≠ 0) :
    DifferentiableAt ℂ (levelPowerSum z₀ R f g ℓ) c₀ :=
  ((hasDerivAt_circleIntegral_powerSum hR ℓ f g hf hf' hg hne).differentiableAt).const_mul _

/-! ### The packet polynomial, for a packet carrying two solutions -/

/-- The first coefficient of the packet polynomial: `ξ₊ + ξ₋`. -/
noncomputable def packetE1 (z₀ : ℂ) (R : ℝ) (f : ℂ → ℂ) (c : ℂ) : ℂ :=
  levelPowerSum z₀ R f (fun t => t) 1 c

/-- The second coefficient of the packet polynomial: `ξ₊ξ₋`, by Newton at `m = 2`. -/
noncomputable def packetE2 (z₀ : ℂ) (R : ℝ) (f : ℂ → ℂ) (c : ℂ) : ℂ :=
  (levelPowerSum z₀ R f (fun t => t) 1 c ^ 2 - levelPowerSum z₀ R f (fun t => t) 2 c) / 2

/-- The discriminant of the packet polynomial: `(ξ₊ - ξ₋)²`. -/
noncomputable def packetDisc (z₀ : ℂ) (R : ℝ) (f : ℂ → ℂ) (c : ℂ) : ℂ :=
  2 * levelPowerSum z₀ R f (fun t => t) 2 c - levelPowerSum z₀ R f (fun t => t) 1 c ^ 2

/-- The product of the derivatives over the packet: `f'(ξ₊)f'(ξ₋)`, by Newton at `m = 2` with
the weight `f'`. -/
noncomputable def packetDerivProd (z₀ : ℂ) (R : ℝ) (f : ℂ → ℂ) (c : ℂ) : ℂ :=
  (levelPowerSum z₀ R f (deriv f) 1 c ^ 2 - levelPowerSum z₀ R f (deriv f) 2 c) / 2

section TwoPacket

variable {z₀ : ℂ} {R : ℝ} {f : ℂ → ℂ} {c : ℂ} {a : ℕ → ℂ} {G : ℂ → ℂ}

theorem packetE1_eq (hR : 0 < R) (hfac : FactoredOn (fun t => f t - c) z₀ R 2 a G) :
    packetE1 z₀ R f c = a 0 + a 1 := by
  rw [packetE1, levelPowerSum_eq_sum hR (g := fun t : ℂ => t) (fun z _ => analyticAt_id) hfac 1]
  simp [Finset.sum_range_succ]

theorem packetE2_eq (hR : 0 < R) (hfac : FactoredOn (fun t => f t - c) z₀ R 2 a G) :
    packetE2 z₀ R f c = a 0 * a 1 := by
  rw [packetE2, levelPowerSum_eq_sum hR (g := fun t : ℂ => t) (fun z _ => analyticAt_id) hfac 1,
    levelPowerSum_eq_sum hR (g := fun t : ℂ => t) (fun z _ => analyticAt_id) hfac 2]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  ring

/-- **The packet polynomial.**  `t² - e₁t + e₂` is the monic quadratic with the packet's two
solutions as its roots, and its coefficients are the holomorphic functions above. -/
theorem packetPoly_eq (hR : 0 < R) (hfac : FactoredOn (fun t => f t - c) z₀ R 2 a G) (t : ℂ) :
    t ^ 2 - packetE1 z₀ R f c * t + packetE2 z₀ R f c = (t - a 0) * (t - a 1) := by
  rw [packetE1_eq hR hfac, packetE2_eq hR hfac]
  ring

theorem packetDisc_eq (hR : 0 < R) (hfac : FactoredOn (fun t => f t - c) z₀ R 2 a G) :
    packetDisc z₀ R f c = (a 0 - a 1) ^ 2 := by
  rw [packetDisc, levelPowerSum_eq_sum hR (g := fun t : ℂ => t) (fun z _ => analyticAt_id) hfac 1,
    levelPowerSum_eq_sum hR (g := fun t : ℂ => t) (fun z _ => analyticAt_id) hfac 2]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  ring

theorem packetDerivProd_eq (hR : 0 < R)
    (hf' : AnalyticOnNhd ℂ (deriv f) (Metric.closedBall z₀ R))
    (hfac : FactoredOn (fun t => f t - c) z₀ R 2 a G) :
    packetDerivProd z₀ R f c = deriv f (a 0) * deriv f (a 1) := by
  rw [packetDerivProd, levelPowerSum_eq_sum hR hf' hfac 1, levelPowerSum_eq_sum hR hf' hfac 2]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  ring

/-- **The weight `𝒱` of a two-solution packet, as a ratio of two functions holomorphic in the
level.**  Both halves are power-sum expressions, and their ratio is the cofactor form of
`eq:packet-discriminant` — finite and nonzero through the collision, where both halves
vanish. -/
theorem packet_weight_eq (hR : 0 < R)
    (hf' : AnalyticOnNhd ℂ (deriv f) (Metric.closedBall z₀ R)) (hG : Differentiable ℂ G)
    (hfac : FactoredOn (fun t => f t - c) z₀ R 2 a G) (hne : a 0 ≠ a 1)
    (h0 : a 0 ∈ Metric.closedBall z₀ R) (h1 : a 1 ∈ Metric.closedBall z₀ R) :
    packetDisc z₀ R f c / packetDerivProd z₀ R f c = -(1 / (G (a 0) * G (a 1))) := by
  have hderiv : ∀ t : ℂ, deriv (fun s => f s - c) t = deriv f t := fun t => deriv_sub_const c
  have hdisc := packet_discriminant_of_factoredOn hfac hG hne h0 h1
  rw [hderiv, hderiv] at hdisc
  rw [packetDisc_eq hR hfac, packetDerivProd_eq hR hf' hfac]
  exact hdisc

end TwoPacket

/-! ### Holomorphy of all four -/

section Holomorphy

variable {z₀ c₀ : ℂ} {R : ℝ} {f : ℂ → ℂ}

/-- Each of the four level functions above is holomorphic in the level wherever `f - c` stays
off zero on the contour — which is the packet hypothesis of `lem:packet-regularization`. -/
theorem differentiableAt_packetE1 (hR : 0 < R)
    (hf : ContinuousOn f (Metric.sphere z₀ R))
    (hf' : ContinuousOn (deriv f) (Metric.sphere z₀ R))
    (hne : ∀ t ∈ Metric.sphere z₀ R, f t - c₀ ≠ 0) :
    DifferentiableAt ℂ (packetE1 z₀ R f) c₀ :=
  differentiableAt_levelPowerSum hR hf hf' continuousOn_id 1 hne

theorem differentiableAt_packetE2 (hR : 0 < R)
    (hf : ContinuousOn f (Metric.sphere z₀ R))
    (hf' : ContinuousOn (deriv f) (Metric.sphere z₀ R))
    (hne : ∀ t ∈ Metric.sphere z₀ R, f t - c₀ ≠ 0) :
    DifferentiableAt ℂ (packetE2 z₀ R f) c₀ := by
  have h1 := differentiableAt_levelPowerSum hR hf hf' continuousOn_id 1 hne
  have h2 := differentiableAt_levelPowerSum hR hf hf' continuousOn_id 2 hne
  exact (((h1.fun_pow 2).fun_sub h2).div_const 2)

theorem differentiableAt_packetDisc (hR : 0 < R)
    (hf : ContinuousOn f (Metric.sphere z₀ R))
    (hf' : ContinuousOn (deriv f) (Metric.sphere z₀ R))
    (hne : ∀ t ∈ Metric.sphere z₀ R, f t - c₀ ≠ 0) :
    DifferentiableAt ℂ (packetDisc z₀ R f) c₀ := by
  have h1 := differentiableAt_levelPowerSum hR hf hf' continuousOn_id 1 hne
  have h2 := differentiableAt_levelPowerSum hR hf hf' continuousOn_id 2 hne
  exact (h2.const_mul 2).fun_sub (h1.fun_pow 2)

theorem differentiableAt_packetDerivProd (hR : 0 < R)
    (hf : ContinuousOn f (Metric.sphere z₀ R))
    (hf' : ContinuousOn (deriv f) (Metric.sphere z₀ R))
    (hne : ∀ t ∈ Metric.sphere z₀ R, f t - c₀ ≠ 0) :
    DifferentiableAt ℂ (packetDerivProd z₀ R f) c₀ := by
  have h1 := differentiableAt_levelPowerSum hR hf hf' hf' 1 hne
  have h2 := differentiableAt_levelPowerSum hR hf hf' hf' 2 hne
  exact (((h1.fun_pow 2).fun_sub h2).div_const 2)

end Holomorphy

/-! ### Axiom footprint -/

/-- info: 'ExtSinc.levelPowerSum_eq_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms levelPowerSum_eq_sum

/--
info: 'ExtSinc.differentiableAt_levelPowerSum' depends on axioms: [propext,
Classical.choice,
Quot.sound]
-/
#guard_msgs in
#print axioms differentiableAt_levelPowerSum

/-- info: 'ExtSinc.packetPoly_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms packetPoly_eq

/-- info: 'ExtSinc.packet_weight_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms packet_weight_eq

/--
info: 'ExtSinc.differentiableAt_packetDerivProd' depends on axioms: [propext,
Classical.choice,
Quot.sound]
-/
#guard_msgs in
#print axioms differentiableAt_packetDerivProd

end ExtSinc
