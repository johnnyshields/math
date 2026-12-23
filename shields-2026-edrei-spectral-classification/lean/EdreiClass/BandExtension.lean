/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
-/
import EdreiClass.ModulusGap
import EdreiClass.PoissonDensity

/-!
# The extension of `𝔛_k` across the band

`cor:phase-density` needs a vertical boundary limit for `G_{f,k} = -d/dz log 𝔛_k(1/z)`, and
`Increment.plemeljBoundary_of_analytic_nonvanishing` reduced that to analyticity and non-vanishing
of `𝔛_k` alone — no branch of the logarithm, no cut.  What is left is that statement, and this
module proves it from the root branches.

`𝔛_k(1/z) = ∏_{ν≤k} t_ν(z)` is a product over the modulus-minimal packet, and the packet is a
*set*, not a labeling: `existsUnique_packet_of_hasModulusGap` says so.  The step that makes the
product analytic is therefore that the **set is locally constant**, and it is, for a reason with no
analysis in it: the separation is finitely many strict inequalities between continuous functions, so
it survives a perturbation, and uniqueness then forces the same set rather than merely some set.

That reduces `𝔛_k`'s analyticity to the analyticity of the branches over a *fixed* index set, which
is a finite product.  Two things follow.

* On the open upper half-plane, where the gap holds, `𝔛_k` is locally a fixed-set product, so
  analytic and nonvanishing there.
* Across a real point the extension is that same fixed-set product, and it is analytic on a
  two-sided neighborhood exactly when the branches are — which at a Morse collision they are, the
  labels exchanging while the branches themselves continue.

The second is the point.  The modulus-selected product is *not* analytic across the band, the
labels swapping there; the fixed-set product is, and it agrees with the modulus-selected one on the
side where the selection picks that set.  So the extension `cor:phase-density` consumes exists
without continuing any branch of a logarithm and without the modulus selection being analytic.

* `eventually_packet_sep` — the separation is an open condition.
* `eventually_packet_eq` — hence the packet is locally constant.
* `analyticOnNhd_packetProd`, `packetProd_ne_zero` — the fixed-set product is analytic and
  nonvanishing where the branches are.
* `tendsto_vertical_of_packet_branches` — **`cor:phase-density`'s hypothesis, discharged** at a real
  point from the branches and the identification of `G` with `-Y'/Y` above the axis.

Sorry-free.
-/

open scoped BigOperators
open Filter Topology

namespace EdreiClass

/-- The product over a fixed packet: `𝔛_k(1/z)` once the packet is known to be the set `S`. -/
noncomputable def packetProdOn {N : ℕ} (S : Finset (Fin N)) (ζ : ℂ → Fin N → ℂ) (z : ℂ) : ℂ :=
  ∏ i ∈ S, ζ z i

/-- **The separation is an open condition.**  Finitely many strict inequalities between continuous
functions, so a perturbation preserves all of them at once. -/
theorem eventually_packet_sep {N : ℕ} {X : Type*} [TopologicalSpace X] {ζ : X → Fin N → ℂ}
    (hζ : ∀ i, Continuous fun z => ζ z i) {z₀ : X} {S : Finset (Fin N)}
    (hsep : ∀ i ∈ S, ∀ j ∉ S, ‖ζ z₀ i‖ < ‖ζ z₀ j‖) :
    ∀ᶠ z in 𝓝 z₀, ∀ i ∈ S, ∀ j ∉ S, ‖ζ z i‖ < ‖ζ z j‖ := by
  classical
  have hpair : ∀ i ∈ S, ∀ j ∈ (Sᶜ : Finset (Fin N)),
      ∀ᶠ z in 𝓝 z₀, ‖ζ z i‖ < ‖ζ z j‖ := by
    intro i hi j hj
    exact ContinuousAt.eventually_lt (hζ i).norm.continuousAt (hζ j).norm.continuousAt
      (hsep i hi j (by simpa using hj))
  have hall : ∀ᶠ z in 𝓝 z₀, ∀ i ∈ S, ∀ j ∈ (Sᶜ : Finset (Fin N)), ‖ζ z i‖ < ‖ζ z j‖ := by
    rw [eventually_all_finset]
    intro i hi
    rw [eventually_all_finset]
    exact fun j hj => hpair i hi j hj
  filter_upwards [hall] with z hz i hi j hj
  exact hz i hi j (by simpa using hj)

/-- **The packet is locally constant.**  Where the gap holds the packet is unique, so a
neighborhood on which the separation survives is a neighborhood on which the packet is the *same*
set — not merely some set of the same size. -/
theorem eventually_packet_eq {N : ℕ} {X : Type*} [TopologicalSpace X] {ζ : X → Fin N → ℂ}
    (hζ : ∀ i, Continuous fun z => ζ z i) {z₀ : X} {S : Finset (Fin N)}
    (hsep : ∀ i ∈ S, ∀ j ∉ S, ‖ζ z₀ i‖ < ‖ζ z₀ j‖) :
    ∀ᶠ z in 𝓝 z₀, ∀ T : Finset (Fin N), T.card = S.card →
      (∀ i ∈ T, ∀ j ∉ T, ‖ζ z i‖ < ‖ζ z j‖) → T = S := by
  filter_upwards [eventually_packet_sep hζ hsep] with z hz T hcard hT
  exact Shields.eq_of_forall_lt_of_card_eq (f := fun i => ‖ζ z i‖) hcard hT hz

/-- The fixed-packet product is analytic where the branches are: a finite product. -/
theorem analyticOnNhd_packetProd {N : ℕ} (S : Finset (Fin N)) {ζ : ℂ → Fin N → ℂ} {Ω : Set ℂ}
    (hΩ : IsOpen Ω) (hζ : ∀ i, DifferentiableOn ℂ (fun z => ζ z i) Ω) :
    AnalyticOnNhd ℂ (packetProdOn S ζ) Ω :=
  (DifferentiableOn.fun_finsetProd (u := S) fun i _ => hζ i).analyticOnNhd hΩ

/-- The fixed-packet product is nonvanishing where the branches are. -/
theorem packetProd_ne_zero {N : ℕ} (S : Finset (Fin N)) {ζ : ℂ → Fin N → ℂ} {z : ℂ}
    (hζ : ∀ i ∈ S, ζ z i ≠ 0) : packetProdOn S ζ z ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr hζ

/-- **`cor:phase-density`'s hypothesis, discharged at a real point.**  Given root branches analytic
and nonvanishing on a two-sided neighborhood of `x`, and `G = -Y'/Y` above the axis for the
fixed-packet product `Y`, the vertical boundary limit of `G` exists at `x` and is `-Y'(x)/Y(x)`.

Nothing here asks the *modulus-selected* product to be analytic across the axis, and it is not: the
labels exchange at a collision.  What is asked is that the branches continue, which at a Morse
collision they do, and `eventually_packet_eq` is what lets the fixed-set product stand in for the
selected one on the side where the selection picks that set. -/
theorem tendsto_vertical_of_packet_branches {N : ℕ} (S : Finset (Fin N)) {ζ : ℂ → Fin N → ℂ}
    {G : ℂ → ℂ} {Ω : Set ℂ} (x : ℝ) (hΩ : IsOpen Ω) (hx : (x : ℂ) ∈ Ω)
    (hζ : ∀ i, DifferentiableOn ℂ (fun z => ζ z i) Ω)
    (hζ0 : ∀ z ∈ Ω, ∀ i ∈ S, ζ z i ≠ 0)
    (hG : ∀ z : ℂ, 0 < z.im →
      G z = -(deriv (packetProdOn S ζ) z / packetProdOn S ζ z)) :
    Tendsto (fun ε : ℝ => G ((x : ℂ) + (ε : ℂ) * Complex.I)) (𝓝[>] (0 : ℝ))
      (𝓝 (-(deriv (packetProdOn S ζ) (x : ℂ) / packetProdOn S ζ (x : ℂ)))) :=
  Increment.tendsto_vertical_of_analytic_nonvanishing x hΩ hx
    (DifferentiableOn.fun_finsetProd (u := S) fun i _ => hζ i)
    (fun z hz => packetProd_ne_zero S fun i hi => hζ0 z hz i hi) hG

/-! ### Non-vacuity

The bundle is satisfiable, and by a family whose branches genuinely move: a single root `ζ z 0 = 1 +
z` on the unit ball about `0`, where `Y = 1 + z` is analytic and nonvanishing. -/

theorem tendsto_vertical_of_packet_branches_nonvacuous :
    Tendsto (fun ε : ℝ => -(deriv (packetProdOn ({0} : Finset (Fin 1)) fun z _ => 1 + z)
        ((0 : ℝ) + (ε : ℂ) * Complex.I)
      / packetProdOn ({0} : Finset (Fin 1)) (fun z _ => 1 + z)
        ((0 : ℝ) + (ε : ℂ) * Complex.I))) (𝓝[>] (0 : ℝ))
      (𝓝 (-(deriv (packetProdOn ({0} : Finset (Fin 1)) fun z _ => 1 + z) ((0 : ℝ) : ℂ)
        / packetProdOn ({0} : Finset (Fin 1)) (fun z _ => 1 + z) ((0 : ℝ) : ℂ)))) := by
  refine tendsto_vertical_of_packet_branches ({0} : Finset (Fin 1)) (Ω := Metric.ball (0 : ℂ) 1)
    (0 : ℝ) Metric.isOpen_ball (by simp) (fun i => by fun_prop) (fun z hz i _ => ?_)
    (fun z _ => rfl)
  rw [Metric.mem_ball, dist_zero_right] at hz
  intro hcon
  have hz1 : z = -1 := by linear_combination hcon
  rw [hz1] at hz
  simp at hz

/-! ### Axiom footprint -/

/-- info: 'EdreiClass.eventually_packet_sep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms eventually_packet_sep

/-- info: 'EdreiClass.eventually_packet_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms eventually_packet_eq

/-- info: 'EdreiClass.tendsto_vertical_of_packet_branches' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms tendsto_vertical_of_packet_branches

end EdreiClass
