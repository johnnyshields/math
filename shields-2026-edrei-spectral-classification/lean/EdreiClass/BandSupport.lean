/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johnny Shields
-/
import EdreiClass.InterfaceCharge
import EdreiClass.Potential

/-!
# `eq:band-support`: the reverse containment, from the interface dichotomy

Formalizes `shields-2026-edrei-spectral-classification.tex`, §9 «Generic bi-infinite bands and
two sinc edges» (`thm:compact-band`, `eq:band-support`) and §8's `def:Uk`,
`eq:potential-identity`.

## What `thm:compact-band` actually consumes

Read off the proof, its four clauses have three different dependencies, and only one of them
is the subharmonic/Riesz layer:

* **The confinement clause** — every zero of `P_{n,k}` lies strictly inside the band, which
  `MainTheorems` carries as `hbandZeros` — consumes strict interlacing, `lem:edge-zeros`, the
  zero-free interval `[p_{k,+}+ε,1]` from `thm:cluster`, and exterior duality for the mirror.
  All four are cluster-expansion analysis.  **No potential theory at all.**  `Band` already
  proves the deduction (`BandData.zeros_mem_Ioo`); the four inputs are its hypotheses.
* **The containment half of `eq:band-support`** — `supp μ ⊆ [p_{k,-},p_{k,+}]` — follows from
  the confinement and weak convergence, and is already `Band.BandData.support_subset_of_zeros`.
* **The reverse half** — `[p_{k,-},p_{k,+}] ⊆ supp μ` — is what this file supplies, and it
  needs only the *dichotomy* of `prop:collision-filter`, not the charge density.
* **The density clause** — positive and real analytic in the interior — is the one that needs
  `cor:phase-density`, hence Sokhotski--Plemelj and the Riesz measure.  That is the dependency
  shared with the density half of `prop:collision-filter`, and it is *not* shared by the other
  three clauses.

## The reverse containment

The paper reaches `supp μ_{f,k} = [p_{k,-},p_{k,+}]` by integrating the density.  The route
here does not: a point where `𝒰_{f,k}` strictly fails the mean-value equality cannot be
outside the carrier of `μ`, because off the carrier the equality holds exactly.

* `circleAverage_log_norm_sub` — the mean-value property of the logarithmic kernel, from
  `AnalyticAt.harmonicAt_log_norm` and `HarmonicOnNhd.circleAverage_eq`.
* `circleAverage_logPotential_eq` — **the circle average of a logarithmic potential over a
  disc missing the carrier is its center value.**  Fubini
  (`intervalIntegral_integral_swap`) exchanges the two integrals, the kernel being bounded on
  the product of the circle with the compact carrier, and the previous lemma evaluates the
  inner average at each carrier point.
* `mem_of_lt_circleAverage`, `Icc_subset_of_lt_circleAverage`, `Icc_subset_support` — the
  contrapositive, and the band form.  The hypothesis is exactly what
  `EdreiClass.InterfaceCharge.lt_circleAverage_potential` delivers at an interior point of the
  band, read through `eq:potential-identity`; the conclusion is `MainTheorems`' `hbandSupp`.

So `hbandSupp` reduces to `eq:potential-identity` plus the interface dichotomy — no
subharmonic functions, no Riesz decomposition, no distributional Laplacian.  What still has to
be supplied by a caller is `eq:potential-identity` itself (`𝒰_{f,k} = logPotential μ`), which
is part of `thm:riesz` and is carried in `MainTheorems` already, and the two-sheet model on
each small disc, which `PacketGap.prod_erase_lt_of_gap` justifies.

Sorry-free.
-/

open Set Filter Topology Metric Real MeasureTheory InnerProductSpace Function

namespace EdreiClass

namespace BandSupport

/-! ## The logarithmic kernel off the disc -/

/-- **The mean-value property of the logarithmic kernel.**  `log‖· - t‖` is harmonic away from
`t`, so its circle average over a circle whose closed disc misses `t` is its center value. -/
theorem circleAverage_log_norm_sub (c t : ℂ) {R : ℝ}
    (ht : ∀ z ∈ closedBall c |R|, z ≠ t) :
    circleAverage (fun z => Real.log ‖z - t‖) c R = Real.log ‖c - t‖ :=
  InnerProductSpace.HarmonicOnNhd.circleAverage_eq fun z hz =>
    AnalyticAt.harmonicAt_log_norm (f := fun w => w - t) (by fun_prop)
      (sub_ne_zero.mpr (ht z hz))

/-- Every point of a circle of radius `R` about `c` is at distance more than `‖c - t‖ - R`
from `t`, so a disc at distance more than `R` from `t` misses it. -/
theorem ne_of_lt_norm_sub {c t : ℂ} {R : ℝ} (h : |R| < ‖c - t‖) :
    ∀ z ∈ closedBall c |R|, z ≠ t := by
  intro z hz hzt
  subst hzt
  rw [mem_closedBall, dist_eq_norm] at hz
  have hcz : ‖c - z‖ ≤ |R| := by rw [← norm_neg, neg_sub]; exact hz
  exact absurd hcz (not_le.mpr h)

/-! ## The circle average of a logarithmic potential off its carrier -/

variable {μ : Measure ℝ} {T : Set ℝ} {c : ℂ} {R : ℝ}

private theorem norm_circleMap_sub_center (c : ℂ) (R θ : ℝ) :
    ‖circleMap c R θ - c‖ = |R| := by
  exact mem_sphere_iff_norm.mp (circleMap_mem_sphere' c R θ)

/-- The kernel is bounded on the product of the circle with the carrier: the carrier is
compact and sits at distance more than `R` from the center. -/
private theorem exists_kernel_bound (hTc : IsCompact T) (hTne : T.Nonempty) (hR : 0 ≤ R)
    (hfar : ∀ p ∈ T, R < ‖c - (p : ℂ)‖) :
    ∃ M : ℝ, ∀ (θ : ℝ), ∀ p ∈ T, |Real.log ‖circleMap c R θ - (p : ℂ)‖| ≤ M := by
  have hcont : Continuous fun p : ℝ => ‖c - (p : ℂ)‖ :=
    (continuous_const.sub Complex.continuous_ofReal).norm
  obtain ⟨p₀, hp₀T, hp₀⟩ := hTc.exists_isMinOn hTne hcont.continuousOn
  obtain ⟨p₁, hp₁T, hp₁⟩ := hTc.exists_isMaxOn hTne hcont.continuousOn
  set δ : ℝ := ‖c - (p₀ : ℂ)‖ with hδ
  set D : ℝ := ‖c - (p₁ : ℂ)‖ with hD
  have hδR : R < δ := hfar p₀ hp₀T
  refine ⟨max |Real.log (δ - R)| |Real.log (D + R)|, fun θ p hp => ?_⟩
  have hcirc : ‖circleMap c R θ - c‖ = R := by
    rw [norm_circleMap_sub_center, abs_of_nonneg hR]
  have hmin : δ ≤ ‖c - (p : ℂ)‖ := hp₀ hp
  have hmax : ‖c - (p : ℂ)‖ ≤ D := hp₁ hp
  have hlow : δ - R ≤ ‖circleMap c R θ - (p : ℂ)‖ := by
    have htri : ‖c - (p : ℂ)‖ ≤ ‖c - circleMap c R θ‖ + ‖circleMap c R θ - (p : ℂ)‖ :=
      norm_sub_le_norm_sub_add_norm_sub _ _ _
    rw [show ‖c - circleMap c R θ‖ = R by rw [← norm_neg, neg_sub, hcirc]] at htri
    linarith
  have hhigh : ‖circleMap c R θ - (p : ℂ)‖ ≤ D + R := by
    have htri : ‖circleMap c R θ - (p : ℂ)‖ ≤ ‖circleMap c R θ - c‖ + ‖c - (p : ℂ)‖ :=
      norm_sub_le_norm_sub_add_norm_sub _ _ _
    rw [hcirc] at htri
    linarith
  have hpos : (0 : ℝ) < δ - R := by linarith
  have hl : Real.log (δ - R) ≤ Real.log ‖circleMap c R θ - (p : ℂ)‖ :=
    Real.log_le_log hpos hlow
  have hu : Real.log ‖circleMap c R θ - (p : ℂ)‖ ≤ Real.log (D + R) :=
    Real.log_le_log (by linarith) hhigh
  rw [abs_le]
  constructor
  · have := neg_abs_le (Real.log (δ - R))
    have hmx := le_max_left |Real.log (δ - R)| |Real.log (D + R)|
    linarith
  · have := le_abs_self (Real.log (D + R))
    have hmx := le_max_right |Real.log (δ - R)| |Real.log (D + R)|
    linarith

/-- **The circle average of a logarithmic potential off its carrier is its center value.**
Fubini exchanges the circle average with the measure integral, and the mean-value property of
the logarithmic kernel evaluates the inner average at each carrier point.

This is the fact that turns the interface dichotomy of `prop:collision-filter` into a
*support* statement: where the potential strictly fails the mean-value equality, the measure
cannot be absent. -/
theorem circleAverage_logPotential_eq [IsFiniteMeasure μ] (hTc : IsCompact T) (hTne : T.Nonempty)
    (hμT : μ Tᶜ = 0) (hR : 0 ≤ R) (hfar : ∀ p ∈ T, R < ‖c - (p : ℂ)‖) :
    circleAverage (logPotential μ) c R = logPotential μ c := by
  classical
  obtain ⟨M, hM⟩ := exists_kernel_bound hTc hTne hR hfar
  set F : ℝ → ℝ → ℝ := fun θ p => Real.log ‖circleMap c R θ - (p : ℂ)‖ with hF
  have hTae : ∀ᵐ p ∂μ, p ∈ T := by
    rw [ae_iff]
    exact hμT
  -- integrability of the kernel on the product
  haveI : IsFiniteMeasure (volume.restrict (uIoc 0 (2 * π))) := by
    refine ⟨?_⟩
    rw [Measure.restrict_apply_univ, Set.uIoc]
    exact measure_Ioc_lt_top
  have hmeas : Measurable (uncurry F) := by
    refine Real.measurable_log.comp (Measurable.norm ?_)
    exact ((continuous_circleMap c R).comp continuous_fst).sub
      (Complex.continuous_ofReal.comp continuous_snd) |>.measurable
  have hzero : ((volume.restrict (uIoc 0 (2 * π))).prod μ) (univ ×ˢ Tᶜ) = 0 := by
    rw [Measure.prod_prod, hμT, mul_zero]
  have hae2 : ∀ᵐ x ∂((volume.restrict (uIoc 0 (2 * π))).prod μ), x.2 ∈ T := by
    rw [ae_iff]
    have hsub : {x : ℝ × ℝ | ¬ x.2 ∈ T} ⊆ univ ×ˢ Tᶜ := fun x hx => ⟨mem_univ _, hx⟩
    exact measure_mono_null hsub hzero
  have hprodae : ∀ᵐ x ∂((volume.restrict (uIoc 0 (2 * π))).prod μ), ‖uncurry F x‖ ≤ M := by
    filter_upwards [hae2] with x hx
    simpa [hF, uncurry, Real.norm_eq_abs] using hM x.1 x.2 hx
  have hint : Integrable (uncurry F) ((volume.restrict (uIoc 0 (2 * π))).prod μ) :=
    Integrable.mono' (integrable_const M) hmeas.aestronglyMeasurable hprodae
  -- exchange, then evaluate the inner circle average
  rw [circleAverage_def]
  simp only [logPotential]
  rw [intervalIntegral_integral_swap hint, ← integral_smul]
  refine integral_congr_ae ?_
  filter_upwards [hTae] with p hp
  have hne : ∀ z ∈ closedBall c |R|, z ≠ (p : ℂ) :=
    ne_of_lt_norm_sub (by rw [abs_of_nonneg hR]; exact hfar p hp)
  simpa [circleAverage_def] using circleAverage_log_norm_sub c (p : ℂ) hne

/-! ## The support of the Riesz measure -/

/-- **`eq:band-support`, the reverse containment.**  A point at which the exterior potential
strictly fails the mean-value equality on every small circle lies in the carrier of the Riesz
measure: off the carrier `circleAverage_logPotential_eq` makes the defect vanish.

The hypothesis `hdef` is exactly what `EdreiClass.InterfaceCharge.lt_circleAverage_potential`
supplies at an interior point of the band, through `eq:potential-identity`; the conclusion is
the containment `[p_{k,-},p_{k,+}] ⊆ supp μ` that `MainTheorems` currently carries as
`hbandSupp`. -/
theorem mem_of_lt_circleAverage [IsFiniteMeasure μ] (hTc : IsCompact T) (hTne : T.Nonempty)
    (hμT : μ Tᶜ = 0) {U : ℂ → ℝ} (hU : ∀ z, U z = logPotential μ z) {p : ℝ} {R₀ : ℝ}
    (hR₀ : 0 < R₀)
    (hdef : ∀ r : ℝ, 0 < r → r ≤ R₀ → U (p : ℂ) < circleAverage U (p : ℂ) r) :
    p ∈ T := by
  by_contra hpT
  -- `T` is closed, so `p` sits at a positive distance from it
  have hdist : 0 < infDist p T := (hTc.isClosed.notMem_iff_infDist_pos hTne).mp hpT
  set r : ℝ := min R₀ (infDist p T / 2) with hr
  have hrpos : 0 < r := lt_min hR₀ (by linarith)
  have hrR₀ : r ≤ R₀ := min_le_left _ _
  have hfar : ∀ q ∈ T, r < ‖(p : ℂ) - (q : ℂ)‖ := by
    intro q hq
    have h1 : infDist p T ≤ dist p q := infDist_le_dist_of_mem hq
    have h2 : r ≤ infDist p T / 2 := min_le_right _ _
    have h3 : ‖(p : ℂ) - (q : ℂ)‖ = dist p q := by
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, Real.dist_eq]
    rw [h3]
    linarith
  have heq : circleAverage U (p : ℂ) r = U (p : ℂ) := by
    have hUeq : U = logPotential μ := funext hU
    rw [hUeq]
    exact circleAverage_logPotential_eq hTc hTne hμT hrpos.le hfar
  exact absurd heq (ne_of_gt (hdef r hrpos hrR₀))

/-- Non-vacuity of `circleAverage_logPotential_eq` at the smallest instance: for a Dirac mass
the potential is the logarithmic kernel itself, and the identity is its mean-value property. -/
example (t : ℝ) (c : ℂ) {R : ℝ} (hR : 0 ≤ R) (hfar : R < ‖c - (t : ℂ)‖) :
    circleAverage (logPotential (Measure.dirac t)) c R = logPotential (Measure.dirac t) c :=
  circleAverage_logPotential_eq isCompact_singleton ⟨t, rfl⟩ (by simp) hR
    (fun p hp => by rw [mem_singleton_iff] at hp; subst hp; exact hfar)

/-- **`eq:band-support`, the reverse containment on the whole band.**  Every point of the band
at which the exterior potential strictly fails the mean-value equality on all small circles
lies in the carrier of the Riesz measure.  `EdreiClass.InterfaceCharge` supplies the strict
failure at every interior point of the band, so this is `hbandSupp` reduced to the interface
dichotomy — with no subharmonic function theory and no Riesz decomposition. -/
theorem Icc_subset_of_lt_circleAverage [IsFiniteMeasure μ] (hTc : IsCompact T) (hTne : T.Nonempty)
    (hμT : μ Tᶜ = 0) {U : ℂ → ℝ} (hU : ∀ z, U z = logPotential μ z) {pm pp R₀ : ℝ}
    (hR₀ : 0 < R₀)
    (hdef : ∀ p ∈ Icc pm pp, ∀ r : ℝ, 0 < r → r ≤ R₀ →
      U (p : ℂ) < circleAverage U (p : ℂ) r) :
    Icc pm pp ⊆ T :=
  fun p hp => mem_of_lt_circleAverage hTc hTne hμT hU hR₀ (hdef p hp)

/-- The same with the carrier taken to be the support itself, which is the form `MainTheorems`
consumes.  Compactness of the support is automatic on the generic stratum, where `thm:sturm`
confines every zero to `(0,1)`. -/
theorem Icc_subset_support [IsFiniteMeasure μ] (hTc : IsCompact μ.support)
    (hTne : (μ.support).Nonempty) {U : ℂ → ℝ} (hU : ∀ z, U z = logPotential μ z)
    {pm pp R₀ : ℝ} (hR₀ : 0 < R₀)
    (hdef : ∀ p ∈ Icc pm pp, ∀ r : ℝ, 0 < r → r ≤ R₀ →
      U (p : ℂ) < circleAverage U (p : ℂ) r) :
    Icc pm pp ⊆ μ.support :=
  Icc_subset_of_lt_circleAverage hTc hTne (Measure.measure_compl_support) hU hR₀ hdef

/-! ## Axiom footprint -/

/-- info: 'EdreiClass.BandSupport.circleAverage_log_norm_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms circleAverage_log_norm_sub

/-- info: 'EdreiClass.BandSupport.circleAverage_logPotential_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms circleAverage_logPotential_eq

/-- info: 'EdreiClass.BandSupport.mem_of_lt_circleAverage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms mem_of_lt_circleAverage

/-- info: 'EdreiClass.BandSupport.Icc_subset_support' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Icc_subset_support

end BandSupport

end EdreiClass
