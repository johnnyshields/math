/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
-/
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# The phase law and the density it determines

`cor:phase-density` states `eq:phase-law`:

`μ_{f,k}([p, p_{k,+}]) = ϑ_k(p)/π`,   `μ'_{f,k}(p) = -ϑ_k'(p)/π > 0`.

`Band.lean` records the density clause of `thm:compact-band` — positivity and real analyticity
in the interior — as needing this corollary, and as absent rather than assumed.  The paper's own
proof of that clause routes through here and **not** through potential theory: the density is a
phase derivative, so no distributional Laplacian, no Riesz decomposition and no co-area formula
enters.  (The co-area analysis in the interface-charge item is about a different density, the
normal-derivative jump, and does not bear on this clause.)

What is proved here is the whole step from the first equality of `eq:phase-law` to the second,
for an arbitrary finite measure and phase:

* `tail_sub` — the tail function's increments are the measure's interval masses.
* `hasDerivAt_tail` — where the phase law holds on an open interval, the tail function is
  differentiable with derivative `ϑ'/π`.
* `measure_Ico_toReal` and `measure_Ico_pos` — the mass of a subinterval is `(ϑ p - ϑ q)/π`,
  hence **strictly positive** wherever the phase is strictly decreasing.  This is the
  positivity clause.
* `tendsto_measure_div` — the density itself: `μ([p, p+h])/h → -ϑ'(p)/π`, which is
  `eq:phase-law`'s second equality.

The orientation `ϑ(p_{k,+}) = 0`, `ϑ(p_{k,-}) = π` is not used; only that `ϑ` is decreasing,
which is what makes the density positive.  What is *not* proved here is the phase law itself —
that the weak limit's tail is `ϑ_k/π` — which is where `prop:two-cluster` and Sokhotski--Plemelj
enter.  It is a hypothesis in every statement below, named `hlaw`.

Sorry-free.
-/

open Filter MeasureTheory Set Topology

namespace EdreiClass

namespace PhaseDensity

variable {μ : Measure ℝ} [IsFiniteMeasure μ] {b : ℝ} {θ : ℝ → ℝ}

/-- The tail function `p ↦ μ([p, b])`. -/
noncomputable def tail (μ : Measure ℝ) (b : ℝ) (p : ℝ) : ℝ := (μ (Icc p b)).toReal

/-- The tail function's increments are the measure's interval masses. -/
theorem tail_sub {p q : ℝ} (hpq : p ≤ q) (hqb : q ≤ b) :
    tail μ b p - tail μ b q = (μ (Ico p q)).toReal := by
  have hdisj : Disjoint (Ico p q) (Icc q b) := by
    rw [Set.disjoint_left]
    intro z hz hz2
    exact absurd hz2.1 (not_le.mpr hz.2)
  have hunion : Ico p q ∪ Icc q b = Icc p b := Set.Ico_union_Icc_eq_Icc hpq hqb
  have hadd : μ (Icc p b) = μ (Ico p q) + μ (Icc q b) := by
    rw [← hunion, measure_union hdisj measurableSet_Icc]
  rw [tail, tail, hadd,
    ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
  ring

/-- **The mass of a subinterval is the phase increment.** -/
theorem measure_Ico_toReal {a : ℝ} (hlaw : ∀ p ∈ Ioo a b, tail μ b p = θ p / Real.pi)
    {p q : ℝ} (hp : p ∈ Ioo a b) (hq : q ∈ Ioo a b) (hpq : p ≤ q) :
    (μ (Ico p q)).toReal = (θ p - θ q) / Real.pi := by
  rw [← tail_sub hpq hq.2.le, hlaw p hp, hlaw q hq]
  ring

/-- **The positivity clause.**  Where the phase strictly decreases, every subinterval carries
strictly positive mass. -/
theorem measure_Ico_pos {a : ℝ} (hlaw : ∀ p ∈ Ioo a b, tail μ b p = θ p / Real.pi)
    {p q : ℝ} (hp : p ∈ Ioo a b) (hq : q ∈ Ioo a b) (hpq : p < q) (hdec : θ q < θ p) :
    0 < (μ (Ico p q)).toReal := by
  rw [measure_Ico_toReal hlaw hp hq hpq.le]
  have : 0 < θ p - θ q := by linarith
  positivity

omit [IsFiniteMeasure μ] in
/-- Where the phase law holds on an open interval, the tail function is differentiable with
derivative `ϑ'/π`. -/
theorem hasDerivAt_tail {a : ℝ} (hlaw : ∀ p ∈ Ioo a b, tail μ b p = θ p / Real.pi)
    {p d : ℝ} (hp : p ∈ Ioo a b) (hθ : HasDerivAt θ d p) :
    HasDerivAt (tail μ b) (d / Real.pi) p := by
  have hev : tail μ b =ᶠ[𝓝 p] fun z => θ z / Real.pi := by
    filter_upwards [isOpen_Ioo.mem_nhds hp] with z hz
    exact hlaw z hz
  exact (hθ.div_const Real.pi).congr_of_eventuallyEq hev

omit [IsFiniteMeasure μ] in
/-- **`eq:phase-law`'s second equality, as a density.**  The mass of `[p, q]` divided by `q - p`
tends to `-ϑ'(p)/π` as `q → p`.  On the right of `p` the numerator is `μ(Ico p q)` by
`tail_sub`, so this is the density statement itself. -/
theorem tendsto_measure_div {a : ℝ} (hlaw : ∀ p ∈ Ioo a b, tail μ b p = θ p / Real.pi)
    {p d : ℝ} (hp : p ∈ Ioo a b) (hθ : HasDerivAt θ d p) :
    Tendsto (fun q : ℝ => (tail μ b p - tail μ b q) / (q - p)) (𝓝[≠] p)
      (𝓝 (-(d / Real.pi))) := by
  have hderiv := hasDerivAt_tail hlaw hp hθ
  have h1 : Tendsto (slope (tail μ b) p) (𝓝[≠] p) (𝓝 (d / Real.pi)) :=
    hasDerivAt_iff_tendsto_slope.mp hderiv
  refine h1.neg.congr fun q => ?_
  rw [slope_def_field, ← neg_div, neg_sub]

/-- The density is positive wherever the phase is strictly decreasing, in the derivative form:
`-ϑ'(p)/π > 0`. -/
theorem density_pos {d : ℝ} (hd : d < 0) : 0 < -(d / Real.pi) := by
  have : 0 < Real.pi := Real.pi_pos
  have : d / Real.pi < 0 := div_neg_of_neg_of_pos hd this
  linarith

/-! ### The phase law from the density

The other direction.  Everything above takes `hlaw` — the phase law — and produces the density;
this produces `hlaw` itself from the density identity, which is what Sokhotski--Plemelj supplies:
`Im G(p + i0) = π μ'(p)`, so the tail's derivative is `ϑ'/π` once `ϑ` is the phase whose
derivative is `-Im G`.  Two functions with the same derivative on an interval that agree at one
endpoint agree throughout, and the orientation `ϑ(p_{k,+}) = 0` is the endpoint condition.

So `hlaw` is not an independent assumption: it is the density identity plus the orientation. -/

omit [IsFiniteMeasure μ] in
/-- **The phase law from the density identity and the orientation.** -/
theorem tail_eq_phase {a : ℝ} {θ θ' : ℝ → ℝ}
    (hd : ∀ p ∈ Ico a b, HasDerivWithinAt (tail μ b) (θ' p / Real.pi) (Ici p) p)
    (hθ : ∀ p ∈ Ico a b, HasDerivWithinAt (fun q => θ q / Real.pi) (θ' p / Real.pi) (Ici p) p)
    (hct : ContinuousOn (tail μ b) (Icc a b))
    (hcθ : ContinuousOn (fun q => θ q / Real.pi) (Icc a b))
    (hinit : tail μ b a = θ a / Real.pi) :
    ∀ p ∈ Icc a b, tail μ b p = θ p / Real.pi :=
  eq_of_has_deriv_right_eq hd hθ hct hcθ hinit

omit [IsFiniteMeasure μ] in
/-- The phase law in the form the rest of this module consumes, on the open interval. -/
theorem hlaw_of_density {a : ℝ} {θ θ' : ℝ → ℝ}
    (hd : ∀ p ∈ Ico a b, HasDerivWithinAt (tail μ b) (θ' p / Real.pi) (Ici p) p)
    (hθ : ∀ p ∈ Ico a b, HasDerivWithinAt (fun q => θ q / Real.pi) (θ' p / Real.pi) (Ici p) p)
    (hct : ContinuousOn (tail μ b) (Icc a b))
    (hcθ : ContinuousOn (fun q => θ q / Real.pi) (Icc a b))
    (hinit : tail μ b a = θ a / Real.pi) :
    ∀ p ∈ Ioo a b, tail μ b p = θ p / Real.pi := fun p hp =>
  tail_eq_phase hd hθ hct hcθ hinit p (Ioo_subset_Icc_self hp)

/-! ### Non-vacuity

The phase law is satisfiable by a measure with a genuinely decreasing phase, so the positivity
clause is not vacuous: uniform measure on `[0,1]` has tail `1 - p`, which is `ϑ(p)/π` for
`ϑ(p) = π(1 - p)`, and that `ϑ` is strictly decreasing. -/

theorem tail_volume_restrict {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    tail (volume.restrict (Icc (0 : ℝ) 1)) 1 p = 1 - p := by
  rw [tail, Measure.restrict_apply measurableSet_Icc, Set.Icc_inter_Icc,
    sup_of_le_left hp0, inf_idem, Real.volume_Icc,
    ENNReal.toReal_ofReal (by linarith)]

/-- **The phase law is satisfiable with a strictly decreasing phase.** -/
theorem exists_phase_law :
    ∃ (μ : Measure ℝ) (θ : ℝ → ℝ), (∀ p ∈ Ioo (0 : ℝ) 1, tail μ 1 p = θ p / Real.pi) ∧
      ∀ p q, p < q → θ q < θ p := by
  refine ⟨volume.restrict (Icc (0 : ℝ) 1), fun p => Real.pi * (1 - p), fun p hp => ?_,
    fun p q hpq => by nlinarith [Real.pi_pos]⟩
  rw [tail_volume_restrict hp.1.le hp.2.le]
  field_simp

/-! ### Axiom footprint -/

/-- info: 'EdreiClass.PhaseDensity.tail_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms tail_sub

/-- info: 'EdreiClass.PhaseDensity.measure_Ico_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms measure_Ico_pos

/-- info: 'EdreiClass.PhaseDensity.hasDerivAt_tail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms hasDerivAt_tail

/-- info: 'EdreiClass.PhaseDensity.tendsto_measure_div' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms tendsto_measure_div

/-- info: 'EdreiClass.PhaseDensity.tail_eq_phase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms tail_eq_phase

/-- info: 'EdreiClass.PhaseDensity.hlaw_of_density' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms hlaw_of_density

/-- info: 'EdreiClass.PhaseDensity.exists_phase_law' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms exists_phase_law

end PhaseDensity

end EdreiClass
