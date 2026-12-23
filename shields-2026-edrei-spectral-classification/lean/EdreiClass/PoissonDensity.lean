import EdreiClass.PotentialTheory

/-!
# Measures with a bounded continuous density, and `PlemeljBoundary` witnessed in full

Formalizes `shields-2026-edrei-spectral-classification.tex`, `subsec:riesz-phase`
(`cor:phase-density`, `eq:phase-law`).

`EdreiClass.PotentialTheory` isolates the one input `cor:phase-density` needs beyond Stieltjes
inversion as the single field of `Increment.PlemeljBoundary`, and derives the density
identification from it (`Increment.integral_eq_phase_density`).  Two things were left
unwitnessed there: the boundary field was checked satisfiable only at one measure, and the
dominated-convergence side conditions of `integral_eq_phase_density` were not exhibited at all.
Both are closed here, for the natural class.

If `μ = g · dx` with `g` a bounded continuous probability density, then

* its Poisson extension is the smoothing of `g` (`poissonExtension_withDensity`), bounded by the
  same bound (`poissonExtension_withDensity_le`) — uniformly in the height, which is exactly the
  domination `integral_eq_phase_density` asks for;
* it satisfies `PlemeljBoundary` with `g` itself as the boundary limit
  (`plemeljBoundary_withDensity`), because the Poisson kernel is an approximate identity; and
* `integral_eq_phase_density` fires with no hypothesis left over
  (`integral_eq_phase_density_of_density`), instantiated at a nonconstant density in
  `integral_eq_phase_density_cauchy`.

This does not discharge `PlemeljBoundary` for `G_{f,k}`: there the measure is the weak limit of
`eq:weak-exterior`, whose density on the band is what `eq:phase-law` is asserting, so assuming a
bounded continuous density would assume the conclusion.  What the class does establish is that
the field is a statement about boundary behavior and nothing more — it holds whenever the limit
exists, and the theorems consuming it are not vacuous.

Sorry-free.
-/

open MeasureTheory Filter Topology Set

namespace EdreiClass

namespace Increment

variable {g : ℝ → ℝ} {M : ℝ}

/-! ## The kernel's own bound -/

/-- The unit-height kernel is bounded by `1/π`, attained at the center. -/
theorem poissonKernel_one_le (t : ℝ) : poissonKernel 1 0 t ≤ (Real.pi)⁻¹ := by
  rw [poissonKernel_apply zero_le_one, div_le_iff₀ (by positivity), inv_mul_eq_div,
    le_div_iff₀ Real.pi_pos]
  nlinarith [sq_nonneg (t - 0), Real.pi_pos]

/-! ## The measure of a density -/

/-- The measure `g · dx`. -/
noncomputable def densityMeasure (g : ℝ → ℝ) : Measure ℝ :=
  volume.withDensity fun p => ENNReal.ofReal (g p)

theorem isProbabilityMeasure_densityMeasure (hgnn : ∀ p, 0 ≤ g p)
    (hgint : Integrable g) (hgone : ∫ p, g p = 1) :
    IsProbabilityMeasure (densityMeasure g) := by
  refine ⟨?_⟩
  rw [densityMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hgint (.of_forall hgnn), hgone]
  simp

/-- The Poisson extension of `g · dx` is the Poisson smoothing of `g`. -/
theorem poissonExtension_withDensity (hg : Continuous g) (hgnn : ∀ p, 0 ≤ g p) (ε x : ℝ) :
    poissonExtension (densityMeasure g) ε x = ∫ t, poissonKernel ε x t * g t := by
  rw [poissonExtension_apply, densityMeasure,
    integral_withDensity_eq_integral_toReal_smul hg.measurable.ennreal_ofReal
      (.of_forall fun _ => ENNReal.ofReal_lt_top) _]
  refine integral_congr_ae (.of_forall fun t => ?_)
  change (ENNReal.ofReal (g t)).toReal • poissonKernel ε t x = poissonKernel ε x t * g t
  rw [ENNReal.toReal_ofReal (hgnn t), smul_eq_mul, mul_comm, poissonKernel_comm]

/-- The Poisson extension of a bounded density is bounded by the same bound, **uniformly in the
height**.  This is the domination `integral_eq_phase_density` consumes. -/
theorem poissonExtension_withDensity_le (hg : Continuous g) (hgnn : ∀ p, 0 ≤ g p)
    (hgM : ∀ p, g p ≤ M) {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    poissonExtension (densityMeasure g) ε x ≤ M := by
  rw [poissonExtension_withDensity hg hgnn]
  have hint : Integrable fun t => poissonKernel ε x t * g t := by
    refine Integrable.mono' ((integrable_poissonKernel (ε := ε) x).const_mul M)
      ((continuous_poissonKernel hε x).mul hg).aestronglyMeasurable (.of_forall fun t => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (poissonKernel_nonneg hε x t),
      abs_of_nonneg (hgnn t), mul_comm]
    exact mul_le_mul_of_nonneg_right (hgM t) (poissonKernel_nonneg hε x t)
  have hmono : (∫ t, poissonKernel ε x t * g t) ≤ ∫ t, M * poissonKernel ε x t := by
    refine integral_mono hint ((integrable_poissonKernel (ε := ε) x).const_mul M) fun t => ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (hgM t) (poissonKernel_nonneg hε x t)
  rwa [integral_const_mul, integral_poissonKernel hε x, mul_one] at hmono

/-- A bounded continuous density is its own boundary limit: the single field of
`PlemeljBoundary` holds for `g · dx`, by the approximate-identity property of the Poisson
kernel. -/
theorem plemeljBoundary_withDensity (hg : Continuous g) (hgnn : ∀ p, 0 ≤ g p)
    (hgM : ∀ p, |g p| ≤ M) (hgint : Integrable g) (hgone : ∫ p, g p = 1) :
    PlemeljBoundary (cauchyTransform (densityMeasure g)) g := by
  haveI := isProbabilityMeasure_densityMeasure hgnn hgint hgone
  refine ⟨fun x => ?_⟩
  have hrw : ∀ ε : ℝ, 0 < ε →
      -(Real.pi)⁻¹ * (cauchyTransform (densityMeasure g) ((x : ℂ) + (ε : ℂ) * Complex.I)).im
        = ∫ t, poissonKernel ε x t * g t := by
    intro ε hε
    rw [im_cauchyTransform_eq x hε, poissonExtension_withDensity hg hgnn]
    field_simp
  refine Tendsto.congr' ?_ (tendsto_integral_poissonKernel_mul hg hgM x)
  filter_upwards [self_mem_nhdsWithin] with ε hε using (hrw ε hε).symm

/-! ## `integral_eq_phase_density` with every hypothesis discharged -/

/-- `cor:phase-density`'s identification, with no hypothesis left over: for a bounded continuous
probability density `g`, the boundary limit of `-(1/π) Im G` is `g`, and `g` is the density of
the measure against every bounded continuous integrable test function.  Every side condition of
`integral_eq_phase_density` is supplied here, so the theorem is exhibited firing rather than
asserted to be usable. -/
theorem integral_eq_phase_density_of_density (hg : Continuous g) (hgnn : ∀ p, 0 ≤ g p)
    (hgM : ∀ p, |g p| ≤ M) (hgint : Integrable g) (hgone : ∫ p, g p = 1)
    {φ : ℝ → ℝ} {C : ℝ} (hφ : Continuous φ) (hφC : ∀ x, |φ x| ≤ C) (hφint : Integrable φ) :
    ∫ p, φ p ∂(densityMeasure g) = ∫ x, g x * φ x := by
  haveI := isProbabilityMeasure_densityMeasure hgnn hgint hgone
  have hgM' : ∀ p, g p ≤ M := fun p => le_trans (le_abs_self (g p)) (hgM p)
  refine integral_eq_phase_density (G := cauchyTransform (densityMeasure g))
    (b := fun x => M * |φ x|) (fun _ _ => rfl)
    (plemeljBoundary_withDensity hg hgnn hgM hgint hgone) hφ hφC (hφint.abs.const_mul M) ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  refine .of_forall fun x => ?_
  rw [Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (poissonExtension_nonneg hε x)]
  exact mul_le_mul_of_nonneg_right (poissonExtension_withDensity_le hg hgnn hgM' hε x)
    (abs_nonneg (φ x))

/-- A concrete instance with a nonconstant density, so nothing above is hypothetical: the
unit-scale Cauchy density is its own boundary limit and its own Riesz density. -/
theorem integral_eq_phase_density_cauchy :
    ∫ p, poissonKernel 1 0 p ∂(densityMeasure (poissonKernel 1 0))
      = ∫ x, poissonKernel 1 0 x * poissonKernel 1 0 x :=
  integral_eq_phase_density_of_density (M := (Real.pi)⁻¹) (C := (Real.pi)⁻¹)
    (continuous_poissonKernel one_pos 0)
    (fun p => poissonKernel_nonneg one_pos 0 p)
    (fun p => by
      rw [abs_of_nonneg (poissonKernel_nonneg one_pos 0 p)]; exact poissonKernel_one_le p)
    (integrable_poissonKernel 0) (integral_poissonKernel one_pos 0)
    (continuous_poissonKernel one_pos 0)
    (fun x => by
      rw [abs_of_nonneg (poissonKernel_nonneg one_pos 0 x)]; exact poissonKernel_one_le x)
    (integrable_poissonKernel 0)

/-! ## The primitive behind the boundary field -/

/-- `PlemeljBoundary` is exactly the statement that `G` has a *vertical boundary limit* at every
real point.  Given that limit, the density is `-(1/π)` times its imaginary part, with no further
input.

This locates the remaining gap precisely: what `cor:phase-density` still needs is the continuous
extension of `G_{f,k} = -d/dz log 𝔛_k(1/z)` to the band from above, which is analytic
continuation of the selected branch — not potential theory, and not a jump formula.  Nothing in
this development constructs that extension: `Band.BandData` carries one opaque switching set and
the selected branch is not built as an analytic function on a two-sided neighborhood of the
band. -/
theorem plemeljBoundary_of_tendsto {G : ℂ → ℂ} {Gtop : ℝ → ℂ}
    (h : ∀ x : ℝ, Tendsto (fun ε : ℝ => G ((x : ℂ) + (ε : ℂ) * Complex.I)) (𝓝[>] (0 : ℝ))
      (𝓝 (Gtop x))) :
    PlemeljBoundary G (fun x => -(Real.pi)⁻¹ * (Gtop x).im) :=
  ⟨fun x => Tendsto.const_mul _ ((Complex.continuous_im.tendsto _).comp (h x))⟩

/-- **The vertical boundary limit from a continuous extension across the axis.**  If `G` agrees on
the open upper half-plane with a function continuous at every real point, then `G` has a vertical
boundary limit at every real point, equal to that function there.

This is the step that turns an analytic continuation of the selected branch across the band into
the hypothesis `plemeljBoundary_of_tendsto` consumes, so `cor:phase-density`'s dependency sits in a
**type** rather than in prose.

Only continuity is used, not analyticity.  Analytic continuation is how such an extension is
*obtained* for `G_{f,k} = -d/dz log 𝔛_k(1/z)` — nothing here constructs one — but the boundary
limit itself asks no more than continuity at the real point, which is worth separating: it means
the missing ingredient is exactly the extension and not any further boundary regularity. -/
theorem tendsto_vertical_of_continuousAt {G Gext : ℂ → ℂ} (x : ℝ)
    (hcont : ContinuousAt Gext (x : ℂ))
    (hagree : ∀ z : ℂ, 0 < z.im → G z = Gext z) :
    Tendsto (fun ε : ℝ => G ((x : ℂ) + (ε : ℂ) * Complex.I)) (𝓝[>] (0 : ℝ))
      (𝓝 (Gext (x : ℂ))) := by
  have hpathc : Continuous fun ε : ℝ => (x : ℂ) + (ε : ℂ) * Complex.I :=
    continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  have hpath : Tendsto (fun ε : ℝ => (x : ℂ) + (ε : ℂ) * Complex.I) (𝓝[>] (0 : ℝ))
      (𝓝 (x : ℂ)) := by
    have h0 : Tendsto (fun ε : ℝ => (x : ℂ) + (ε : ℂ) * Complex.I) (𝓝[>] (0 : ℝ))
        (𝓝 ((x : ℂ) + (((0 : ℝ) : ℂ)) * Complex.I)) :=
      (hpathc.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
    simpa using h0
  refine (hcont.tendsto.comp hpath).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  refine (hagree _ ?_).symm
  have him : ((x : ℂ) + (ε : ℂ) * Complex.I).im = ε := by simp
  rw [him]
  exact hε

/-- **`cor:phase-density` with its dependency in the type.**  Given an extension of `G` across the
real axis, continuous at every real point and agreeing with `G` above it, the Riesz density is
`-Im(Gext)/π`.  Composing `tendsto_vertical_of_continuousAt` with `plemeljBoundary_of_tendsto`. -/
theorem plemeljBoundary_of_continuousExtension {G Gext : ℂ → ℂ}
    (hcont : ∀ x : ℝ, ContinuousAt Gext (x : ℂ))
    (hagree : ∀ z : ℂ, 0 < z.im → G z = Gext z) :
    PlemeljBoundary G (fun x : ℝ => -(Real.pi)⁻¹ * (Gext (x : ℂ)).im) :=
  plemeljBoundary_of_tendsto (Gtop := fun x : ℝ => Gext (x : ℂ))
    fun x => tendsto_vertical_of_continuousAt x (hcont x) hagree

/-- Non-vacuity of the extension route: the hypotheses are satisfiable and the density comes out
with the sign `Rigidity.phase_density_pos` asserts.  At `Gext = -i` the boundary imaginary part is
`-1`, so the density is `π⁻¹ > 0`.

A witness is worth keeping here because the hypotheses could have been unsatisfiable through a sign
slip in `hagree` — it constrains `G` on the *upper* half-plane, and nothing in the conclusion would
show the difference. -/
theorem plemeljBoundary_extension_nonvacuous :
    PlemeljBoundary (fun _ : ℂ => -Complex.I)
      (fun _ : ℝ => -(Real.pi)⁻¹ * ((-Complex.I : ℂ)).im) :=
  plemeljBoundary_of_continuousExtension (fun _ => continuousAt_const) (fun _ _ => rfl)

/-- The same, written against the boundary phase.  If the vertical boundary limit of `G_{f,k}`
has imaginary part `θ_k'`, the Riesz density is `-θ_k'/π`, which is `eq:phase-law`;
`Rigidity.phase_density_pos` supplies its sign. -/
theorem plemeljBoundary_of_phase {G : ℂ → ℂ} {Gtop : ℝ → ℂ} {θ' : ℝ → ℝ}
    (h : ∀ x : ℝ, Tendsto (fun ε : ℝ => G ((x : ℂ) + (ε : ℂ) * Complex.I)) (𝓝[>] (0 : ℝ))
      (𝓝 (Gtop x)))
    (hphase : ∀ x, (Gtop x).im = θ' x) :
    PlemeljBoundary G (fun x => -(Real.pi)⁻¹ * θ' x) := by
  have hfun : (fun x => -(Real.pi)⁻¹ * (Gtop x).im) = fun x => -(Real.pi)⁻¹ * θ' x :=
    funext fun x => by rw [hphase]
  exact hfun ▸ plemeljBoundary_of_tendsto h

/-! ### The logarithm in `eq:Gk` is not part of the data

`eq:Gk` writes `G_{f,k}(z) = -\frac{d}{dz}\log 𝔛_k(1/z)`, and the extension `cor:phase-density`
needs was recorded as *analytic continuation of the selected branch* of that logarithm.  A branch
is not what is being continued.  Differentiating `exp ∘ L = Y` gives `L' = Y'/Y` at once, so every
analytic branch of `log Y` has the **same** derivative, and the logarithmic derivative is a
single-valued analytic function wherever `Y` is analytic and nonvanishing — with no branch, no cut,
and no choice.

What the extension therefore asks for is analyticity and non-vanishing of `𝔛_k` itself on a
two-sided neighborhood.  That is strictly less than continuing a branch, and it is a statement
about `𝔛_k` alone, with no boundary behavior in it.
-/

/-- **A branch of the logarithm drops out of its own derivative.**  If `L` is any function with
`exp ∘ L = Y` and `L` is differentiable at `z`, then its derivative there is `Y'(z)/Y(z)`,
whatever branch `L` is. -/
theorem hasDerivAt_eq_logDeriv {Y L : ℂ → ℂ} {z L' : ℂ}
    (hL : HasDerivAt L L' z) (hexp : ∀ w, Complex.exp (L w) = Y w) :
    L' = deriv Y z / Y z := by
  have hfun : (fun w => Complex.exp (L w)) = Y := funext hexp
  have hY : HasDerivAt Y (Y z * L') z := by
    have h := hL.cexp
    rw [hfun, hexp z] at h
    exact h
  have hY0 : Y z ≠ 0 := by rw [← hexp z]; exact Complex.exp_ne_zero _
  rw [hY.deriv]
  field_simp

/-- The change of variable of `eq:Gk`.  With `Y(z) = 𝔛_k(1/z)` the two readings of the logarithmic
derivative agree: `Y'(z) = -X'(1/z)/z^2`, so `-Y'/Y` is `X'(1/z)/(z^2 X(1/z))`. -/
theorem hasDerivAt_comp_inv {X : ℂ → ℂ} {z X' : ℂ} (hz : z ≠ 0) (hX : HasDerivAt X X' z⁻¹) :
    HasDerivAt (fun w => X w⁻¹) (-(X' / z ^ 2)) z := by
  have h := hX.comp z (hasDerivAt_inv hz)
  refine h.congr_deriv ?_
  field_simp

/-- **`cor:phase-density` with its dependency reduced to the symbol.**  If `Y` is analytic and
nonvanishing on an open set containing the real axis, and `G` is its logarithmic derivative on the
upper half-plane, then the Riesz density is `-Im(-Y'/Y)/π` at every real point.

Compared with `plemeljBoundary_of_continuousExtension`, whose hypothesis is an extension of `G`
handed over as data, this one *builds* the extension: it is `-Y'/Y`, continuous at each real point
because a complex-differentiable function on an open set has an analytic — hence continuous —
derivative there.  What is left to supply is only that `𝔛_k` is analytic and nonvanishing across
the band. -/
theorem plemeljBoundary_of_analytic_nonvanishing {G Y : ℂ → ℂ} {Ω : Set ℂ}
    (hΩ : IsOpen Ω) (hre : ∀ x : ℝ, (x : ℂ) ∈ Ω)
    (hY : DifferentiableOn ℂ Y Ω) (hY0 : ∀ w ∈ Ω, Y w ≠ 0)
    (hG : ∀ z : ℂ, 0 < z.im → G z = -(deriv Y z / Y z)) :
    PlemeljBoundary G (fun x : ℝ => -(Real.pi)⁻¹ * (-(deriv Y (x : ℂ) / Y (x : ℂ))).im) := by
  have hana : AnalyticOnNhd ℂ Y Ω := hY.analyticOnNhd hΩ
  have hdana : AnalyticOnNhd ℂ (deriv Y) Ω := hana.deriv
  refine plemeljBoundary_of_continuousExtension (Gext := fun z => -(deriv Y z / Y z)) ?_ ?_
  · intro x
    exact (((hdana _ (hre x)).continuousAt).div ((hana _ (hre x)).continuousAt)
      (hY0 _ (hre x))).neg
  · intro z hz
    exact hG z hz

/-- **The boundary limit at one real point, from the symbol near that point.**  `PlemeljBoundary`
is a statement about every real point at once, so
`plemeljBoundary_of_analytic_nonvanishing` asks for the symbol on a neighborhood of the whole
axis.  The mechanism is local, and this is it: analyticity and non-vanishing near `1`
real point give the vertical boundary limit there.  A localized `PlemeljBoundary` would be
assembled from this, one point at a time, with the band and its complement supplying the symbol by
different arguments. -/
theorem tendsto_vertical_of_analytic_nonvanishing {G Y : ℂ → ℂ} {Ω : Set ℂ} (x : ℝ)
    (hΩ : IsOpen Ω) (hx : (x : ℂ) ∈ Ω)
    (hY : DifferentiableOn ℂ Y Ω) (hY0 : ∀ w ∈ Ω, Y w ≠ 0)
    (hG : ∀ z : ℂ, 0 < z.im → G z = -(deriv Y z / Y z)) :
    Tendsto (fun ε : ℝ => G ((x : ℂ) + (ε : ℂ) * Complex.I)) (𝓝[>] (0 : ℝ))
      (𝓝 (-(deriv Y (x : ℂ) / Y (x : ℂ)))) := by
  have hana : AnalyticOnNhd ℂ Y Ω := hY.analyticOnNhd hΩ
  exact tendsto_vertical_of_continuousAt (Gext := fun z => -(deriv Y z / Y z)) x
    ((((hana.deriv _ hx).continuousAt).div ((hana _ hx).continuousAt) (hY0 _ hx)).neg) hG

/-- Non-vacuity: the hypotheses are satisfiable, on `Y = exp`, where `-Y'/Y` is the constant `-1`
and the density is `0`.  The witness is worth keeping because `hre` and `hY0` together are a real
constraint — a `Y` with a zero anywhere on the real axis satisfies neither. -/
theorem plemeljBoundary_of_analytic_nonvanishing_nonvacuous :
    PlemeljBoundary (fun z : ℂ => -(deriv Complex.exp z / Complex.exp z))
      (fun x : ℝ => -(Real.pi)⁻¹ * (-(deriv Complex.exp (x : ℂ) / Complex.exp (x : ℂ))).im) :=
  plemeljBoundary_of_analytic_nonvanishing (Ω := Set.univ) isOpen_univ (fun _ => Set.mem_univ _)
    (Complex.differentiable_exp.differentiableOn) (fun w _ => Complex.exp_ne_zero w)
    (fun _ _ => rfl)

end Increment

/-! ## Axiom-footprint guards -/

/-- info: 'EdreiClass.Increment.poissonExtension_withDensity_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Increment.poissonExtension_withDensity_le

/-- info: 'EdreiClass.Increment.plemeljBoundary_withDensity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Increment.plemeljBoundary_withDensity

/-- info: 'EdreiClass.Increment.integral_eq_phase_density_of_density' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Increment.integral_eq_phase_density_of_density

/-- info: 'EdreiClass.Increment.integral_eq_phase_density_cauchy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Increment.integral_eq_phase_density_cauchy

/-- info: 'EdreiClass.Increment.plemeljBoundary_of_continuousExtension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Increment.plemeljBoundary_of_continuousExtension

/-- info: 'EdreiClass.Increment.plemeljBoundary_extension_nonvacuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Increment.plemeljBoundary_extension_nonvacuous

end EdreiClass
