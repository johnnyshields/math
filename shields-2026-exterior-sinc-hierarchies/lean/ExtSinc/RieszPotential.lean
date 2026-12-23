/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
-/
import ExtSinc.RootFactorization
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions

/-!
# The logarithmic potential of the parameter zeros

§8 `cor:exterior-potential` of `../shields-2026-exterior-sinc-hierarchies.tex` states two
identities.  The first,
\[
  \mathcal U_{f,r}(z)=\int_0^{p_r}\log|z-p|\,d\mu_{f,r}(p),
\]
is a pointwise statement off the support; the second, `μ_{f,r} = (2π)^{-1}Δ𝒰_{f,r}`, says the
limiting measure is the Riesz measure of the potential.

Both hold at every finite level, and that is what is proved here.  The potential of the empirical
measure is the normalized log-modulus of the polynomial — `rootPotential_ofReal_eq`, which is the
first identity at level `m` — and its circle average exceeds its center value by exactly the mass
the circle encloses, weighted by `log⁺`: that is `circleAverage_rootPotential`, the Riesz identity
in Jensen's mean-value form.  Mathlib supplies the kernel,
`circleAverage_log_norm_sub_const_eq_log_radius_add_posLog`, which is the two-dimensional
fundamental solution averaged over a circle; the empirical measure being a finite sum, no Fubini
is needed to lift it.

The first identity also **survives the limit**, off the support: there the kernel is continuous on
a compact interval, hence bounded, so weak convergence carries it with no uniform integrability
involved — `tendsto_logPotential_of_tendsto`.  The kernel is unbounded only *on* the support, which
is exactly where the identity is not claimed.

The second identity is proved in the form that **recovers the measure**:
`hasDerivAt_circleAverage_rootPotential` differentiates the circle average in the radius and gets
the enclosed mass over `R`, so `𝒰` determines `μ` outright.  What is not formalized is that
statement's *distributional* phrasing, `μ = (2π)^{-1}Δ𝒰` — Mathlib has distributions and a
Laplacian on them, but not the Riesz measure of a subharmonic function, and the radial-derivative
form above is the classical equivalent.

## Main results

* `rootPotential` — the logarithmic potential of a finite root set.
* `rootPotential_ofReal_eq` — **it is the normalized log-modulus of the polynomial**.
* `circleAverage_rootPotential` — **the Riesz identity in mean-value form**.
* `circleAverage_rootPotential_sub` — the circle average exceeds the center value by the enclosed
  mass, and by nothing when the circle encloses none of it.
* `posLog_defect_term`, `hasDerivAt_logPosLog` — the kernel's jump across its own circle.
* `hasDerivAt_circleAverage_rootPotential` — **the measure recovered from the potential**: the
  circle average's derivative in the radius is the enclosed mass over `R`.
* `tendsto_logPotential_of_tendsto` — **and the potential passes to the limit off the support**.

Sorry-free.
-/

open MeasureTheory Real

namespace ExtSinc

/-- The logarithmic potential of a finite root set, normalized by the number of roots — the
potential of the empirical measure `μ_m = m^{-1}∑_iδ_{x_i}`. -/
noncomputable def rootPotential {m : ℕ} (x : Fin m → ℝ) (z : ℂ) : ℝ :=
  (m : ℝ)⁻¹ * ∑ i, Real.log ‖z - (x i : ℂ)‖

/-! ### The potential is a log-modulus -/

/-- **`cor:exterior-potential`'s first identity, at a finite level.**  The potential of the
empirical measure is the normalized log-modulus of the monic factor. -/
theorem rootPotential_eq_log_norm_prod {m : ℕ} (x : Fin m → ℝ) {z : ℂ}
    (hz : ∀ i, z - (x i : ℂ) ≠ 0) :
    rootPotential x z = (m : ℝ)⁻¹ * Real.log ‖∏ i, (z - (x i : ℂ))‖ := by
  rw [rootPotential, norm_prod, Real.log_prod]
  intro i _
  exact norm_ne_zero_iff.mpr (hz i)

/-- The same against the Sturm member itself: the potential of its zeros is its normalized
log-modulus, corrected by the leading coefficient. -/
theorem rootPotential_ofReal_eq {Q : ℕ → Polynomial ℝ} {u v : ℝ}
    (h : SturmArray.IsSturmFamily Q u v)
    (m : ℕ) {t : ℝ} (ht : ∀ i : Fin m, t ≠ SturmArray.sturmRoots h m i) :
    rootPotential (SturmArray.sturmRoots h m) (t : ℂ)
      = (m : ℝ)⁻¹ * (Real.log |(Q m).eval t| - Real.log |(Q m).leadingCoeff|) := by
  have hsub : ∀ i : Fin m, t - SturmArray.sturmRoots h m i ≠ 0 :=
    fun i => sub_ne_zero.mpr (ht i)
  have hL : (Q m).leadingCoeff ≠ 0 := SturmArray.leadingCoeff_ne_zero h m
  have hnorm : ∀ i : Fin m, ‖(t : ℂ) - ((SturmArray.sturmRoots h m i : ℝ) : ℂ)‖
      = |t - SturmArray.sturmRoots h m i| := by
    intro i
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  have hprodne : (∏ i : Fin m, |t - SturmArray.sturmRoots h m i|) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => abs_ne_zero.mpr (hsub i)
  have habs : |(Q m).eval t|
      = |(Q m).leadingCoeff| * ∏ i : Fin m, |t - SturmArray.sturmRoots h m i| := by
    rw [SturmArray.eval_eq_leadingCoeff_mul_prod h m t, abs_mul, Finset.abs_prod]
  rw [rootPotential, habs, Real.log_mul (abs_ne_zero.mpr hL) hprodne,
    Real.log_prod fun i _ => abs_ne_zero.mpr (hsub i)]
  simp only [hnorm]
  ring

/-! ### The Riesz identity, in mean-value form -/

/-- **The Riesz identity for the empirical measure.**  The circle average of the potential is
`log R` plus the `log⁺`-weighted mass, which is the two-dimensional fundamental solution's
mean-value property summed over the roots.  Mathlib supplies the kernel; the measure being a
finite sum, no Fubini is needed. -/
theorem circleAverage_rootPotential {m : ℕ} (x : Fin m → ℝ) (c : ℂ) {R : ℝ} (hR : R ≠ 0) :
    circleAverage (rootPotential x) c R
      = (m : ℝ)⁻¹ * ∑ i, (Real.log R + Real.posLog (R⁻¹ * ‖c - (x i : ℂ)‖)) := by
  have hint : ∀ i : Fin m,
      CircleIntegrable (fun z : ℂ => Real.log ‖z - (x i : ℂ)‖) c R :=
    fun i => circleIntegrable_log_norm_sub_const R
  have hfun : rootPotential x
      = fun z : ℂ => (m : ℝ)⁻¹ • ∑ i, Real.log ‖z - (x i : ℂ)‖ := by
    funext z
    rw [rootPotential, smul_eq_mul]
  rw [hfun, circleAverage_fun_smul, circleAverage_fun_sum fun i _ => hint i, smul_eq_mul]
  refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
  exact circleAverage_log_norm_sub_const_eq_log_radius_add_posLog hR

/-- The mean-value **defect**: the circle average exceeds the center value by exactly the enclosed
mass, `log⁺` measuring how far each root is inside.  A root outside the circle contributes
nothing, which is the harmonicity of the kernel off its pole. -/
theorem circleAverage_rootPotential_sub {m : ℕ} (x : Fin m → ℝ) (c : ℂ) {R : ℝ} (hR : R ≠ 0) :
    circleAverage (rootPotential x) c R - rootPotential x c
      = (m : ℝ)⁻¹ * ∑ i, (Real.log R + Real.posLog (R⁻¹ * ‖c - (x i : ℂ)‖)
          - Real.log ‖c - (x i : ℂ)‖) := by
  rw [circleAverage_rootPotential x c hR, rootPotential, ← mul_sub, ← Finset.sum_sub_distrib]

/-! ### The measure is recovered from the potential -/

/-- The kernel's mean-value defect, term by term: a root inside the circle contributes
`log(R/d)`, a root outside contributes nothing.  That dichotomy is the whole of the Riesz
measure. -/
theorem posLog_defect_term {R d : ℝ} (hR : 0 < R) (hd : 0 < d) :
    Real.log R + Real.posLog (R⁻¹ * d) - Real.log d
      = if d < R then Real.log R - Real.log d else 0 := by
  have hlog : Real.log (R⁻¹ * d) = Real.log d - Real.log R := by
    rw [Real.log_mul (inv_ne_zero (ne_of_gt hR)) (ne_of_gt hd), Real.log_inv]
    ring
  by_cases hlt : d < R
  · rw [ite_eq_left hlt]
    have hz : Real.posLog (R⁻¹ * d) = 0 := by
      rw [Real.posLog_eq_zero_iff, abs_of_pos (by positivity), inv_mul_eq_div, div_le_one hR]
      exact hlt.le
    rw [hz]
    ring
  · rw [ite_eq_right hlt]
    have h1 : (1 : ℝ) ≤ |R⁻¹ * d| := by
      rw [abs_of_pos (by positivity), inv_mul_eq_div, le_div_iff₀ hR, one_mul]
      exact not_lt.mp hlt
    rw [Real.posLog_eq_log h1, hlog]
    ring

/-- The kernel's circle average has derivative `R^{-1}` in the radius once the root is inside, and
`0` once it is outside — the two-dimensional fundamental solution's defining jump. -/
theorem hasDerivAt_logPosLog {d R : ℝ} (hd : 0 < d) (hR : 0 < R) (hne : d ≠ R) :
    HasDerivAt (fun r : ℝ => Real.log r + Real.posLog (r⁻¹ * d))
      (if d < R then R⁻¹ else 0) R := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · rw [ite_eq_left hlt]
    have hmem : {r : ℝ | d < r} ∈ nhds R :=
      (isOpen_lt continuous_const continuous_id).mem_nhds hlt
    have heq : (fun r : ℝ => Real.log r + Real.posLog (r⁻¹ * d)) =ᶠ[nhds R] Real.log := by
      filter_upwards [hmem] with r hr
      have hr0 : 0 < r := lt_trans hd hr
      have hz : Real.posLog (r⁻¹ * d) = 0 := by
        rw [Real.posLog_eq_zero_iff, abs_of_pos (by positivity), inv_mul_eq_div, div_le_one hr0]
        exact hr.le
      rw [hz, add_zero]
    exact (Real.hasDerivAt_log (ne_of_gt hR)).congr_of_eventuallyEq heq
  · rw [ite_eq_right (not_lt.mpr hgt.le)]
    have hmem : {r : ℝ | r < d} ∈ nhds R :=
      (isOpen_lt continuous_id continuous_const).mem_nhds hgt
    have hmem0 : {r : ℝ | (0 : ℝ) < r} ∈ nhds R :=
      (isOpen_lt continuous_const continuous_id).mem_nhds hR
    have heq : (fun r : ℝ => Real.log r + Real.posLog (r⁻¹ * d))
        =ᶠ[nhds R] fun _ => Real.log d := by
      filter_upwards [hmem, hmem0] with r hr hr0
      have h1 : (1 : ℝ) ≤ |r⁻¹ * d| := by
        rw [abs_of_pos (by positivity), inv_mul_eq_div, le_div_iff₀ hr0, one_mul]
        exact hr.le
      rw [Real.posLog_eq_log h1,
        Real.log_mul (inv_ne_zero (ne_of_gt hr0)) (ne_of_gt hd), Real.log_inv]
      ring
    exact (hasDerivAt_const R (Real.log d)).congr_of_eventuallyEq heq

/-- **The measure is recovered from the potential.**  The circle average's derivative in the
radius is the enclosed mass over `R` — which is what "`μ` is the Riesz measure of `𝒰`" asserts, in
the form that needs no distribution theory.  A root inside contributes `1/R`, a root outside
contributes nothing, and the sum counts. -/
theorem hasDerivAt_circleAverage_rootPotential {m : ℕ} (x : Fin m → ℝ) (c : ℂ) {R : ℝ}
    (hR : 0 < R) (hpos : ∀ i : Fin m, c ≠ (x i : ℂ)) (hgen : ∀ i : Fin m, ‖c - (x i : ℂ)‖ ≠ R) :
    HasDerivAt (fun r : ℝ => circleAverage (rootPotential x) c r)
      ((m : ℝ)⁻¹
        * (((Finset.univ.filter fun i : Fin m => ‖c - (x i : ℂ)‖ < R).card : ℝ) * R⁻¹)) R := by
  classical
  have hd : ∀ i : Fin m, (0 : ℝ) < ‖c - (x i : ℂ)‖ :=
    fun i => norm_pos_iff.mpr (sub_ne_zero.mpr (hpos i))
  -- The circle average, as an explicit function of the radius near `R`.
  have hmem0 : {r : ℝ | (0 : ℝ) < r} ∈ nhds R :=
    (isOpen_lt continuous_const continuous_id).mem_nhds hR
  have heq : (fun r : ℝ => circleAverage (rootPotential x) c r)
      =ᶠ[nhds R] fun r : ℝ =>
        (m : ℝ)⁻¹ * ∑ i, (Real.log r + Real.posLog (r⁻¹ * ‖c - (x i : ℂ)‖)) := by
    filter_upwards [hmem0] with r hr
    exact circleAverage_rootPotential x c (ne_of_gt hr)
  refine HasDerivAt.congr_of_eventuallyEq ?_ heq
  have hsum : HasDerivAt
      (fun r : ℝ => ∑ i, (Real.log r + Real.posLog (r⁻¹ * ‖c - (x i : ℂ)‖)))
      (∑ i : Fin m, (if ‖c - (x i : ℂ)‖ < R then R⁻¹ else 0)) R :=
    HasDerivAt.fun_sum fun i _ => hasDerivAt_logPosLog (hd i) hR (hgen i)
  have hcount : (∑ i : Fin m, (if ‖c - (x i : ℂ)‖ < R then R⁻¹ else 0))
      = ((Finset.univ.filter fun i : Fin m => ‖c - (x i : ℂ)‖ < R).card : ℝ) * R⁻¹ := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  rw [← hcount]
  exact hsum.const_mul _

/-! ### The potential passes to the limit off the support -/

/-- **`cor:exterior-potential`'s first identity survives `n → ∞`, off the support.**  There the
kernel `p ↦ log|z - p|` is continuous on a compact interval, hence *bounded*, so weak convergence
alone carries the potential — no uniform integrability is involved.  The kernel is unbounded only
*on* the support, which is precisely where the identity is not claimed. -/
theorem tendsto_logPotential_of_tendsto {a b : ℝ} {ι : Type*} {F : Filter ι}
    {μs : ι → ProbabilityMeasure ↥(Set.Icc a b)} {μ : ProbabilityMeasure ↥(Set.Icc a b)}
    (h : Filter.Tendsto μs F (nhds μ)) {z : ℝ} (hz : b < z) :
    Filter.Tendsto
      (fun i => ∫ x, Real.log |z - (x : ℝ)| ∂(μs i : Measure ↥(Set.Icc a b))) F
      (nhds (∫ x, Real.log |z - (x : ℝ)| ∂(μ : Measure ↥(Set.Icc a b)))) := by
  have hne : ∀ x : ↥(Set.Icc a b), |z - (x : ℝ)| ≠ 0 := by
    intro x
    have hx : (x : ℝ) ≤ b := x.2.2
    exact abs_ne_zero.mpr (ne_of_gt (by linarith))
  have hcont : Continuous fun x : ↥(Set.Icc a b) => Real.log |z - (x : ℝ)| :=
    Continuous.log ((continuous_const.sub continuous_subtype_val).abs) hne
  exact (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp h)
    (BoundedContinuousFunction.mkOfCompact ⟨_, hcont⟩)

/-! ### The flux form, and where the `2π` comes from -/

/-- **The flux form of `eq:exterior-riesz`.**  The radial derivative of the circle average times
the circumference `2πR` is `2π` times the enclosed mass.  That is Green's identity for this
potential against a radial cutoff, and it is where the `(2π)^{-1}` of `μ = (2π)^{-1}Δ𝒰` comes
from: the flux of the fundamental solution through a circle is `2π`, whatever the radius. -/
theorem circleFlux_rootPotential {m : ℕ} (x : Fin m → ℝ) (c : ℂ) {R : ℝ}
    (hR : 0 < R) (hpos : ∀ i : Fin m, c ≠ (x i : ℂ)) (hgen : ∀ i : Fin m, ‖c - (x i : ℂ)‖ ≠ R) :
    2 * Real.pi * R * deriv (fun r : ℝ => circleAverage (rootPotential x) c r) R
      = 2 * Real.pi *
        ((m : ℝ)⁻¹ * ((Finset.univ.filter fun i : Fin m => ‖c - (x i : ℂ)‖ < R).card : ℝ)) := by
  classical
  rw [(hasDerivAt_circleAverage_rootPotential x c hR hpos hgen).deriv]
  field_simp

/-! ### Harmonicity off the support -/

/-- **The potential is harmonic off the roots**, so its Laplacian vanishes on a neighborhood of
every point off the support — that is the second component of `HarmonicAt`.  This is the classical
half of `μ = (2π)^{-1}Δ𝒰`: away from the support both sides are zero.  Mathlib supplies it
directly, `log ‖f‖` being harmonic wherever `f` is analytic and nonvanishing, applied to the root
product. -/
theorem harmonicAt_rootPotential {m : ℕ} (x : Fin m → ℝ) {z : ℂ}
    (hz : ∀ i, z - (x i : ℂ) ≠ 0) : InnerProductSpace.HarmonicAt (rootPotential x) z := by
  classical
  set f : ℂ → ℂ := fun w => ∏ i, (w - (x i : ℂ)) with hf
  have hfa : AnalyticAt ℂ f z :=
    Finset.analyticAt_fun_prod _ fun i _ => analyticAt_id.sub analyticAt_const
  have hfz : f z ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hz i
  have hharm : InnerProductSpace.HarmonicAt (((m : ℝ)⁻¹ : ℝ) • fun w => Real.log ‖f w‖) z :=
    (hfa.harmonicAt_log_norm hfz).const_smul
  refine (InnerProductSpace.harmonicAt_congr_nhds ?_).mpr hharm
  have hne : ∀ i : Fin m, ∀ᶠ w in nhds z, w - (x i : ℂ) ≠ 0 := fun i =>
    (continuousAt_id.sub continuousAt_const).eventually_ne (hz i)
  filter_upwards [Filter.eventually_all.mpr hne] with w hw
  simp only [Pi.smul_apply, smul_eq_mul]
  exact rootPotential_eq_log_norm_prod x hw

/-! ### Axiom footprint -/

/--
info: 'ExtSinc.rootPotential_eq_log_norm_prod' depends on axioms: [propext,
Classical.choice,
Quot.sound]
-/
#guard_msgs in
#print axioms rootPotential_eq_log_norm_prod

/--
info: 'ExtSinc.harmonicAt_rootPotential' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms harmonicAt_rootPotential

/--
info: 'ExtSinc.circleFlux_rootPotential' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms circleFlux_rootPotential

/--
info: 'ExtSinc.rootPotential_ofReal_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms rootPotential_ofReal_eq

/--
info: 'ExtSinc.circleAverage_rootPotential' depends on axioms: [propext,
Classical.choice,
Quot.sound]
-/
#guard_msgs in
#print axioms circleAverage_rootPotential

/--
info: 'ExtSinc.tendsto_logPotential_of_tendsto' depends on axioms: [propext,
Classical.choice,
Quot.sound]
-/
#guard_msgs in
#print axioms tendsto_logPotential_of_tendsto

end ExtSinc
