/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
-/
import ExtSinc.EdgeMonotone
import ExtSinc.MomentDeterminacy

/-!
# The empirical measure of the parameter zeros

`MomentDeterminacy` proves that on a compact interval moment convergence is weak convergence.
This module supplies the object §8 `thm:global-staircase` of
`../shields-2026-exterior-sinc-hierarchies.tex` applies it to: the empirical measure
\[
  \mu_{n,r}=\frac1{n-k}\sum_{j}\delta_{\rho^{(k)}_{n,j}}
\]
of the parameter zeros, which for a Sturm family is available at every level because the zeros
are enumerated by `sturmRoots` and lie in `(u,v)`.

Its moments are exactly the normalized power sums,
`moment (empirical h m) ℓ = m^{-1}∑_i x_i^ℓ`, so `eq:staircase-power-sums` divided by `n-k` is
literally the hypothesis of `tendsto_of_moment_tendsto`.  Chaining the two,
`tendsto_empiricalProb` states `thm:global-staircase`'s conclusion — weak convergence of the
empirical measures — over the power-sum asymptotic alone.

That asymptotic is the one thing left on this side, and it is `thm:exterior-cluster` applied to
`D_{n,k}'/D_{n,k}`.  No subsequence extraction, no tightness and no Prokhorov appear anywhere in
the chain; the paper's "every subsequence has a weakly convergent further subsequence, and the
displayed limit identifies its Stieltjes transform" is replaced by a direct implication.

## Main results

* `empirical`, `isProbabilityMeasure_empirical` — the measure and its total mass.
* `moment_empirical` — **its moments are the normalized power sums**.
* `tendsto_empiricalProb` — `thm:global-staircase`, over `eq:staircase-power-sums`.
* `empirical_eq_of_moment_eq` — the limit is unique, which is what the paper's coincidence of
  subsequential limits amounts to.

Sorry-free.
-/

open scoped ENNReal
open MeasureTheory Filter Topology

namespace ExtSinc

namespace SturmArray

open Polynomial

variable {Q : ℕ → Polynomial ℝ} {u v : ℝ}

/-! ### The measure -/

/-- A zero of `Q m`, as a point of the compact interval `[u, v]`. -/
noncomputable def rootPoint (h : IsSturmFamily Q u v) (m : ℕ) (i : Fin m) : ↥(Set.Icc u v) :=
  ⟨sturmRoots h m i, ((sturmRoots_spec h m).mem i).1.le, ((sturmRoots_spec h m).mem i).2.le⟩

@[simp] theorem rootPoint_coe (h : IsSturmFamily Q u v) (m : ℕ) (i : Fin m) :
    ((rootPoint h m i : ↥(Set.Icc u v)) : ℝ) = sturmRoots h m i := rfl

/-- **The empirical measure of the zeros of `Q m`**, the paper's `μ_{n,r}` at `m = n - k`. -/
noncomputable def empirical (h : IsSturmFamily Q u v) (m : ℕ) : Measure ↥(Set.Icc u v) :=
  (m : ℝ≥0∞)⁻¹ • ∑ i : Fin m, Measure.dirac (rootPoint h m i)

theorem isProbabilityMeasure_empirical (h : IsSturmFamily Q u v) {m : ℕ} (hm : 0 < m) :
    IsProbabilityMeasure (empirical h m) := by
  constructor
  have huniv : (∑ i : Fin m, Measure.dirac (rootPoint h m i)) Set.univ = (m : ℝ≥0∞) := by
    simp
  rw [empirical, Measure.smul_apply, huniv, smul_eq_mul,
    ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr hm.ne') (ENNReal.natCast_ne_top m)]

/-! ### Its moments are the normalized power sums -/

/-- **The moments of the empirical measure are the normalized power sums of the zeros.**  This is
what makes `eq:staircase-power-sums`, divided by `n - k`, the hypothesis of
`MomentDeterminacy.tendsto_of_moment_tendsto` verbatim. -/
theorem moment_empirical (h : IsSturmFamily Q u v) (m : ℕ) (ℓ : ℕ) :
    moment (empirical h m) ℓ = (m : ℝ)⁻¹ * ∑ i : Fin m, sturmRoots h m i ^ ℓ := by
  have hmeas : StronglyMeasurable fun x : ↥(Set.Icc u v) => (x : ℝ) ^ ℓ :=
    (continuous_subtype_val.pow ℓ).stronglyMeasurable
  have hint : ∀ i : Fin m, Integrable (fun x : ↥(Set.Icc u v) => (x : ℝ) ^ ℓ)
      (Measure.dirac (rootPoint h m i)) := fun i =>
    integrable_pow (Measure.dirac (rootPoint h m i)) ℓ
  rw [moment, empirical, integral_smul_measure, integral_finsetSum_measure fun i _ => hint i]
  simp only [integral_dirac' _ _ hmeas, rootPoint_coe, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, smul_eq_mul]

/-! ### `thm:global-staircase`, over the power sums -/

/-- The empirical measures as probability measures, indexed so that no positivity side condition
is carried: `empiricalProb h m` is the measure of the zeros of `Q (m+1)`. -/
noncomputable def empiricalProb (h : IsSturmFamily Q u v) (m : ℕ) :
    ProbabilityMeasure ↥(Set.Icc u v) :=
  ⟨empirical h (m + 1), isProbabilityMeasure_empirical h (Nat.succ_pos m)⟩

@[simp] theorem empiricalProb_coe (h : IsSturmFamily Q u v) (m : ℕ) :
    ((empiricalProb h m : ProbabilityMeasure ↥(Set.Icc u v)) : Measure ↥(Set.Icc u v))
      = empirical h (m + 1) := rfl

/-- **Paper §8 `thm:global-staircase`, over `eq:staircase-power-sums`.**  If the normalized power
sums of the parameter zeros converge to the moments of a probability measure on `[u, v]`, the
empirical measures converge to it weakly.

No tightness, no subsequence extraction, no Prokhorov: the interval is compact, so Weierstrass
turns moment convergence into weak convergence directly. -/
theorem tendsto_empiricalProb (h : IsSturmFamily Q u v)
    {μ : ProbabilityMeasure ↥(Set.Icc u v)}
    (hpow : ∀ ℓ : ℕ, Tendsto
      (fun m : ℕ => ((m + 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (m + 1), sturmRoots h (m + 1) i ^ ℓ)
      atTop (𝓝 (moment (μ : Measure ↥(Set.Icc u v)) ℓ))) :
    Tendsto (empiricalProb h) atTop (𝓝 μ) := by
  refine tendsto_of_moment_tendsto fun ℓ => ?_
  simpa only [empiricalProb_coe, moment_empirical] using hpow ℓ

/-- The limit is unique: two probability measures on the interval with the same moments coincide.
This is what the paper's "all subsequential limits coincide" amounts to once the extraction is
gone. -/
theorem empirical_eq_of_moment_eq {μ ν : Measure ↥(Set.Icc u v)} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hmom : ∀ ℓ, moment μ ℓ = moment ν ℓ) : μ = ν :=
  ext_of_moment_eq hmom

end SturmArray

/-! ### Axiom footprint -/

/--
info: 'ExtSinc.SturmArray.moment_empirical' depends on axioms: [propext,
Classical.choice,
Quot.sound]
-/
#guard_msgs in
#print axioms SturmArray.moment_empirical

/--
info: 'ExtSinc.SturmArray.isProbabilityMeasure_empirical' depends on axioms: [propext,
Classical.choice,
Quot.sound]
-/
#guard_msgs in
#print axioms SturmArray.isProbabilityMeasure_empirical

/--
info: 'ExtSinc.SturmArray.tendsto_empiricalProb' depends on axioms: [propext,
Classical.choice,
Quot.sound]
-/
#guard_msgs in
#print axioms SturmArray.tendsto_empiricalProb

end ExtSinc
