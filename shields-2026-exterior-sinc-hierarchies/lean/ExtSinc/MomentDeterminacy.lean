/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
-/
import Mathlib

/-!
# Moments on a compact interval: determinacy and convergence

Formalizes the measure-theoretic step of `../shields-2026-exterior-sinc-hierarchies.tex`, §8
`thm:global-staircase`.  Its proof reads: *"Every subsequence has a weakly convergent further
subsequence; the displayed limit identifies its Stieltjes transform, so all subsequential limits
coincide."*  Both halves of that are here, and neither needs compactness of the space of
measures.

The empirical measures `μ_{n,r}` all live on the fixed compact interval `[0, p_r]`, so
Weierstrass applies: every continuous function on the interval is a uniform limit of
polynomials.  A probability measure integrates a polynomial to a finite combination of its
moments, so

* two measures with the same moments integrate every continuous function alike, hence are equal
  — the "all subsequential limits coincide" step;
* if the moments converge, then for each bounded continuous `f` an `ε/4` polynomial
  approximation gives `|∫f dμₙ - ∫f dμ| ≤ 3ε/4` eventually, which is exactly weak convergence.

The second replaces the subsequence extraction outright: no tightness, no Prokhorov, and no
compactness of the space of probability measures is used, because a uniform approximation is
available on a compact interval and the moment hypothesis is already the convergence of every
polynomial integral.

## Main results

* `moment` — the `ℓ`-th moment of a measure on `Set.Icc a b`.
* `integral_polynomial_eq` — a polynomial integral is a finite combination of moments.
* `ext_of_moment_eq` — **moments determine the measure**.
* `tendsto_of_moment_tendsto` — **moment convergence is weak convergence**.

The moment form is the one §8 feeds: `eq:staircase-power-sums` says
`∑_j (ρ^{(k)}_{n,j})^ℓ = n·m_ℓ^{(r)} + γ_ℓ^{(r)} + O(q^n)`, and dividing by `n - k` is exactly
convergence of the `ℓ`-th moment of `μ_{n,r}` to `m_ℓ^{(r)}`.  So what §8 still needs is that
*input*, which is `thm:exterior-cluster` applied to `D_{n,k}'/D_{n,k}` — and that waits on §6
being wired to the actual determinants rather than to the abstract `B`, `G`, `a`, `b` of
`ClusterResidue`.

Sorry-free.
-/

open MeasureTheory Filter Topology Metric

namespace ExtSinc

variable {a b : ℝ}

/-! ### Setup -/

/-- The `ℓ`-th moment of a measure on a compact interval. -/
noncomputable def moment (μ : Measure ↥(Set.Icc a b)) (ℓ : ℕ) : ℝ := ∫ x, (x : ℝ) ^ ℓ ∂μ

/-- A continuous function on the interval is integrable against any finite measure: the space is
compact, so it is bounded. -/
theorem integrable_continuousMap (μ : Measure ↥(Set.Icc a b)) [IsFiniteMeasure μ]
    (g : C(↥(Set.Icc a b), ℝ)) : Integrable (fun x => g x) μ :=
  (BoundedContinuousFunction.mkOfCompact g).integrable μ

theorem integrable_pow (μ : Measure ↥(Set.Icc a b)) [IsFiniteMeasure μ] (i : ℕ) :
    Integrable (fun x : ↥(Set.Icc a b) => (x : ℝ) ^ i) μ :=
  integrable_continuousMap μ ⟨fun x : ↥(Set.Icc a b) => (x : ℝ) ^ i, by fun_prop⟩

/-! ### Weierstrass on the interval -/

/-- **Every continuous function on the interval is uniformly approximated by polynomials.**
This is `polynomialFunctions_closure_eq_top`, unpacked. -/
theorem exists_polynomial_norm_sub_lt (g : C(↥(Set.Icc a b), ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ q : Polynomial ℝ, ‖g - Polynomial.toContinuousMapOn q (Set.Icc a b)‖ < ε := by
  have htop : (polynomialFunctions (Set.Icc a b)).topologicalClosure = ⊤ :=
    polynomialFunctions_closure_eq_top a b
  have hmem : g ∈ closure ((polynomialFunctions (Set.Icc a b) : Subalgebra ℝ _) : Set _) := by
    rw [← Subalgebra.topologicalClosure_coe, htop]
    trivial
  obtain ⟨p, hp, hdist⟩ := Metric.mem_closure_iff.mp hmem ε hε
  rw [SetLike.mem_coe, polynomialFunctions] at hp
  obtain ⟨q, -, rfl⟩ := hp
  exact ⟨q, by rwa [dist_eq_norm] at hdist⟩

/-! ### Polynomial integrals are moment combinations -/

/-- The integral of a polynomial is the corresponding finite combination of moments. -/
theorem integral_polynomial_eq (μ : Measure ↥(Set.Icc a b)) [IsFiniteMeasure μ]
    (q : Polynomial ℝ) :
    ∫ x, q.eval (x : ℝ) ∂μ
      = ∑ i ∈ Finset.range (q.natDegree + 1), q.coeff i * moment μ i := by
  have hpt : (fun x : ↥(Set.Icc a b) => q.eval (x : ℝ))
      = fun x : ↥(Set.Icc a b) =>
        ∑ i ∈ Finset.range (q.natDegree + 1), q.coeff i * (x : ℝ) ^ i := by
    funext x
    exact Polynomial.eval_eq_sum_range (x : ℝ)
  rw [hpt, integral_finsetSum _ fun i _ => (integrable_pow μ i).const_mul _]
  exact Finset.sum_congr rfl fun i _ => integral_const_mul _ _

/-- Replacing a continuous function by a polynomial costs at most the sup-norm of the
difference. -/
theorem abs_integral_sub_polynomial_le (ν : Measure ↥(Set.Icc a b)) [IsProbabilityMeasure ν]
    (g : C(↥(Set.Icc a b), ℝ)) (q : Polynomial ℝ) :
    |(∫ x, g x ∂ν) - ∫ x, q.eval (x : ℝ) ∂ν|
      ≤ ‖g - Polynomial.toContinuousMapOn q (Set.Icc a b)‖ := by
  have hsub : (∫ x, g x ∂ν) - (∫ x, q.eval (x : ℝ) ∂ν)
      = ∫ x, (g x - q.eval (x : ℝ)) ∂ν :=
    (integral_sub (integrable_continuousMap ν g)
      (integrable_continuousMap ν (Polynomial.toContinuousMapOn q (Set.Icc a b)))).symm
  rw [hsub]
  have hbd : ∀ x : ↥(Set.Icc a b), ‖g x - q.eval (x : ℝ)‖
      ≤ ‖g - Polynomial.toContinuousMapOn q (Set.Icc a b)‖ := by
    intro x
    exact (g - Polynomial.toContinuousMapOn q (Set.Icc a b)).norm_coe_le_norm x
  have := norm_integral_le_of_norm_le_const (μ := ν)
    (f := fun x : ↥(Set.Icc a b) => g x - q.eval (x : ℝ))
    (Filter.Eventually.of_forall hbd)
  simpa using this

/-! ### Determinacy -/

/-- Two probability measures with the same moments integrate every continuous function alike. -/
theorem integral_eq_of_moment_eq {μ ν : Measure ↥(Set.Icc a b)} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (h : ∀ ℓ, moment μ ℓ = moment ν ℓ)
    (g : C(↥(Set.Icc a b), ℝ)) : (∫ x, g x ∂μ) = ∫ x, g x ∂ν := by
  have key : ∀ ε : ℝ, 0 < ε → |(∫ x, g x ∂μ) - ∫ x, g x ∂ν| ≤ 2 * ε := by
    intro ε hε
    obtain ⟨q, hq⟩ := exists_polynomial_norm_sub_lt g hε
    have hpoly : (∫ x, q.eval (x : ℝ) ∂μ) = ∫ x, q.eval (x : ℝ) ∂ν := by
      rw [integral_polynomial_eq, integral_polynomial_eq]
      exact Finset.sum_congr rfl fun i _ => by rw [h i]
    have hμ := abs_integral_sub_polynomial_le μ g q
    have hν := abs_integral_sub_polynomial_le ν g q
    have hν' : |(∫ x, g x ∂ν) - ∫ x, q.eval (x : ℝ) ∂μ|
        ≤ ‖g - Polynomial.toContinuousMapOn q (Set.Icc a b)‖ := by
      rw [hpoly]; exact hν
    have htri := abs_sub_le (∫ x, g x ∂μ) (∫ x, q.eval (x : ℝ) ∂μ) (∫ x, g x ∂ν)
    rw [abs_sub_comm (∫ x, q.eval (x : ℝ) ∂μ) (∫ x, g x ∂ν)] at htri
    linarith
  have h0 : |(∫ x, g x ∂μ) - ∫ x, g x ∂ν| ≤ 0 := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have := key (ε / 4) (by linarith)
    linarith
  exact sub_eq_zero.mp (abs_nonpos_iff.mp h0)

/-- **Moments determine a probability measure on a compact interval.**  This is the step that
makes the subsequential limits of §8 coincide. -/
theorem ext_of_moment_eq {μ ν : Measure ↥(Set.Icc a b)} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (h : ∀ ℓ, moment μ ℓ = moment ν ℓ) : μ = ν := by
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => ?_
  exact integral_eq_of_moment_eq h f.toContinuousMap

/-! ### Convergence -/

/-- **Moment convergence is weak convergence, on a compact interval.**  For each bounded
continuous `f`, an `ε/4` polynomial approximation costs `ε/4` against every probability measure,
and the moment hypothesis handles the polynomial.  No tightness, no subsequence extraction, and
no compactness of the space of measures enters. -/
theorem tendsto_of_moment_tendsto {ι : Type*} {F : Filter ι}
    {μs : ι → ProbabilityMeasure ↥(Set.Icc a b)} {μ : ProbabilityMeasure ↥(Set.Icc a b)}
    (h : ∀ ℓ : ℕ, Tendsto (fun i => moment (μs i : Measure ↥(Set.Icc a b)) ℓ) F
      (𝓝 (moment (μ : Measure ↥(Set.Icc a b)) ℓ))) :
    Tendsto μs F (𝓝 μ) := by
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  intro f
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨q, hq⟩ := exists_polynomial_norm_sub_lt f.toContinuousMap
    (show (0 : ℝ) < ε / 4 by linarith)
  have hpoly : Tendsto (fun i => ∫ x, q.eval (x : ℝ) ∂(μs i : Measure ↥(Set.Icc a b))) F
      (𝓝 (∫ x, q.eval (x : ℝ) ∂(μ : Measure ↥(Set.Icc a b)))) := by
    simp_rw [integral_polynomial_eq]
    exact tendsto_finsetSum _ fun i _ => (h i).const_mul _
  filter_upwards [Metric.tendsto_nhds.mp hpoly (ε / 4) (by linarith)] with i hi
  have hμs : |(∫ x, f x ∂(μs i : Measure ↥(Set.Icc a b)))
      - ∫ x, q.eval (x : ℝ) ∂(μs i : Measure ↥(Set.Icc a b))|
      ≤ ‖f.toContinuousMap - Polynomial.toContinuousMapOn q (Set.Icc a b)‖ :=
    abs_integral_sub_polynomial_le (μs i : Measure ↥(Set.Icc a b)) f.toContinuousMap q
  have hμ : |(∫ x, f x ∂(μ : Measure ↥(Set.Icc a b)))
      - ∫ x, q.eval (x : ℝ) ∂(μ : Measure ↥(Set.Icc a b))|
      ≤ ‖f.toContinuousMap - Polynomial.toContinuousMapOn q (Set.Icc a b)‖ :=
    abs_integral_sub_polynomial_le (μ : Measure ↥(Set.Icc a b)) f.toContinuousMap q
  rw [Real.dist_eq] at hi ⊢
  have habs : |(∫ x, f x ∂(μs i : Measure ↥(Set.Icc a b))) - ∫ x, f x ∂(μ : Measure ↥(Set.Icc a b))|
      ≤ |(∫ x, f x ∂(μs i : Measure ↥(Set.Icc a b)))
          - ∫ x, q.eval (x : ℝ) ∂(μs i : Measure ↥(Set.Icc a b))|
        + |(∫ x, q.eval (x : ℝ) ∂(μs i : Measure ↥(Set.Icc a b)))
            - ∫ x, q.eval (x : ℝ) ∂(μ : Measure ↥(Set.Icc a b))|
        + |(∫ x, q.eval (x : ℝ) ∂(μ : Measure ↥(Set.Icc a b)))
            - ∫ x, f x ∂(μ : Measure ↥(Set.Icc a b))| := by
    have h1 := abs_sub_le ((∫ x, f x ∂(μs i : Measure ↥(Set.Icc a b))))
      (∫ x, q.eval (x : ℝ) ∂(μs i : Measure ↥(Set.Icc a b)))
      (∫ x, f x ∂(μ : Measure ↥(Set.Icc a b)))
    have h2 := abs_sub_le (∫ x, q.eval (x : ℝ) ∂(μs i : Measure ↥(Set.Icc a b)))
      (∫ x, q.eval (x : ℝ) ∂(μ : Measure ↥(Set.Icc a b)))
      (∫ x, f x ∂(μ : Measure ↥(Set.Icc a b)))
    linarith
  have hlast : |(∫ x, q.eval (x : ℝ) ∂(μ : Measure ↥(Set.Icc a b)))
      - ∫ x, f x ∂(μ : Measure ↥(Set.Icc a b))| ≤ ε / 4 := by
    rw [abs_sub_comm]
    linarith
  have hfirst : |(∫ x, f x ∂(μs i : Measure ↥(Set.Icc a b)))
      - ∫ x, q.eval (x : ℝ) ∂(μs i : Measure ↥(Set.Icc a b))| ≤ ε / 4 := by linarith
  linarith

/-! ### Axiom footprint -/

/--
info: 'ExtSinc.exists_polynomial_norm_sub_lt' depends on axioms: [propext,
Classical.choice,
Quot.sound]
-/
#guard_msgs in
#print axioms exists_polynomial_norm_sub_lt

/-- info: 'ExtSinc.integral_polynomial_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms integral_polynomial_eq

/-- info: 'ExtSinc.ext_of_moment_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ext_of_moment_eq

/--
info: 'ExtSinc.tendsto_of_moment_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms tendsto_of_moment_tendsto

end ExtSinc
