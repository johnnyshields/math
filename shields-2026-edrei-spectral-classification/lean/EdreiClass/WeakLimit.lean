import EdreiClass.Potential
import Shields.MeasureTheory.CompactIntervalMoments
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.Topology.ContinuousMap.Weierstrass
import Mathlib.RingTheory.MvPolynomial.Symmetric.NewtonIdentities

/-!
# Weak limits of empirical zero measures on a compact interval

Formalizes `shields-2026-edrei-spectral-classification.tex`, §8 «Exterior inverse-root envelopes
and Riesz measures» (`sec:riesz`, `thm:riesz`, `eq:weak-exterior`).

`EdreiClass.Potential` takes the weak convergence `eq:weak-exterior` as a hypothesis, because the
paper's route to it — `L¹_loc` convergence of subharmonic potentials plus the distributional
Laplacian, the paper's `prop:app-L1` — has no substrate in Mathlib.  This file supplies a
different route, available because `thm:sturm` confines every rank-`k` zero to the unit interval:
on a compact interval weak convergence is *equivalent* to convergence of all moments, and the
moments of an empirical zero measure are the normalized power sums of the roots.

What is proved, all for probability measures charging nothing outside a fixed `Set.Icc a b`:

* Convergence of every moment implies weak convergence (`tendsto_of_tendsto_integral_pow`), and
  conversely weak convergence implies convergence of the integral of every continuous function,
  bounded or not (`tendsto_integral_of_tendsto`).  Together they are the equivalence
  `tendsto_iff_tendsto_integral_pow`.
* Two such measures with the same moments coincide (`eq_of_forall_integral_pow_eq`), which is the
  uniqueness half of the Hausdorff moment problem.
* The measures charging nothing outside a fixed compact set form a compact subset of
  `ProbabilityMeasure ℝ` (`isCompact_setOf_measure_compl_eq_zero`), so every sequence of them has
  a weakly convergent subsequence with a limit of the same kind (`exists_subseq_tendsto`).  This
  is Prokhorov's theorem with a constant exhaustion.
* Existence: if every moment sequence converges, the sequence converges weakly to a probability
  measure on the interval (`exists_tendsto_of_forall_exists_tendsto_integral_pow`).
* The `k`-th moment of the empirical measure of a root family is the normalized `k`-th power sum
  of the roots (`integral_pow_empirical`), which is `MvPolynomial.psum` evaluated at the roots
  (`integral_pow_empirical_eq_psum`), so Newton's identities
  (`MvPolynomial.psum_eq_mul_esymm_sub_sum`) express it in the coefficients of the generating
  polynomial.
* `eq:weak-exterior` for a family of empirical zero measures with roots in the unit interval,
  from convergence of the normalized power sums alone
  (`tendsto_empirical_of_tendsto_powerSum`, and
  `exists_tendsto_empirical_of_tendsto_powerSum`, which presupposes no limit measure).  These
  reach the conclusion of `EdreiClass.tendsto_of_missing` without either field of
  `EdreiClass.Missing`, from a single hypothesis about power sums.
* That hypothesis bundle is satisfiable, so it is not a disguised contradiction that would
  discharge everything downstream (`tendsto_empirical_of_tendsto_powerSum_nonvacuous`).

What is NOT proved is that the normalized power sums of the rank-`k` zeros converge.  That is the
remaining input to `thm:riesz`; it is an algebraic statement about the coefficients of the
rank-`k` polynomials, where `prop:app-L1` was an analytic statement about subharmonic functions.

Sorry-free.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal Polynomial BoundedContinuousFunction

namespace EdreiClass

variable {a b : ℝ}

/-! ## Measures concentrated on an interval, and the moment problem there

The compact-interval half of this file -- concentration, the clamp, Weierstrass approximation,
Hausdorff determinacy and the Prokhorov compactness that turns convergent moment sequences into
a weak limit -- is paper-independent, and lives in
`Shields.MeasureTheory.CompactIntervalMoments`, shared across the papers in this repository.
Nothing was dropped in the move and no statement changed; the re-export is so that every
reference below resolves as before.  The clamp is `clampIcc` there, which is the name the
shared module fixes. -/

export Shields (ae_mem_of_measure_compl_eq_zero
  measure_compl_eq_zero_of_ae_mem integrable_of_measure_compl_eq_zero
  abs_integral_sub_integral_le integral_congr_of_eqOn integral_polynomial_eq_sum
  tendsto_integral_polynomial tendsto_of_tendsto_integral_pow eq_of_forall_integral_pow_eq
  clampIcc continuous_clampIcc clampIcc_mem_Icc clampIcc_eq_self tendsto_integral_of_tendsto
  tendsto_iff_tendsto_integral_pow isCompact_setOf_measure_compl_eq_zero exists_subseq_tendsto
  exists_tendsto_of_forall_exists_tendsto_integral_pow)


/-! ## Empirical zero measures and power sums -/

/-- The `k`-th moment of an empirical zero measure is the normalized `k`-th power sum of the
roots. -/
theorem integral_pow_empirical {m : ℕ} (ρ : Fin m → ℝ) (k : ℕ) :
    ∫ x, x ^ k ∂(empirical ρ) = (m : ℝ)⁻¹ * ∑ j, ρ j ^ k :=
  integral_empirical ρ _

/-- The same moment as `MvPolynomial.psum` evaluated at the roots.  Newton's identities,
`MvPolynomial.psum_eq_mul_esymm_sub_sum`, then express it in the elementary symmetric functions
of the roots, i.e. in the coefficients of the polynomial they are the roots of. -/
theorem integral_pow_empirical_eq_psum {m : ℕ} (ρ : Fin m → ℝ) (k : ℕ) :
    ∫ x, x ^ k ∂(empirical ρ)
      = (m : ℝ)⁻¹ * MvPolynomial.aeval ρ (MvPolynomial.psum (Fin m) ℝ k) := by
  rw [integral_pow_empirical]
  simp [MvPolynomial.psum]

/-- `eq:weak-exterior` for a family of empirical zero measures whose roots lie in the unit
interval, from convergence of the normalized power sums alone.  This is the route that replaces
both fields of `EdreiClass.Missing`: `prop:app-L1` and the distributional Laplacian are not
needed, and what remains to be shown about the rank-`k` zeros is that their normalized power sums
converge. -/
theorem tendsto_empirical_of_tendsto_powerSum {m : ℕ → ℕ} {ρ : ∀ n, Fin (m n) → ℝ}
    {μs : ℕ → ProbabilityMeasure ℝ} {μ : ProbabilityMeasure ℝ}
    (hemp : ∀ n, (μs n : Measure ℝ) = empirical (ρ n))
    (hroot : ∀ n j, ρ n j ∈ Set.Icc (0 : ℝ) 1)
    (hμ : (μ : Measure ℝ) (Set.Icc 0 1)ᶜ = 0)
    (hpow : ∀ k : ℕ, Tendsto (fun n => (m n : ℝ)⁻¹ * ∑ j, ρ n j ^ k) atTop
      (𝓝 (∫ x, x ^ k ∂(μ : Measure ℝ)))) :
    Tendsto μs atTop (𝓝 μ) := by
  refine tendsto_of_tendsto_integral_pow (a := 0) (b := 1) (fun n => ?_) hμ fun k => ?_
  · rw [hemp n]
    exact empirical_compl_eq_zero measurableSet_Icc (hroot n)
  · simp_rw [hemp, integral_pow_empirical]
    exact hpow k

/-- The existence form of the previous theorem: no limit measure is presupposed.  If each
normalized power sum of the roots converges to something, the empirical zero measures converge
weakly to a probability measure on the unit interval.  This is `eq:weak-exterior` with the
convergence of the power sums as its only remaining input. -/
theorem exists_tendsto_empirical_of_tendsto_powerSum {m : ℕ → ℕ} {ρ : ∀ n, Fin (m n) → ℝ}
    {μs : ℕ → ProbabilityMeasure ℝ}
    (hemp : ∀ n, (μs n : Measure ℝ) = empirical (ρ n))
    (hroot : ∀ n j, ρ n j ∈ Set.Icc (0 : ℝ) 1)
    (hpow : ∀ k : ℕ, ∃ c : ℝ,
      Tendsto (fun n => (m n : ℝ)⁻¹ * ∑ j, ρ n j ^ k) atTop (𝓝 c)) :
    ∃ μ : ProbabilityMeasure ℝ, (μ : Measure ℝ) (Set.Icc 0 1)ᶜ = 0 ∧ Tendsto μs atTop (𝓝 μ) := by
  refine exists_tendsto_of_forall_exists_tendsto_integral_pow zero_le_one (fun n => ?_) fun k => ?_
  · rw [hemp n]
    exact empirical_compl_eq_zero measurableSet_Icc (hroot n)
  · obtain ⟨c, hc⟩ := hpow k
    exact ⟨c, by simpa only [hemp, integral_pow_empirical] using hc⟩

/-! ## Non-vacuity -/

/-- The concentration hypothesis is satisfiable: a Dirac mass inside the interval charges nothing
outside it. -/
theorem dirac_measure_compl_eq_zero {x : ℝ} (hx : x ∈ Set.Icc a b) :
    (Measure.dirac x) (Set.Icc a b)ᶜ = 0 := by
  rw [Measure.dirac_apply' _ measurableSet_Icc.compl]
  simp [hx]

/-- The hypothesis bundle of `tendsto_empirical_of_tendsto_powerSum` is satisfiable, so it is not
a disguised contradiction that would discharge everything downstream: `n + 1` roots all at the
origin realize it, with the number of roots growing. -/
theorem tendsto_empirical_of_tendsto_powerSum_nonvacuous :
    ∃ (m : ℕ → ℕ) (ρ : ∀ n, Fin (m n) → ℝ) (μs : ℕ → ProbabilityMeasure ℝ)
      (μ : ProbabilityMeasure ℝ),
      (∀ n, (μs n : Measure ℝ) = empirical (ρ n)) ∧ (∀ n j, ρ n j ∈ Set.Icc (0 : ℝ) 1) ∧
      (μ : Measure ℝ) (Set.Icc 0 1)ᶜ = 0 ∧
      (∀ k : ℕ, Tendsto (fun n => (m n : ℝ)⁻¹ * ∑ j, ρ n j ^ k) atTop
        (𝓝 (∫ x, x ^ k ∂(μ : Measure ℝ)))) ∧ ∀ n, m n = n + 1 := by
  have hprob : ∀ n : ℕ, IsProbabilityMeasure (empirical (fun _ : Fin (n + 1) => (0 : ℝ))) :=
    fun n => isProbabilityMeasure_empirical (Nat.succ_ne_zero n) _
  refine ⟨fun n => n + 1, fun _ _ => 0, fun n => ⟨_, hprob n⟩, ⟨_, hprob 0⟩,
    fun _ => rfl, fun _ _ => ⟨le_rfl, zero_le_one⟩, ?_, fun k => ?_, fun _ => rfl⟩
  · exact empirical_compl_eq_zero measurableSet_Icc fun _ => ⟨le_rfl, zero_le_one⟩
  · have key : ∀ n : ℕ, ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ _j : Fin (n + 1), (0 : ℝ) ^ k = (0 : ℝ) ^ k := by
      intro n
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n))]
    have hrhs : ∫ x, x ^ k ∂(empirical (fun _ : Fin (0 + 1) => (0 : ℝ))) = (0 : ℝ) ^ k := by
      rw [integral_pow_empirical]
      exact key 0
    simp only [ProbabilityMeasure.coe_mk, hrhs, key]
    exact tendsto_const_nhds

end EdreiClass
