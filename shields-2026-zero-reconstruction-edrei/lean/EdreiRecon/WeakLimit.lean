import EdreiRecon.Potential
import Shields.MeasureTheory.CompactIntervalMoments
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.Topology.ContinuousMap.Weierstrass
import Mathlib.RingTheory.MvPolynomial.Symmetric.NewtonIdentities

/-!
[COPIED] from edrei-spectral-classification/lean/EdreiClass/WeakLimit.lean

# Weak limits from moments on a compact interval

Formalizes `shields-2026-zero-reconstruction-edrei.tex`, §3.2 «Exact power sums»
(`subsec:scalar-powers`, `thm:power-sums`), §3.5 (`lem:reflection-duality`, `eq:mu-reflection`),
§4.4 «Topological stability» (`cor:topological-embedding`), and the weak convergence
`eq:weak-exterior` of the quoted `thm:riesz`.

Three places in the paper turn convergence of moments into weak convergence and cite Hausdorff
determinacy on the compact `[0,1]` for the step: the proof of `thm:power-sums` ("convergence of
every moment and Hausdorff determinacy give weak convergence"), the leg `(2) ⟹ (1)` of
`cor:topological-embedding` ("every moment of `μ_m` converges, and Hausdorff determinacy on the
compact `[0,1]` gives (1)"), and the converse direction of `thm:spectral-image`.  This file
proves that step and the equivalence it is half of.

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
* The same four statements on `[0,1]`, with the concentration hypothesis written as
  `∀ᵐ p ∂ν, p ∈ Set.Icc 0 1`, which is the form `EdreiRecon.Stability` states its hypotheses in:
  `tendsto_of_tendsto_moment`, `eq_of_forall_moment_eq`, `exists_tendsto_of_forall_exists_moment`.
  `tendsto_of_tendsto_moment` is what the leg `(2) ⟹ (1)` of `cor:topological-embedding`
  consumes.
* The `k`-th moment of the empirical measure of a root family is the normalized `k`-th power sum
  of the roots (`integral_pow_empirical`), which is `MvPolynomial.psum` evaluated at the roots
  (`integral_pow_empirical_eq_psum`), so Newton's identities
  (`MvPolynomial.psum_eq_mul_esymm_sub_sum`) express it in the coefficients of the generating
  polynomial.
* Weak convergence of a family of empirical zero measures with roots in `[0,1]`, from convergence
  of the normalized power sums alone (`tendsto_empirical_of_tendsto_powerSum`, and
  `exists_tendsto_empirical_of_tendsto_powerSum`, which presupposes no limit measure).  This is
  the weak convergence of `thm:power-sums` and `eq:weak-exterior`, reached without the
  potential-theoretic route: neither field of `EdreiRecon.Missing` is used.
* `thm:power-sums` itself: the exact power sums `eq:exact-powers`,
  `∑_j ρ_{n,j}^ℓ = n m_ℓ + γ_ℓ` with all roots in `[0,1]`, force the empirical measures to
  converge weakly to a probability measure on `[0,1]` whose `ℓ`-th moment is exactly `m_ℓ`
  (`exists_tendsto_empirical_of_exact_powers`).  The correction sequence `γ` is arbitrary; only
  its independence of `n` is used.
* The weak-limit half of `lem:reflection-duality`: if the zeros of the reflected polynomials are
  the reflections of the original zeros at every degree, the reflected empirical measures converge
  to the pushforward of the limit, which is `eq:mu-reflection`
  (`exists_tendsto_empirical_reflect`).  No second power-sum hypothesis is needed.
* The hypothesis bundles are satisfiable, so they are not disguised contradictions that would
  discharge everything downstream (`tendsto_empirical_of_tendsto_powerSum_nonvacuous`,
  `exact_powers_nonvacuous`).

What is NOT proved is that the normalized power sums of the rank-`k` zeros converge for `k > 1`.
That is the remaining input to `eq:weak-exterior` at higher rank; it is an algebraic statement
about the coefficients of the rank-`k` polynomials.  At rank one `eq:exact-powers` supplies it,
which is why `thm:power-sums` closes here and `thm:riesz` does not.

Sorry-free.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal Polynomial BoundedContinuousFunction

namespace EdreiRecon
variable {a b : ℝ}

/-! ## Measures concentrated on an interval, and the moment problem there

The compact-interval half of this file -- concentration, the clamp, Weierstrass approximation,
Hausdorff determinacy and the Prokhorov compactness that turns convergent moment sequences into
a weak limit -- is paper-independent, and lives in
`Shields.MeasureTheory.CompactIntervalMoments`, shared across the papers in this repository.
Nothing was dropped in the move and no statement changed; the re-export is so that every
reference below resolves as before. -/

export Shields (ae_mem_of_measure_compl_eq_zero
  measure_compl_eq_zero_of_ae_mem integrable_of_measure_compl_eq_zero
  abs_integral_sub_integral_le integral_congr_of_eqOn integral_polynomial_eq_sum
  tendsto_integral_polynomial tendsto_of_tendsto_integral_pow eq_of_forall_integral_pow_eq
  clampIcc continuous_clampIcc clampIcc_mem_Icc clampIcc_eq_self tendsto_integral_of_tendsto
  tendsto_iff_tendsto_integral_pow isCompact_setOf_measure_compl_eq_zero exists_subseq_tendsto
  exists_tendsto_of_forall_exists_tendsto_integral_pow)

/-! ## Hausdorff determinacy on `[0,1]`, in the form `cor:topological-embedding` consumes

The three statements above, specialized to the unit interval and with the concentration
hypothesis written as `∀ᵐ p ∂ν, p ∈ Set.Icc 0 1`.  That is how `EdreiRecon.Stability` states its
hypotheses, and `tendsto_of_tendsto_moment` is exactly the step the paper calls "Hausdorff
determinacy on the compact `[0,1]`" in the leg `(2) ⟹ (1)` of `cor:topological-embedding`.
Nothing about the family is assumed beyond the concentration: these hold for arbitrary
probability measures on `[0,1]`, not only for empirical measures of root families.
-/

/-- **Hausdorff moment determinacy on `[0,1]`, convergence form.**  If `μ_m` and `μ` are
probability measures on `[0,1]` and `∫ p^ℓ dμ_m → ∫ p^ℓ dμ` for every `ℓ`, then `μ_m ⇒ μ`
weakly. -/
theorem tendsto_of_tendsto_moment {ι : Type*} {L : Filter ι}
    {μs : ι → ProbabilityMeasure ℝ} {μ : ProbabilityMeasure ℝ}
    (hμs : ∀ i, ∀ᵐ p ∂(μs i : Measure ℝ), p ∈ Set.Icc (0 : ℝ) 1)
    (hμ : ∀ᵐ p ∂(μ : Measure ℝ), p ∈ Set.Icc (0 : ℝ) 1)
    (hmom : ∀ ℓ : ℕ, Tendsto (fun i => ∫ p, p ^ ℓ ∂(μs i : Measure ℝ)) L
      (𝓝 (∫ p, p ^ ℓ ∂(μ : Measure ℝ)))) :
    Tendsto μs L (𝓝 μ) :=
  tendsto_of_tendsto_integral_pow (fun i => measure_compl_eq_zero_of_ae_mem (hμs i))
    (measure_compl_eq_zero_of_ae_mem hμ) hmom

/-- **Hausdorff moment determinacy on `[0,1]`, uniqueness form.**  Two probability measures on
`[0,1]` with the same moments are equal. -/
theorem eq_of_forall_moment_eq {μ ν : ProbabilityMeasure ℝ}
    (hμ : ∀ᵐ p ∂(μ : Measure ℝ), p ∈ Set.Icc (0 : ℝ) 1)
    (hν : ∀ᵐ p ∂(ν : Measure ℝ), p ∈ Set.Icc (0 : ℝ) 1)
    (h : ∀ ℓ : ℕ, ∫ p, p ^ ℓ ∂(μ : Measure ℝ) = ∫ p, p ^ ℓ ∂(ν : Measure ℝ)) : μ = ν :=
  eq_of_forall_integral_pow_eq (measure_compl_eq_zero_of_ae_mem hμ)
    (measure_compl_eq_zero_of_ae_mem hν) h

/-- **Hausdorff moment determinacy on `[0,1]`, existence form.**  If every moment sequence of a
sequence of probability measures on `[0,1]` converges, the sequence converges weakly to a
probability measure on `[0,1]`.  No limit measure is presupposed. -/
theorem exists_tendsto_of_forall_exists_moment {μs : ℕ → ProbabilityMeasure ℝ}
    (hμs : ∀ n, ∀ᵐ p ∂(μs n : Measure ℝ), p ∈ Set.Icc (0 : ℝ) 1)
    (hmom : ∀ ℓ : ℕ, ∃ c : ℝ, Tendsto (fun n => ∫ p, p ^ ℓ ∂(μs n : Measure ℝ)) atTop (𝓝 c)) :
    ∃ μ : ProbabilityMeasure ℝ, (∀ᵐ p ∂(μ : Measure ℝ), p ∈ Set.Icc (0 : ℝ) 1) ∧
      Tendsto μs atTop (𝓝 μ) := by
  obtain ⟨μ, hμ, hlim⟩ := exists_tendsto_of_forall_exists_tendsto_integral_pow zero_le_one
    (fun n => measure_compl_eq_zero_of_ae_mem (hμs n)) hmom
  exact ⟨μ, ae_mem_of_measure_compl_eq_zero hμ, hlim⟩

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

/-- Weak convergence of a family of empirical zero measures whose roots lie in the unit interval,
from convergence of the normalized power sums alone.  This is the weak convergence of
`thm:power-sums`, and of `eq:weak-exterior` at higher rank; it replaces both fields of
`EdreiRecon.Missing`. -/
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
weakly to a probability measure on the unit interval. -/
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

/-! ## `thm:power-sums`

The exact power sums `eq:exact-powers` are `∑_{j=1}^{n-1} ρ_{n,j}^ℓ = n m_ℓ + γ_ℓ`, with `m_ℓ`
and `γ_ℓ` independent of `n`.  Below the family is indexed by the number `M n` of roots, so the
paper's `n` is `M n + 1`; only the independence of `m` and `γ` from `n`, and `M n → ∞`, are used.
The normalized power sum is then `m_ℓ + (M n)⁻¹ (m_ℓ + γ_ℓ)`, which converges to `m_ℓ`, so the
empirical measures converge weakly to a probability measure on `[0,1]` whose `ℓ`-th moment is
`m_ℓ` for every `ℓ ≥ 1`.
-/

/-- The normalized power sums implied by `eq:exact-powers` converge to `m_ℓ`. -/
theorem tendsto_normalized_powerSum_of_exact_powers {M : ℕ → ℕ} {ρ : ∀ n, Fin (M n) → ℝ}
    {mom γ : ℕ → ℝ} (hM : Tendsto M atTop atTop) (hM0 : ∀ n, M n ≠ 0)
    {ℓ : ℕ} (hpow : ∀ n, ∑ j, ρ n j ^ ℓ = ((M n : ℝ) + 1) * mom ℓ + γ ℓ) :
    Tendsto (fun n => (M n : ℝ)⁻¹ * ∑ j, ρ n j ^ ℓ) atTop (𝓝 (mom ℓ)) := by
  have hinv : Tendsto (fun n => (M n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hM)
  have hcast : ∀ n, ((M n : ℝ)) ≠ 0 := fun n => Nat.cast_ne_zero.mpr (hM0 n)
  have hrw : ∀ n, (M n : ℝ)⁻¹ * ∑ j, ρ n j ^ ℓ
      = mom ℓ + (M n : ℝ)⁻¹ * (mom ℓ + γ ℓ) := by
    intro n
    have hn : (M n : ℝ) ≠ 0 := hcast n
    rw [hpow n]
    field_simp
    ring
  simp_rw [hrw]
  simpa using tendsto_const_nhds.add (hinv.mul_const (mom ℓ + γ ℓ))

/-- **`thm:power-sums`.**  The exact power sums `eq:exact-powers` force the empirical zero
measures to converge weakly to a probability measure `μ_f` on `[0,1]`, and identify its moments:
`∫ p^ℓ dμ_f = m_ℓ` for every `ℓ ≥ 1`.  The correction sequence `γ` plays no role beyond being
independent of `n`.

The hypothesis `hpow` is `eq:exact-powers` in the paper's indexing, with `M n` roots at the
paper's degree `M n + 1`; `hM` is `n → ∞`, and `hroot` is the containment of every zero in
`[0,1]`, which the paper takes from Brändén and Leite. -/
theorem exists_tendsto_empirical_of_exact_powers {M : ℕ → ℕ} {ρ : ∀ n, Fin (M n) → ℝ}
    {mom γ : ℕ → ℝ} {μs : ℕ → ProbabilityMeasure ℝ}
    (hM : Tendsto M atTop atTop) (hM0 : ∀ n, M n ≠ 0)
    (hemp : ∀ n, (μs n : Measure ℝ) = empirical (ρ n))
    (hroot : ∀ n j, ρ n j ∈ Set.Icc (0 : ℝ) 1)
    (hpow : ∀ ℓ, 1 ≤ ℓ → ∀ n, ∑ j, ρ n j ^ ℓ = ((M n : ℝ) + 1) * mom ℓ + γ ℓ) :
    ∃ μ : ProbabilityMeasure ℝ, (μ : Measure ℝ) (Set.Icc 0 1)ᶜ = 0 ∧
      Tendsto μs atTop (𝓝 μ) ∧ ∀ ℓ, 1 ≤ ℓ → ∫ p, p ^ ℓ ∂(μ : Measure ℝ) = mom ℓ := by
  have hcompl : ∀ n, (μs n : Measure ℝ) (Set.Icc 0 1)ᶜ = 0 := fun n => by
    rw [hemp n]; exact empirical_compl_eq_zero measurableSet_Icc (hroot n)
  -- The zeroth power sum is the constant `1`; the rest come from `eq:exact-powers`.
  have hzero : Tendsto (fun n => (M n : ℝ)⁻¹ * ∑ _j : Fin (M n), ρ n _j ^ 0) atTop (𝓝 1) := by
    have : ∀ n, (M n : ℝ)⁻¹ * ∑ _j : Fin (M n), ρ n _j ^ 0 = 1 := fun n => by
      have hn : (M n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hM0 n)
      simp [inv_mul_cancel₀ hn]
    simpa only [this] using tendsto_const_nhds
  obtain ⟨μ, hμ, hlim⟩ := exists_tendsto_empirical_of_tendsto_powerSum hemp hroot fun ℓ => by
    rcases Nat.eq_zero_or_pos ℓ with rfl | hℓ
    · exact ⟨1, hzero⟩
    · exact ⟨mom ℓ, tendsto_normalized_powerSum_of_exact_powers hM hM0 (hpow ℓ hℓ)⟩
  refine ⟨μ, hμ, hlim, fun ℓ hℓ => ?_⟩
  have hmom : Tendsto (fun n => ∫ p, p ^ ℓ ∂(μs n : Measure ℝ)) atTop
      (𝓝 (∫ p, p ^ ℓ ∂(μ : Measure ℝ))) :=
    tendsto_integral_of_tendsto zero_le_one hcompl hμ hlim (by fun_prop)
  have hexact : Tendsto (fun n => ∫ p, p ^ ℓ ∂(μs n : Measure ℝ)) atTop (𝓝 (mom ℓ)) := by
    simp_rw [hemp, integral_pow_empirical]
    exact tendsto_normalized_powerSum_of_exact_powers hM hM0 (hpow ℓ hℓ)
  exact tendsto_nhds_unique hmom hexact

/-! ## The weak-limit half of `lem:reflection-duality` -/

/-- **`eq:mu-reflection`.**  If at every degree the zeros of the reflected polynomial are the
images of the original zeros under `p ↦ 1 - p`, up to relabelling — which is the zero
correspondence of `lem:reflection-duality` — then the reflected empirical measures converge
weakly to the reflection pushforward of the original limit.  This is "the correspondence passes
to the weak limit of Theorem `thm:power-sums`".

No hypothesis is placed on the reflected family beyond the correspondence itself: its weak
convergence is a conclusion, not an assumption. -/
theorem exists_tendsto_empirical_reflect {M : ℕ → ℕ} {ρ ρ' : ∀ n, Fin (M n) → ℝ}
    {μs νs : ℕ → ProbabilityMeasure ℝ} {μ : ProbabilityMeasure ℝ}
    (hemp : ∀ n, (μs n : Measure ℝ) = empirical (ρ n))
    (hemp' : ∀ n, (νs n : Measure ℝ) = empirical (ρ' n))
    (hrefl : ∀ n, ∃ σ : Equiv.Perm (Fin (M n)), ∀ j, ρ' n j = 1 - ρ n (σ j))
    (hlim : Tendsto μs atTop (𝓝 μ)) :
    ∃ ν : ProbabilityMeasure ℝ, (ν : Measure ℝ) = (μ : Measure ℝ).map reflect ∧
      Tendsto νs atTop (𝓝 ν) := by
  have hstep : ∀ n, νs n = (μs n).map reflect := by
    intro n
    apply ProbabilityMeasure.toMeasure_injective
    obtain ⟨σ, hσ⟩ := hrefl n
    rw [ProbabilityMeasure.toMeasure_map, hemp', hemp, empirical_eq_map_reflect σ hσ]
  refine ⟨μ.map reflect,
    ProbabilityMeasure.toMeasure_map _, ?_⟩
  simpa only [← hstep] using tendsto_map_reflect μs μ hlim

/-! ## Weak convergence on `[0,1]` is uniform over the `1`-Lipschitz class

Not part of the copied material.

`EdreiRecon.Stability` proves the quantitative leg `(1) ⟹ (3)` of `cor:topological-embedding`
against the hypothesis `W₁(μ_i, ν) → 0`, where `W₁` is the Kantorovich--Rubinstein distance in its
dual form: the supremum of `∫ f dμ - ∫ f dν` over globally `1`-Lipschitz `f` with `f 0 = 0`.  The
corollary itself starts from weak convergence, which delivers one test function at a time, so the
two meet only if weak convergence forces that supremum to zero — the supremum being over a class,
this is not formal.

Bernstein approximation makes it uniform.  The Bernstein basis does not depend on `f`, and a
`1`-Lipschitz `f` is approximated by its Bernstein polynomial of degree `M` to within `1/(2√M)`
whatever `f` is, by Cauchy--Schwarz against the Bernstein weights.  So a single limit over the
`M + 1` basis integrals controls the whole class at once.
-/

/-- The Bernstein basis polynomial `C(M,k) x^k (1-x)^{M-k}`, as a function on the whole line so
that it can be integrated against a measure on `ℝ`.  On `[0,1]` it agrees with Mathlib's
`bernstein M k`. -/
noncomputable def bernBasis (M k : ℕ) (x : ℝ) : ℝ :=
  (M.choose k : ℝ) * x ^ k * (1 - x) ^ (M - k)

theorem continuous_bernBasis (M k : ℕ) : Continuous (bernBasis M k) := by
  unfold bernBasis; fun_prop

theorem bernBasis_nonneg {M k : ℕ} {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ bernBasis M k x := by
  have h0 : (0 : ℝ) ≤ x := hx.1
  have h1 : (0 : ℝ) ≤ 1 - x := by linarith [hx.2]
  unfold bernBasis
  positivity

theorem bernBasis_eq_bernstein {M k : ℕ} {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    bernBasis M k x = bernstein M k ⟨x, hx⟩ := by
  rw [bernstein_apply]
  rfl

/-- The Bernstein weights sum to `1`: `bernstein.probability`. -/
theorem sum_bernBasis {M : ℕ} {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    ∑ k : Fin (M + 1), bernBasis M (k : ℕ) x = 1 := by
  rw [← bernstein.probability M ⟨x, hx⟩]
  exact Finset.sum_congr rfl fun k _ => bernBasis_eq_bernstein hx

/-- The Bernstein variance identity: `bernstein.variance`. -/
theorem sum_sq_mul_bernBasis {M : ℕ} (hM : M ≠ 0) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    ∑ k : Fin (M + 1), (x - (k : ℕ) / (M : ℝ)) ^ 2 * bernBasis M (k : ℕ) x
      = x * (1 - x) / M := by
  rw [← bernstein.variance (n := M) hM ⟨x, hx⟩]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [bernBasis_eq_bernstein hx]
  rfl

/-- The nodes `k/M` lie in `[0,1]`. -/
theorem node_mem_Icc {M : ℕ} (k : Fin (M + 1)) : ((k : ℕ) / (M : ℝ)) ∈ Set.Icc (0 : ℝ) 1 := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simp
  · have hM' : (0 : ℝ) < M := by exact_mod_cast hM
    have hk : ((k : ℕ) : ℝ) ≤ M := by exact_mod_cast Nat.lt_succ_iff.mp k.isLt
    constructor
    · positivity
    · rw [div_le_one hM']; exact hk

/-- **Cauchy--Schwarz against the Bernstein weights.**  The weighted mean deviation of the nodes
from `x` is at most `√(x(1-x)/M) ≤ 1/(2√M)`, stated squared so that no square root is needed. -/
theorem sq_sum_abs_mul_bernBasis_le {M : ℕ} (hM : M ≠ 0) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    (∑ k : Fin (M + 1), |x - (k : ℕ) / (M : ℝ)| * bernBasis M (k : ℕ) x) ^ 2
      ≤ 1 / (4 * M) := by
  have hMR : (0 : ℝ) < M := by
    have : 0 < M := Nat.pos_of_ne_zero hM
    exact_mod_cast this
  have hCS := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul (Finset.univ : Finset (Fin (M + 1)))
    (r := fun k : Fin (M + 1) => |x - (k : ℕ) / (M : ℝ)| * bernBasis M (k : ℕ) x)
    (f := fun k : Fin (M + 1) => (x - (k : ℕ) / (M : ℝ)) ^ 2 * bernBasis M (k : ℕ) x)
    (g := fun k : Fin (M + 1) => bernBasis M (k : ℕ) x)
    (fun k _ => mul_nonneg (sq_nonneg _) (bernBasis_nonneg hx))
    (fun k _ => bernBasis_nonneg hx)
    (fun k _ => by
      have hb := bernBasis_nonneg (M := M) (k := (k : ℕ)) hx
      rw [mul_pow, sq_abs]
      nlinarith [sq_nonneg (bernBasis M (k : ℕ) x)])
  rw [sum_sq_mul_bernBasis hM hx, sum_bernBasis hx, mul_one] at hCS
  refine hCS.trans ?_
  have hx14 : x * (1 - x) ≤ 1 / 4 := by nlinarith [sq_nonneg (x - 1 / 2)]
  have heq : (1 : ℝ) / (4 * M) = (1 / 4) / M := by ring
  rw [heq]
  gcongr

/-- The Bernstein approximation of `f` at level `M`, on the whole line. -/
noncomputable def bernApprox (M : ℕ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∑ k : Fin (M + 1), f ((k : ℕ) / (M : ℝ)) * bernBasis M (k : ℕ) x

theorem continuous_bernApprox (M : ℕ) (f : ℝ → ℝ) : Continuous (bernApprox M f) :=
  continuous_finsetSum _ fun k _ => continuous_const.mul (continuous_bernBasis M k)

/-- A `1`-Lipschitz function is within the weighted mean deviation of its Bernstein
approximation, uniformly in `f`. -/
theorem abs_bernApprox_sub_le {f : ℝ → ℝ} (hf : LipschitzWith 1 f) {M : ℕ}
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    |bernApprox M f x - f x| ≤ ∑ k : Fin (M + 1), |x - (k : ℕ) / (M : ℝ)| * bernBasis M (k : ℕ) x
    := by
  have hrw : bernApprox M f x - f x
      = ∑ k : Fin (M + 1), (f ((k : ℕ) / (M : ℝ)) - f x) * bernBasis M (k : ℕ) x := by
    simp_rw [sub_mul]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, sum_bernBasis hx, mul_one, bernApprox]
  rw [hrw]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [abs_mul, abs_of_nonneg (bernBasis_nonneg hx)]
  have hlip : |f ((k : ℕ) / (M : ℝ)) - f x| ≤ |x - (k : ℕ) / (M : ℝ)| := by
    have h := hf.dist_le_mul ((k : ℕ) / (M : ℝ)) x
    rw [Real.dist_eq, Real.dist_eq] at h
    simpa [abs_sub_comm] using h
  gcongr
  exact bernBasis_nonneg hx

/-- A `1`-Lipschitz function vanishing at the origin is bounded by `1` on `[0,1]`. -/
theorem abs_le_one_of_lipschitzWith_one {f : ℝ → ℝ} (hf : LipschitzWith 1 f) (hf0 : f 0 = 0)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) : |f t| ≤ 1 := by
  have h := hf.dist_le_mul t 0
  rw [Real.dist_eq, Real.dist_eq, hf0, sub_zero, sub_zero] at h
  simp only [NNReal.coe_one, one_mul] at h
  calc |f t| ≤ |t| := h
    _ = t := abs_of_nonneg ht.1
    _ ≤ 1 := ht.2

/-- The integral of a Bernstein approximation is the same combination of the `M + 1` basis
integrals: the coefficients are the only part that depends on `f`. -/
theorem integral_bernApprox {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν : ν (Set.Icc (0 : ℝ) 1)ᶜ = 0) (f : ℝ → ℝ) (M : ℕ) :
    ∫ p, bernApprox M f p ∂ν
      = ∑ k : Fin (M + 1), f ((k : ℕ) / (M : ℝ)) * ∫ p, bernBasis M (k : ℕ) p ∂ν := by
  simp only [bernApprox]
  rw [integral_finsetSum
    (f := fun (k : Fin (M + 1)) (p : ℝ) => f ((k : ℕ) / (M : ℝ)) * bernBasis M (k : ℕ) p)
    Finset.univ fun k _ =>
      integrable_of_measure_compl_eq_zero (a := 0) (b := 1) hν
        (continuous_const.mul (continuous_bernBasis M (k : ℕ)))]
  simp_rw [integral_const_mul]

/-- **Weak convergence on `[0,1]` is uniform over the `1`-Lipschitz class.**  Given `ε > 0`, past
some point of the filter *every* `1`-Lipschitz `f` with `f 0 = 0` has its integrals within `ε`.

This is the missing bridge in `EdreiRecon.Stability`: it turns the hypothesis of
`cor:topological-embedding` (1) into the `W₁ → 0` that the quantitative leg `(1) ⟹ (3)` is proved
against, since `W₁` is the supremum over exactly this class. -/
theorem eventually_forall_abs_integral_sub_le {ι : Type*} {L : Filter ι}
    {μs : ι → ProbabilityMeasure ℝ} {μ : ProbabilityMeasure ℝ}
    (hμs : ∀ i, ∀ᵐ p ∂(μs i : Measure ℝ), p ∈ Set.Icc (0 : ℝ) 1)
    (hμ : ∀ᵐ p ∂(μ : Measure ℝ), p ∈ Set.Icc (0 : ℝ) 1)
    (hlim : Tendsto μs L (𝓝 μ)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in L, ∀ f : ℝ → ℝ, LipschitzWith 1 f → f 0 = 0 →
      |(∫ p, f p ∂(μs i : Measure ℝ)) - ∫ p, f p ∂(μ : Measure ℝ)| ≤ ε := by
  have hcs : ∀ i, (μs i : Measure ℝ) (Set.Icc (0 : ℝ) 1)ᶜ = 0 :=
    fun i => measure_compl_eq_zero_of_ae_mem (hμs i)
  have hc : (μ : Measure ℝ) (Set.Icc (0 : ℝ) 1)ᶜ = 0 := measure_compl_eq_zero_of_ae_mem hμ
  -- Choose the Bernstein degree so that the approximation error is below `ε / 4`.
  obtain ⟨M, hMgt⟩ := exists_nat_gt (4 / ε ^ 2)
  have hMpos : 0 < M := by
    by_contra h
    have : M = 0 := by omega
    rw [this] at hMgt
    have : (0 : ℝ) < 4 / ε ^ 2 := by positivity
    simp at hMgt
    linarith
  have hM : M ≠ 0 := hMpos.ne'
  have hMR : (0 : ℝ) < M := by exact_mod_cast hMpos
  have hquart : (1 : ℝ) / (4 * M) < (ε / 4) ^ 2 := by
    rw [div_lt_iff₀ (by positivity)]
    have h4 : 4 / ε ^ 2 < M := hMgt
    rw [div_lt_iff₀ (by positivity)] at h4
    nlinarith [sq_nonneg ε, hε]
  -- Uniformly in `f`, the Bernstein approximation is within `ε / 4` on `[0,1]`.
  have hdev : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      ∑ k : Fin (M + 1), |x - (k : ℕ) / (M : ℝ)| * bernBasis M (k : ℕ) x ≤ ε / 4 := by
    intro x hx
    have hnn : 0 ≤ ∑ k : Fin (M + 1), |x - (k : ℕ) / (M : ℝ)| * bernBasis M (k : ℕ) x :=
      Finset.sum_nonneg fun k _ => mul_nonneg (abs_nonneg _) (bernBasis_nonneg hx)
    have hsq := (sq_sum_abs_mul_bernBasis_le hM hx).trans_lt hquart
    exact le_of_lt (lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq)
  have hnear : ∀ ν : Measure ℝ, ∀ _ : IsProbabilityMeasure ν, ν (Set.Icc (0 : ℝ) 1)ᶜ = 0 →
      ∀ f : ℝ → ℝ, LipschitzWith 1 f →
      |(∫ p, f p ∂ν) - ∫ p, bernApprox M f p ∂ν| ≤ ε / 4 := by
    intro ν _ hν f hf
    refine abs_integral_sub_integral_le (a := 0) (b := 1) hν
      (integrable_of_measure_compl_eq_zero hν hf.continuous)
      (integrable_of_measure_compl_eq_zero hν (continuous_bernApprox M f)) fun x hx => ?_
    rw [abs_sub_comm]
    exact (abs_bernApprox_sub_le hf hx).trans (hdev x hx)
  -- The `M + 1` basis integrals converge, and their total variation is eventually below `ε / 2`.
  have hbasis : ∀ k : Fin (M + 1),
      Tendsto (fun i => |(∫ p, bernBasis M (k : ℕ) p ∂(μs i : Measure ℝ))
        - ∫ p, bernBasis M (k : ℕ) p ∂(μ : Measure ℝ)|) L (𝓝 0) := by
    intro k
    have h := tendsto_integral_of_tendsto (a := 0) (b := 1) zero_le_one hcs hc hlim
      (continuous_bernBasis M (k : ℕ))
    simpa using (h.sub_const (∫ p, bernBasis M (k : ℕ) p ∂(μ : Measure ℝ))).abs
  have hsum : Tendsto (fun i => ∑ k : Fin (M + 1),
      |(∫ p, bernBasis M (k : ℕ) p ∂(μs i : Measure ℝ))
        - ∫ p, bernBasis M (k : ℕ) p ∂(μ : Measure ℝ)|) L (𝓝 0) := by
    simpa using tendsto_finsetSum (Finset.univ : Finset (Fin (M + 1))) fun k _ => hbasis k
  filter_upwards [hsum.eventually (gt_mem_nhds (show (0 : ℝ) < ε / 2 by positivity))] with i hi
  intro f hf hf0
  -- The middle term is controlled by the basis integrals, with coefficients bounded by `1`.
  have hmid : |(∫ p, bernApprox M f p ∂(μs i : Measure ℝ))
      - ∫ p, bernApprox M f p ∂(μ : Measure ℝ)| ≤ ε / 2 := by
    rw [integral_bernApprox (hcs i) f M, integral_bernApprox hc f M, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_lt (lt_of_le_of_lt ?_ hi))
    refine Finset.sum_le_sum fun k _ => ?_
    rw [← mul_sub, abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _)
      (abs_le_one_of_lipschitzWith_one hf hf0 (node_mem_Icc k))
  have h₁ := hnear _ inferInstance (hcs i) f hf
  have h₂ := hnear _ inferInstance hc f hf
  have t₁ := abs_sub_le (∫ p, f p ∂(μs i : Measure ℝ))
    (∫ p, bernApprox M f p ∂(μs i : Measure ℝ)) (∫ p, f p ∂(μ : Measure ℝ))
  have t₂ := abs_sub_le (∫ p, bernApprox M f p ∂(μs i : Measure ℝ))
    (∫ p, bernApprox M f p ∂(μ : Measure ℝ)) (∫ p, f p ∂(μ : Measure ℝ))
  have t₃ : |(∫ p, bernApprox M f p ∂(μ : Measure ℝ)) - ∫ p, f p ∂(μ : Measure ℝ)|
      = |(∫ p, f p ∂(μ : Measure ℝ)) - ∫ p, bernApprox M f p ∂(μ : Measure ℝ)| := abs_sub_comm _ _
  linarith

/-- The dual (Kantorovich--Rubinstein) supremum is bounded above, so it is a genuine real number.
Every test function is bounded by `1` on `[0,1]`, hence every difference of integrals by `2`. -/
theorem bddAbove_lipschitz_integral_image {μ ν : Measure ℝ} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hμ : ∀ᵐ p ∂μ, p ∈ Set.Icc (0 : ℝ) 1)
    (hν : ∀ᵐ p ∂ν, p ∈ Set.Icc (0 : ℝ) 1) :
    BddAbove ((fun f : ℝ → ℝ => (∫ p, f p ∂μ) - ∫ p, f p ∂ν) ''
      {f : ℝ → ℝ | LipschitzWith 1 f ∧ f 0 = 0}) := by
  have hb : ∀ ρ : Measure ℝ, ∀ _ : IsProbabilityMeasure ρ, (∀ᵐ p ∂ρ, p ∈ Set.Icc (0 : ℝ) 1) →
      ∀ f : ℝ → ℝ, LipschitzWith 1 f → f 0 = 0 → |∫ p, f p ∂ρ| ≤ 1 := by
    intro ρ _ hρ f hf hf0
    have hbd : ∀ᵐ p ∂ρ, ‖f p‖ ≤ 1 := by
      filter_upwards [hρ] with p hp
      rw [Real.norm_eq_abs]
      exact abs_le_one_of_lipschitzWith_one hf hf0 hp
    have h := norm_integral_le_of_norm_le_const (μ := ρ) hbd
    rw [Real.norm_eq_abs] at h
    simpa using h
  refine ⟨2, ?_⟩
  rintro _ ⟨f, ⟨hf, hf0⟩, rfl⟩
  have h1 := abs_le.1 (hb μ inferInstance hμ f hf hf0)
  have h2 := abs_le.1 (hb ν inferInstance hν f hf hf0)
  linarith [h1.1, h1.2, h2.1, h2.2]

/-- **Weak convergence on `[0,1]` implies convergence in the Kantorovich--Rubinstein distance.**
The supremum here is `EdreiRecon.Stability.W1` with its definition unfolded, so this closes the
gap between the hypothesis of `cor:topological-embedding` (1) and the hypothesis of the
quantitative leg `(1) ⟹ (3)` proved there. -/
theorem tendsto_sSup_integral_sub_of_tendsto {ι : Type*} {L : Filter ι}
    {μs : ι → ProbabilityMeasure ℝ} {μ : ProbabilityMeasure ℝ}
    (hμs : ∀ i, ∀ᵐ p ∂(μs i : Measure ℝ), p ∈ Set.Icc (0 : ℝ) 1)
    (hμ : ∀ᵐ p ∂(μ : Measure ℝ), p ∈ Set.Icc (0 : ℝ) 1)
    (hlim : Tendsto μs L (𝓝 μ)) :
    Tendsto (fun i => sSup ((fun f : ℝ → ℝ =>
        (∫ p, f p ∂(μs i : Measure ℝ)) - ∫ p, f p ∂(μ : Measure ℝ)) ''
      {f : ℝ → ℝ | LipschitzWith 1 f ∧ f 0 = 0})) L (𝓝 0) := by
  have hzero : ∀ i, (0 : ℝ) ∈ (fun f : ℝ → ℝ =>
      (∫ p, f p ∂(μs i : Measure ℝ)) - ∫ p, f p ∂(μ : Measure ℝ)) ''
        {f : ℝ → ℝ | LipschitzWith 1 f ∧ f 0 = 0} :=
    fun i => ⟨fun _ => 0, ⟨LipschitzWith.of_dist_le_mul fun x y => by simp, rfl⟩, by simp⟩
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [eventually_forall_abs_integral_sub_le hμs hμ hlim (half_pos hε)] with i hi
  have hle : sSup ((fun f : ℝ → ℝ =>
      (∫ p, f p ∂(μs i : Measure ℝ)) - ∫ p, f p ∂(μ : Measure ℝ)) ''
        {f : ℝ → ℝ | LipschitzWith 1 f ∧ f 0 = 0}) ≤ ε / 2 := by
    refine csSup_le ⟨0, hzero i⟩ ?_
    rintro _ ⟨f, ⟨hf, hf0⟩, rfl⟩
    exact (le_abs_self _).trans (hi f hf hf0)
  have hge : (0 : ℝ) ≤ sSup ((fun f : ℝ → ℝ =>
      (∫ p, f p ∂(μs i : Measure ℝ)) - ∫ p, f p ∂(μ : Measure ℝ)) ''
        {f : ℝ → ℝ | LipschitzWith 1 f ∧ f 0 = 0}) :=
    le_csSup (bddAbove_lipschitz_integral_image (hμs i) hμ) (hzero i)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hge]
  linarith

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

/-- The hypothesis bundle of `exists_tendsto_empirical_of_exact_powers` is satisfiable: `n + 1`
roots all at the origin, with `m_ℓ = 0` and `γ_ℓ = 0`.  In particular `eq:exact-powers` is not
being assumed in a form that no configuration meets. -/
theorem exact_powers_nonvacuous :
    ∃ (M : ℕ → ℕ) (ρ : ∀ n, Fin (M n) → ℝ) (mom γ : ℕ → ℝ) (μs : ℕ → ProbabilityMeasure ℝ),
      Tendsto M atTop atTop ∧ (∀ n, M n ≠ 0) ∧
      (∀ n, (μs n : Measure ℝ) = empirical (ρ n)) ∧
      (∀ n j, ρ n j ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ ℓ, 1 ≤ ℓ → ∀ n, ∑ j, ρ n j ^ ℓ = ((M n : ℝ) + 1) * mom ℓ + γ ℓ) := by
  have hprob : ∀ n : ℕ, IsProbabilityMeasure (empirical (fun _ : Fin (n + 1) => (0 : ℝ))) :=
    fun n => isProbabilityMeasure_empirical (Nat.succ_ne_zero n) _
  refine ⟨fun n => n + 1, fun _ _ => 0, fun _ => 0, fun _ => 0, fun n => ⟨_, hprob n⟩,
    tendsto_add_atTop_nat 1, fun n => Nat.succ_ne_zero n, fun _ => rfl,
    fun _ _ => ⟨le_rfl, zero_le_one⟩, ?_⟩
  intro ℓ hℓ n
  have hℓ0 : ℓ ≠ 0 := by omega
  simp [zero_pow hℓ0]

end EdreiRecon
