/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
-/
import ExtSinc.EmpiricalMeasure
import ExtSinc.ScalarRigidity
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Topology.ContinuousMap.Bounded.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# The rank-one limit measure, and the identification of `Ξ`

`cor:scalar-rigidity` of `../shields-2026-exterior-sinc-hierarchies.tex` runs on the
identification `Ξ_{μ_{f,1}} = d₁χ`, which the paper reads off §8 `cor:exterior-potential`.  At
rank one that route is not needed, and the reason is the paper's own remark that the scalar level
has power sums *exactly* affine in `n` rather than affine up to an exponentially small error:
`eq:exact-power-sums` reads
\[
  \sum_{j}\rho_{n,j}^\ell=nm_\ell+\gamma_\ell \qquad(1\le\ell\le n),
\]
so dividing by the number `n-1` of zeros sends the normalized power sums to `m_\ell` with no
asymptotic input at all.  `thm:exterior-cluster` is what §8 needs at general rank; at rank one the
exact identity replaces it.

This module carries that observation to the limit measure and through `Ξ`.

* **Existence of the limit.**  On a compact interval the probability measures form a compact
  space, so the empirical measures have a cluster point; each moment is weakly continuous, so the
  cluster point's moments are the limits of the moments, and `MomentDeterminacy` makes it the only
  such measure.  Combined with `MomentDeterminacy.tendsto_of_moment_tendsto` the whole sequence
  converges to it, so no subsequence survives into the statement.
* **The log-moment series of `Ξ`.**  `-\log(1-wp)=\sum_\ell(wp)^\ell/\ell` integrates term by
  term against a probability measure carried by `[0,b]`, uniformly for `|w|b<1`, because the
  truncation error of the logarithm's series is bounded by `|wp|^{N+1}/(1-|wp|)` and `|wp|\le|w|b`
  independently of `p`.  So
  \[
    \Xi_\mu(w)=w\exp\Bigl(\sum_{\ell\ge1}\frac{m_\ell}{\ell}w^\ell\Bigr),
  \]
  which is `eq:exterior-log-product` read as a formula for `Ξ` rather than for `𝔛_k`.
* **The identification.**  A germ presented as `w·exp(L(w))` whose exponent carries the measure's
  log-moment series *is* `Ξ_μ`.  Applied to `d₁χ`, whose log-moment series is
  `eq:exterior-log-product` at `r = 1` — equivalently `eq:scalar-moments`, `m_ℓ = ℓ[w^ℓ]log(d₁χ/w)`
  — this is `Ξ_{μ_{f,1}} = d₁χ`.

## Main results

* `continuous_moment` — each moment is weakly continuous on the probability measures.
* `exists_limit_of_moment_tendsto` — **moment convergence produces its limit measure**, with no
  subsequence extraction: compactness supplies a cluster point and determinacy pins it.
* `tendsto_normalized_affine` — an exactly affine power sum normalizes to its slope.
* `exists_scalarLimit` — **§8 `thm:global-staircase` at rank one, over `eq:exact-power-sums`**.
* `hasSum_log_moment`, `xiTransform_eq_exp_tsum` — **`Ξ_μ(w) = w exp Σ m_ℓ w^ℓ/ℓ`**.
* `eq_xiTransform_of_hasSum` — **the identification step**, `Ξ_μ = d₁χ` from the log-moment series.
* `xiTransform_eq_of_moment_eq` — equal moments give equal transforms, the direction
  `cor:scalar-rigidity` uses for the dilation implication.

Sorry-free.
-/

open MeasureTheory Filter Topology Set
open scoped BoundedContinuousFunction

namespace ExtSinc

/-! ### Weak continuity of the moments -/

section Moments

variable {a b : ℝ}

/-- `x ↦ x^ℓ` on the compact interval, as a bounded continuous function. -/
noncomputable def powBCF (a b : ℝ) (ℓ : ℕ) : BoundedContinuousFunction ↥(Icc a b) ℝ :=
  BoundedContinuousFunction.mkOfCompact
    ⟨fun x => (x : ℝ) ^ ℓ, by fun_prop⟩

theorem powBCF_apply (ℓ : ℕ) (x : ↥(Icc a b)) : powBCF a b ℓ x = (x : ℝ) ^ ℓ := rfl

/-- Every moment is continuous for the weak topology on probability measures. -/
theorem continuous_moment (ℓ : ℕ) :
    Continuous fun ν : ProbabilityMeasure ↥(Icc a b) => moment (ν : Measure ↥(Icc a b)) ℓ :=
  ProbabilityMeasure.continuous_integral_boundedContinuousFunction (powBCF a b ℓ)

/-- **Moment convergence produces the measure it converges to.**  The paper extracts a weakly
convergent subsequence and identifies its Stieltjes transform; on a compact interval that is not
needed.  The probability measures form a compact space, so the sequence has a cluster point; each
moment is weakly continuous, so the cluster point's `ℓ`th moment is a cluster point of a
convergent real sequence, hence its limit.  Determinacy then upgrades the cluster point to the
limit of the whole sequence. -/
theorem exists_limit_of_moment_tendsto {μs : ℕ → ProbabilityMeasure ↥(Icc a b)} {m : ℕ → ℝ}
    (h : ∀ ℓ, Tendsto (fun n => moment (μs n : Measure ↥(Icc a b)) ℓ) atTop (𝓝 (m ℓ))) :
    ∃ μ : ProbabilityMeasure ↥(Icc a b),
      (∀ ℓ, moment (μ : Measure ↥(Icc a b)) ℓ = m ℓ) ∧ Tendsto μs atTop (𝓝 μ) := by
  obtain ⟨μ, hμ⟩ := exists_clusterPt_of_compactSpace (map μs atTop)
  have hmom : ∀ ℓ, moment (μ : Measure ↥(Icc a b)) ℓ = m ℓ := by
    intro ℓ
    have hc : ClusterPt (moment (μ : Measure ↥(Icc a b)) ℓ)
        (map (fun n => moment (μs n : Measure ↥(Icc a b)) ℓ) atTop) := by
      have := hμ.map (f := fun ν : ProbabilityMeasure ↥(Icc a b) =>
        moment (ν : Measure ↥(Icc a b)) ℓ) (continuous_moment ℓ).continuousAt tendsto_map
      simpa [Filter.map_map, Function.comp_def] using this
    exact eq_of_nhds_neBot (hc.mono (h ℓ))
  refine ⟨μ, hmom, tendsto_of_moment_tendsto fun ℓ => ?_⟩
  rw [hmom ℓ]
  exact h ℓ

end Moments

/-! ### An exactly affine power sum normalizes to its slope -/

/-- **`eq:exact-power-sums`, normalized.**  A sum over `N` points which is exactly `(N+1)m + γ`
has normalized value `m + (m+γ)/N`, hence tends to `m`.  No error term and no rate enter: this is
the whole of §8's convergence at rank one. -/
theorem tendsto_normalized_affine {S : ℕ → ℝ} {m γ : ℝ}
    (hS : ∀ᶠ N : ℕ in atTop, S N = ((N : ℝ) + 1) * m + γ) :
    Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * S N) atTop (𝓝 m) := by
  have hrw : (fun N : ℕ => (N : ℝ)⁻¹ * S N)
      =ᶠ[atTop] (fun N : ℕ => m + (N : ℝ)⁻¹ * (m + γ)) := by
    filter_upwards [hS, eventually_gt_atTop 0] with N hN hN0
    have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN0.ne'
    rw [hN]
    field_simp
    ring
  refine Tendsto.congr' hrw.symm ?_
  have h0 : Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * (m + γ)) atTop (𝓝 0) := by
    have hinv : Tendsto (fun N : ℕ => (N : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_one_div_atTop_nhds_zero_nat.congr fun N => one_div _
    simpa using hinv.mul_const (m + γ)
  simpa using tendsto_const_nhds.add h0

/-! ### §8 at rank one -/

namespace SturmArray

open Polynomial

variable {Q : ℕ → Polynomial ℝ} {u v : ℝ}

/-- **Paper §8 `thm:global-staircase` at rank one, over `eq:exact-power-sums` alone.**  If the
power sums of the zeros are exactly affine in the array index — `∑_i ρ^ℓ = (N+1)m_ℓ + γ_ℓ` over
the `N` zeros, which is `thm:scalar-exact` for `1 ≤ ℓ ≤ n` — then the empirical measures converge
weakly to a probability measure whose moments are the `m_ℓ`.

The `ℓ = 0` moment is `1` for every probability measure, so `m 0 = 1` is a hypothesis rather than
a consequence, and it is what makes the limit a probability measure with the stated moments rather
than merely with the stated positive moments. -/
theorem exists_scalarLimit (h : IsSturmFamily Q u v) {m γ : ℕ → ℝ} (hm0 : m 0 = 1)
    (hpow : ∀ ℓ : ℕ, 1 ≤ ℓ → ∀ᶠ N : ℕ in atTop,
      ∑ i : Fin N, sturmRoots h N i ^ ℓ = ((N : ℝ) + 1) * m ℓ + γ ℓ) :
    ∃ μ : ProbabilityMeasure ↥(Set.Icc u v),
      (∀ ℓ, moment (μ : Measure ↥(Set.Icc u v)) ℓ = m ℓ) ∧
        Tendsto (empiricalProb h) atTop (𝓝 μ) := by
  refine exists_limit_of_moment_tendsto fun ℓ => ?_
  have hmomrw : ∀ N : ℕ, moment ((empiricalProb h N : ProbabilityMeasure ↥(Set.Icc u v)) :
      Measure ↥(Set.Icc u v)) ℓ
      = ((N + 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (N + 1), sturmRoots h (N + 1) i ^ ℓ := by
    intro N
    rw [empiricalProb_coe, moment_empirical]
  simp only [hmomrw]
  rcases Nat.eq_zero_or_pos ℓ with rfl | hℓ
  · -- the zeroth moment is the normalized count
    have hconst : ∀ N : ℕ, ((N + 1 : ℕ) : ℝ)⁻¹ * ∑ _i : Fin (N + 1), sturmRoots h (N + 1) _i ^ 0
        = 1 := by
      intro N
      have : ∑ _i : Fin (N + 1), sturmRoots h (N + 1) _i ^ 0 = ((N + 1 : ℕ) : ℝ) := by
        simp
      rw [this, inv_mul_cancel₀ (by positivity)]
    simp only [hconst, hm0]
    exact tendsto_const_nhds
  · -- the positive moments are the normalized power sums
    have hshift : (fun N : ℕ => ((N + 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (N + 1), sturmRoots h (N + 1) i ^ ℓ)
        =ᶠ[atTop] (fun N : ℕ => ((N + 1 : ℕ) : ℝ)⁻¹ * (((N + 1 : ℕ) : ℝ) + 1) * m ℓ
            + ((N + 1 : ℕ) : ℝ)⁻¹ * γ ℓ) := by
      filter_upwards [(tendsto_add_atTop_nat 1).eventually (hpow ℓ hℓ)] with N hN
      rw [hN]
      push_cast
      ring
    refine Tendsto.congr' hshift.symm ?_
    have hbase : Tendsto (fun N : ℕ => ((N + 1 : ℕ) : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.congr fun N => by push_cast; rw [one_div]
    have h1 : Tendsto (fun N : ℕ => ((N + 1 : ℕ) : ℝ)⁻¹ * (((N + 1 : ℕ) : ℝ) + 1) * m ℓ)
        atTop (𝓝 (m ℓ)) := by
      have hrw : (fun N : ℕ => ((N + 1 : ℕ) : ℝ)⁻¹ * (((N + 1 : ℕ) : ℝ) + 1) * m ℓ)
          =ᶠ[atTop] (fun N : ℕ => m ℓ + ((N + 1 : ℕ) : ℝ)⁻¹ * m ℓ) := by
        filter_upwards with N
        have hne : ((N + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        field_simp
      refine Tendsto.congr' hrw.symm ?_
      simpa using tendsto_const_nhds.add (hbase.mul_const (m ℓ))
    simpa using h1.add (hbase.mul_const (γ ℓ))

end SturmArray

/-! ### The log-moment series of `Ξ` -/

section Xi

variable {b : ℝ} (μ : Measure ↥(Icc (0 : ℝ) b)) [IsProbabilityMeasure μ]

/-- Each term of the log-moment series is bounded by `(|w| b)^{ℓ+1}`. -/
theorem abs_logMoment_term_le {w : ℝ} (ℓ : ℕ) :
    |moment μ (ℓ + 1) * w ^ (ℓ + 1) / ((ℓ : ℝ) + 1)| ≤ (|w| * b) ^ (ℓ + 1) := by
  have hden : (1 : ℝ) ≤ (ℓ : ℝ) + 1 := by
    have : (0 : ℝ) ≤ (ℓ : ℝ) := Nat.cast_nonneg ℓ
    linarith
  have hmom := abs_moment_le μ (ℓ + 1)
  have hnum : |moment μ (ℓ + 1) * w ^ (ℓ + 1)| ≤ (|w| * b) ^ (ℓ + 1) := by
    rw [abs_mul, abs_pow, mul_pow, mul_comm (|w| ^ (ℓ + 1))]
    exact mul_le_mul_of_nonneg_right hmom (pow_nonneg (abs_nonneg w) _)
  calc |moment μ (ℓ + 1) * w ^ (ℓ + 1) / ((ℓ : ℝ) + 1)|
      = |moment μ (ℓ + 1) * w ^ (ℓ + 1)| / ((ℓ : ℝ) + 1) := by
        rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < (ℓ : ℝ) + 1)]
    _ ≤ |moment μ (ℓ + 1) * w ^ (ℓ + 1)| := by
        exact div_le_self (abs_nonneg _) hden
    _ ≤ (|w| * b) ^ (ℓ + 1) := hnum

theorem summable_logMoment {w : ℝ} (hw : |w| * b < 1) (hb : 0 ≤ b) :
    Summable fun ℓ : ℕ => moment μ (ℓ + 1) * w ^ (ℓ + 1) / ((ℓ : ℝ) + 1) := by
  have hgeom : Summable fun ℓ : ℕ => (|w| * b) ^ (ℓ + 1) := by
    have := (summable_geometric_of_lt_one (by positivity) hw).mul_left (|w| * b)
    simpa [pow_succ, mul_comm] using this
  have habs : Summable fun ℓ : ℕ => |moment μ (ℓ + 1) * w ^ (ℓ + 1) / ((ℓ : ℝ) + 1)| :=
    Summable.of_nonneg_of_le (fun _ => abs_nonneg _)
      (fun ℓ => abs_logMoment_term_le μ ℓ) hgeom
  exact habs.of_abs

/-- **`Ξ`'s exponent is the log-moment series.**  For `|w|b < 1`,

    -∫ log(1 - wp) dμ(p)  =  ∑_{ℓ ≥ 1} m_ℓ w^ℓ / ℓ.

The interchange is uniform rather than dominated-convergence: Mathlib's truncation bound for the
logarithm's series gives `|∑_{i<N}(wp)^{i+1}/(i+1) + log(1-wp)| ≤ |wp|^{N+1}/(1-|wp|)`, and
`|wp| ≤ |w|b` for every `p` in the support, so the same geometric bound serves at every point and
survives integration against a probability measure. -/
theorem hasSum_log_moment (hb : 0 ≤ b) {w : ℝ} (hw : |w| * b < 1) :
    HasSum (fun ℓ : ℕ => moment μ (ℓ + 1) * w ^ (ℓ + 1) / ((ℓ : ℝ) + 1))
      (-∫ p, Real.log (1 - w * (p : ℝ)) ∂μ) := by
  set c : ℝ := |w| * b with hc
  have hc0 : 0 ≤ c := by positivity
  -- the pointwise truncation bound, uniform in `p`
  have hptw : ∀ (N : ℕ) (p : ↥(Icc (0 : ℝ) b)),
      |(∑ i ∈ Finset.range N, (w * (p : ℝ)) ^ (i + 1) / ((i : ℝ) + 1))
          + Real.log (1 - w * (p : ℝ))| ≤ c ^ (N + 1) / (1 - c) := by
    intro N p
    obtain ⟨hp0, hpb⟩ := p.2
    have habs : |w * (p : ℝ)| ≤ c := by
      rw [abs_mul, abs_of_nonneg hp0, hc]
      exact mul_le_mul_of_nonneg_left hpb (abs_nonneg w)
    have hlt : |w * (p : ℝ)| < 1 := lt_of_le_of_lt habs hw
    refine le_trans (Real.abs_log_sub_add_sum_range_le hlt N) ?_
    have hnum : |w * (p : ℝ)| ^ (N + 1) ≤ c ^ (N + 1) :=
      pow_le_pow_left₀ (abs_nonneg _) habs _
    have hden : 0 < 1 - c := by linarith
    have hden2 : 0 < 1 - |w * (p : ℝ)| := by linarith
    rw [div_le_div_iff₀ hden2 hden]
    calc |w * (p : ℝ)| ^ (N + 1) * (1 - c)
        ≤ c ^ (N + 1) * (1 - c) := mul_le_mul_of_nonneg_right hnum hden.le
      _ ≤ c ^ (N + 1) * (1 - |w * (p : ℝ)|) :=
          mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg hc0 _)
  -- the logarithm is continuous, hence integrable, on the compact support
  have hpos : ∀ p : ↥(Icc (0 : ℝ) b), 0 < 1 - w * (p : ℝ) := by
    intro p
    obtain ⟨hp0, hpb⟩ := p.2
    have : w * (p : ℝ) ≤ c := by
      calc w * (p : ℝ) ≤ |w * (p : ℝ)| := le_abs_self _
        _ ≤ c := by
            rw [abs_mul, abs_of_nonneg hp0, hc]
            exact mul_le_mul_of_nonneg_left hpb (abs_nonneg w)
    linarith
  have hcontlog : Continuous fun p : ↥(Icc (0 : ℝ) b) => Real.log (1 - w * (p : ℝ)) := by
    have hc1 : Continuous fun p : ↥(Icc (0 : ℝ) b) => 1 - w * (p : ℝ) := by fun_prop
    exact hc1.log fun p => (hpos p).ne'
  have hintlog : Integrable (fun p : ↥(Icc (0 : ℝ) b) => Real.log (1 - w * (p : ℝ))) μ :=
    integrable_continuousMap μ ⟨_, hcontlog⟩
  -- the partial sums integrate to the truncated moment series
  have hpartial : ∀ N : ℕ,
      (∫ p, ∑ i ∈ Finset.range N, (w * (p : ℝ)) ^ (i + 1) / ((i : ℝ) + 1) ∂μ)
        = ∑ i ∈ Finset.range N, moment μ (i + 1) * w ^ (i + 1) / ((i : ℝ) + 1) := by
    intro N
    have hint : ∀ i ∈ Finset.range N,
        Integrable (fun p : ↥(Icc (0 : ℝ) b) => (w * (p : ℝ)) ^ (i + 1) / ((i : ℝ) + 1)) μ := by
      intro i _
      have : Continuous fun p : ↥(Icc (0 : ℝ) b) => (w * (p : ℝ)) ^ (i + 1) / ((i : ℝ) + 1) := by
        fun_prop
      exact integrable_continuousMap μ ⟨_, this⟩
    rw [integral_finsetSum _ hint]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hrw : ∀ p : ↥(Icc (0 : ℝ) b),
        (w * (p : ℝ)) ^ (i + 1) / ((i : ℝ) + 1)
          = ((i : ℝ) + 1)⁻¹ * w ^ (i + 1) * (p : ℝ) ^ (i + 1) := by
      intro p; rw [mul_pow]; ring
    simp only [hrw]
    rw [integral_const_mul, moment]
    ring
  -- the truncated series converges to the integral
  have hbound : ∀ N : ℕ,
      |(∑ i ∈ Finset.range N, moment μ (i + 1) * w ^ (i + 1) / ((i : ℝ) + 1))
          + ∫ p, Real.log (1 - w * (p : ℝ)) ∂μ| ≤ c ^ (N + 1) / (1 - c) := by
    intro N
    have hintsum : Integrable
        (fun p : ↥(Icc (0 : ℝ) b) =>
          ∑ i ∈ Finset.range N, (w * (p : ℝ)) ^ (i + 1) / ((i : ℝ) + 1)) μ := by
      have : Continuous fun p : ↥(Icc (0 : ℝ) b) =>
          ∑ i ∈ Finset.range N, (w * (p : ℝ)) ^ (i + 1) / ((i : ℝ) + 1) := by fun_prop
      exact integrable_continuousMap μ ⟨_, this⟩
    have hsum : (∑ i ∈ Finset.range N, moment μ (i + 1) * w ^ (i + 1) / ((i : ℝ) + 1))
        + ∫ p, Real.log (1 - w * (p : ℝ)) ∂μ
        = ∫ p, ((∑ i ∈ Finset.range N, (w * (p : ℝ)) ^ (i + 1) / ((i : ℝ) + 1))
            + Real.log (1 - w * (p : ℝ))) ∂μ := by
      rw [integral_add hintsum hintlog, hpartial N]
    rw [hsum]
    have := norm_integral_le_of_norm_le_const (μ := μ)
      (f := fun p : ↥(Icc (0 : ℝ) b) =>
        (∑ i ∈ Finset.range N, (w * (p : ℝ)) ^ (i + 1) / ((i : ℝ) + 1))
          + Real.log (1 - w * (p : ℝ)))
      (Filter.Eventually.of_forall (hptw N))
    simpa using this
  have htend : Tendsto
      (fun N : ℕ => ∑ i ∈ Finset.range N, moment μ (i + 1) * w ^ (i + 1) / ((i : ℝ) + 1))
      atTop (𝓝 (-∫ p, Real.log (1 - w * (p : ℝ)) ∂μ)) := by
    have hzero : Tendsto (fun N : ℕ => c ^ (N + 1) / (1 - c)) atTop (𝓝 0) := by
      have hgeo : Tendsto (fun N : ℕ => c ^ (N + 1)) atTop (𝓝 0) := by
        have := (tendsto_pow_atTop_nhds_zero_of_lt_one hc0 hw).comp (tendsto_add_atTop_nat 1)
        simpa [Function.comp_def] using this
      simpa using hgeo.div_const (1 - c)
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun N => dist_nonneg) (fun N => ?_) hzero
    rw [Real.dist_eq, sub_neg_eq_add]
    exact hbound N
  have hsum := (summable_logMoment μ hw hb).hasSum
  have hlim := hsum.tendsto_sum_nat
  have := tendsto_nhds_unique hlim htend
  rwa [this] at hsum

/-- **`Ξ_μ(w) = w·exp(∑_{ℓ≥1} m_ℓ w^ℓ/ℓ)`.**  This is `eq:exterior-log-product` read as a formula
for the transform: the exponent is the measure's log-moment series, so `Ξ_μ` is determined by the
moments alone, term by term. -/
theorem xiTransform_eq_exp_tsum (hb : 0 ≤ b) {w : ℝ} (hw : |w| * b < 1) :
    xiTransform μ w
      = w * Real.exp (∑' ℓ : ℕ, moment μ (ℓ + 1) * w ^ (ℓ + 1) / ((ℓ : ℝ) + 1)) := by
  rw [xiTransform, (hasSum_log_moment μ hb hw).tsum_eq]

/-- **The identification step of `cor:scalar-rigidity`.**  A germ presented as `w·exp(L)` whose
exponent carries the measure's log-moment series *is* `Ξ_μ`.

Applied to `F = d₁χ`, the hypothesis is `eq:exterior-log-product` at `r = 1` — equivalently
`eq:scalar-moments`, `m_ℓ = ℓ[w^ℓ]\log(d₁χ(w)/w)` — and the conclusion is
`Ξ_{μ_{f,1}} = d₁χ`.  Nothing beyond the log-moment series of the limit measure is used, which is
why `exists_scalarLimit` closes it at rank one. -/
theorem eq_xiTransform_of_hasSum (hb : 0 ≤ b) {F : ℝ → ℝ} {w L : ℝ} (hw : |w| * b < 1)
    (hL : HasSum (fun ℓ : ℕ => moment μ (ℓ + 1) * w ^ (ℓ + 1) / ((ℓ : ℝ) + 1)) L)
    (hF : F w = w * Real.exp L) : F w = xiTransform μ w := by
  rw [hF, xiTransform_eq_exp_tsum μ hb hw, hL.tsum_eq]

/-- Equal moments give equal transforms.  This is the direction `cor:scalar-rigidity` uses for
`g(ct) = f(t) ⟹ μ_{f,1} = μ_{g,1}`, where the moments are equal because the scalar moments are
dilation invariant; `ext_of_xiTransform_eq` is the converse. -/
theorem xiTransform_eq_of_moment_eq (hb : 0 ≤ b) (ν : Measure ↥(Icc (0 : ℝ) b))
    [IsProbabilityMeasure ν] (hmom : ∀ ℓ, moment μ ℓ = moment ν ℓ) {w : ℝ} (hw : |w| * b < 1) :
    xiTransform μ w = xiTransform ν w := by
  rw [xiTransform_eq_exp_tsum μ hb hw, xiTransform_eq_exp_tsum ν hb hw]
  congr 2
  exact tsum_congr fun ℓ => by rw [hmom (ℓ + 1)]

end Xi

/-! ### Axiom footprint -/

/--
info: 'ExtSinc.exists_limit_of_moment_tendsto' depends on axioms: [propext,
Classical.choice,
Quot.sound]
-/
#guard_msgs in
#print axioms exists_limit_of_moment_tendsto

/--
info: 'ExtSinc.SturmArray.exists_scalarLimit' depends on axioms: [propext,
Classical.choice,
Quot.sound]
-/
#guard_msgs in
#print axioms SturmArray.exists_scalarLimit

/--
info: 'ExtSinc.hasSum_log_moment' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms hasSum_log_moment

/--
info: 'ExtSinc.eq_xiTransform_of_hasSum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms eq_xiTransform_of_hasSum

end ExtSinc
