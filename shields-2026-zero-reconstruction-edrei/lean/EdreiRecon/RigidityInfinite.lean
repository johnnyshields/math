/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
-/
import EdreiRecon.SymbolLogDerivative
import Mathlib.Analysis.Analytic.Uniqueness

/-!
# Rigidity of the Schoenberg--Edrei factorization at countably many parameters

Formalizes `shields-2026-zero-reconstruction-edrei.tex`, §3.4 (`cor:all-arrays-recovered`): that
the normalized symbol determines `γ` and both parameter families.  `CountLaw.symbolSeries_rigid`
proves it when the two families are finite, by reading the parameters off the roots of
`alphaPoly` and `betaPoly`.  With countably many parameters those polynomials become entire
functions and the root argument needs a Hadamard-type factorization, which Mathlib does not
carry.

The route here does not need one.  The parameters are already an object -- the measure
`InfiniteParamMeasure.tauEdrei`, `τ_μ = γδ_0 + Σ_i α_i δ_{α_i} + Σ_j β_j δ_{-β_j}` of
`eq:tau-Edrei` -- and for a normalized family it is a probability measure carried by the compact
`[-1,1]`.  Three facts already in the tree close the gap:

* `SymbolLogDerivative.logDeriv_seSymbol`: the symbol's logarithmic derivative is `K_{τ_μ}(-u)`.
* `ParamWeakLimit.hasSum_kernelMeasure`: the Taylor coefficients of `K_τ` at the origin are the
  moments of `τ`.
* `Shields.eq_of_forall_integral_pow_eq`: Hausdorff determinacy on a compact interval.

So equal symbols near the origin give equal logarithmic derivatives, hence equal kernels, hence
equal moments, hence `τ_μ = τ_{μ'}` -- and the parameters are then read off the atoms rather than
off zeros of an entire function: `γ` is the mass at `0`, the numerator parameters are the atoms in
`(0, ∞)` and the denominator parameters those in `(-∞, 0)`, each carrying its own value as its
mass.  The multiplicity of a parameter value is the count of indices realizing it, which is what
`multiplicity` names; equality of multiplicities at every value is the multiset equality that
`CountLaw.symbolSeries_rigid` states with `Multiset.map`.

Nothing here is projective-rigidity-free: the normalization `γ + Σα + Σβ = 1` is a hypothesis
throughout, exactly as `cor:all-arrays-recovered` normalizes by `d_1` before asserting anything.

Sorry-free.
-/

open Complex Filter MeasureTheory Set Topology
open scoped ENNReal

namespace EdreiRecon

/-! ## The moments of a parameter measure are pinned by its kernel -/

section KernelMoments

open FormalMultilinearSeries

variable {τ τ' : Measure ℝ}

/-- A measure charging nothing outside `[-1,1]` is almost everywhere bounded by `1` in
absolute value. -/
theorem ae_abs_le_one_of_compl_Icc (hsupp : τ (Set.Icc (-1 : ℝ) 1)ᶜ = 0) :
    ∀ᵐ s ∂τ, |s| ≤ 1 := by
  rw [ae_iff]
  refine measure_mono_null (fun s hs => ?_) hsupp
  simp only [Set.mem_ofPred_eq, not_le] at hs
  simp only [Set.mem_compl_iff, Set.mem_Icc, not_and_or, not_le]
  rcases abs_cases s with hc | hc
  · exact Or.inr (by rw [hc.1] at hs; linarith)
  · exact Or.inl (by rw [hc.1] at hs; linarith)

/-- Every moment of a probability measure carried by `[-1,1]` is bounded by `1`. -/
theorem abs_integral_pow_le_one [IsProbabilityMeasure τ]
    (hsupp : τ (Set.Icc (-1 : ℝ) 1)ᶜ = 0) (k : ℕ) : |∫ s, s ^ k ∂τ| ≤ 1 := by
  have hbound : ∀ᵐ s ∂τ, ‖s ^ k‖ ≤ 1 := by
    filter_upwards [ae_abs_le_one_of_compl_Icc hsupp] with s hs
    rw [Real.norm_eq_abs, abs_pow]
    exact pow_le_one₀ (abs_nonneg s) hs
  simpa using norm_integral_le_of_norm_le_const (μ := τ) hbound

private theorem norm_lt_one_of_eball_half {y : ℂ} (hy : y ∈ Metric.eball (0 : ℂ) (1 / 2)) :
    ‖y‖ < 1 := by
  simp only [Metric.mem_eball, edist_zero_right] at hy
  have h1 : ‖y‖ₑ < 1 := lt_of_lt_of_le hy (by norm_num)
  rw [← ofReal_norm, show (1 : ENNReal) = ENNReal.ofReal 1 by simp,
    ENNReal.ofReal_lt_ofReal_iff_of_nonneg (norm_nonneg y)] at h1
  exact h1

/-- **The kernel of a parameter measure is analytic at the origin, with the moments as its
Taylor coefficients.**  This is `hasSum_kernelMeasure` in the form the uniqueness theorem for
power series consumes. -/
theorem hasFPowerSeriesAt_kernelMeasure [IsProbabilityMeasure τ]
    (hsupp : τ (Set.Icc (-1 : ℝ) 1)ᶜ = 0) :
    HasFPowerSeriesAt (kernelMeasure τ) (ofScalars ℂ fun k => ((∫ s, s ^ k ∂τ : ℝ) : ℂ)) 0 := by
  refine ⟨1 / 2, { r_le := ?_, r_pos := by norm_num, hasSum := ?_ }⟩
  · refine le_trans (le_of_eq ?_) (le_radius_of_bound _ 1 (r := 1 / 2) fun n => ?_)
    · norm_num
    · rw [ofScalars_norm, Complex.norm_real, Real.norm_eq_abs]
      calc |∫ s, s ^ n ∂τ| * ((1 : ℝ) / 2) ^ n ≤ 1 * 1 :=
            mul_le_mul (abs_integral_pow_le_one hsupp n)
              (pow_le_one₀ (by norm_num) (by norm_num)) (by positivity) zero_le_one
        _ = 1 := one_mul _
  · intro y hy
    have h := hasSum_kernelMeasure hsupp (norm_lt_one_of_eball_half hy)
    simpa [ofScalars_apply_eq, smul_eq_mul, mul_comm] using h

/-- Two parameter measures whose kernels agree near the origin have the same moments. -/
theorem integral_pow_eq_of_kernelMeasure_eventuallyEq [IsProbabilityMeasure τ]
    [IsProbabilityMeasure τ'] (hsupp : τ (Set.Icc (-1 : ℝ) 1)ᶜ = 0)
    (hsupp' : τ' (Set.Icc (-1 : ℝ) 1)ᶜ = 0)
    (h : ∀ᶠ u in nhds (0 : ℂ), kernelMeasure τ u = kernelMeasure τ' u) (k : ℕ) :
    ∫ s, s ^ k ∂τ = ∫ s, s ^ k ∂τ' := by
  have hser := (hasFPowerSeriesAt_kernelMeasure hsupp).eq_formalMultilinearSeries_of_eventually
    (hasFPowerSeriesAt_kernelMeasure hsupp') h
  have hk := congrArg (fun q : FormalMultilinearSeries ℂ ℂ ℂ => q.coeff k) hser
  simp only [coeff_ofScalars] at hk
  exact_mod_cast hk

/-- **A parameter measure is determined by its kernel.**  Equal kernels near the origin give
equal moments, and Hausdorff determinacy on `[-1,1]` does the rest. -/
theorem eq_of_kernelMeasure_eventuallyEq [IsProbabilityMeasure τ] [IsProbabilityMeasure τ']
    (hsupp : τ (Set.Icc (-1 : ℝ) 1)ᶜ = 0) (hsupp' : τ' (Set.Icc (-1 : ℝ) 1)ᶜ = 0)
    (h : ∀ᶠ u in nhds (0 : ℂ), kernelMeasure τ u = kernelMeasure τ' u) : τ = τ' := by
  let P : ProbabilityMeasure ℝ := ⟨τ, inferInstance⟩
  let Q : ProbabilityMeasure ℝ := ⟨τ', inferInstance⟩
  have hPv : (P : Measure ℝ) = τ := rfl
  have hQv : (Q : Measure ℝ) = τ' := rfl
  have hPQ : P = Q := by
    refine Shields.eq_of_forall_integral_pow_eq (a := -1) (b := 1) ?_ ?_ ?_
    · rw [hPv]; exact hsupp
    · rw [hQv]; exact hsupp'
    · intro k
      rw [hPv, hQv]
      exact integral_pow_eq_of_kernelMeasure_eventuallyEq hsupp hsupp' h k
  rw [← hPv, ← hQv, hPQ]

end KernelMoments

/-! ## From equal symbols to equal parameter measures -/

section SymbolRigid

variable {gam gam' : ℝ} {α β α' β' : ℕ → ℝ}

/-- Functions agreeing near a point agree in logarithmic derivative near that point: the
witnessing neighborhood can be taken open, and then every point of it has the whole
neighborhood to differentiate in. -/
private theorem eventuallyEq_logDeriv {f g : ℂ → ℂ} (h : f =ᶠ[nhds (0 : ℂ)] g) :
    ∀ᶠ u in nhds (0 : ℂ), logDeriv f u = logDeriv g u := by
  obtain ⟨V, hVsub, hVopen, hV0⟩ := mem_nhds_iff.mp h
  refine Filter.eventually_of_mem (hVopen.mem_nhds hV0) fun u hu => ?_
  have hEq : f =ᶠ[nhds u] g :=
    Filter.eventually_of_mem (hVopen.mem_nhds hu) fun x hx => hVsub hx
  rw [logDeriv_apply, logDeriv_apply, hEq.deriv_eq, hEq.eq_of_nhds]

/-- **The parameter measure is determined by the symbol.**  Two normalized Schoenberg--Edrei
symbols agreeing near the origin have the same `τ_μ`. -/
theorem tauEdrei_eq_of_seSymbol_eventuallyEq (hgam : 0 ≤ gam) (hα : ∀ i, 0 ≤ α i)
    (hβ : ∀ j, 0 ≤ β j) (hsα : Summable α) (hsβ : Summable β)
    (hnorm : gam + (∑' i, α i) + ∑' j, β j = 1) (hgam' : 0 ≤ gam') (hα' : ∀ i, 0 ≤ α' i)
    (hβ' : ∀ j, 0 ≤ β' j) (hsα' : Summable α') (hsβ' : Summable β')
    (hnorm' : gam' + (∑' i, α' i) + ∑' j, β' j = 1)
    (h : seSymbol gam α β =ᶠ[nhds (0 : ℂ)] seSymbol gam' α' β') :
    tauEdrei gam α β = tauEdrei gam' α' β' := by
  have hprob : IsProbabilityMeasure (tauEdrei gam α β) :=
    isProbabilityMeasure_tauEdrei hgam hα hβ hsα hsβ hnorm
  have hprob' : IsProbabilityMeasure (tauEdrei gam' α' β') :=
    isProbabilityMeasure_tauEdrei hgam' hα' hβ' hsα' hsβ' hnorm'
  have hlog := eventuallyEq_logDeriv h
  have hball : ∀ᶠ u in nhds (0 : ℂ), ‖u‖ < 1 / 2 := by
    have : Metric.ball (0 : ℂ) (1 / 2) ∈ nhds (0 : ℂ) :=
      Metric.ball_mem_nhds _ (by norm_num)
    exact Filter.eventually_of_mem this fun u hu => by simpa using hu
  have hker : ∀ᶠ u in nhds (0 : ℂ),
      kernelMeasure (tauEdrei gam α β) (-u) = kernelMeasure (tauEdrei gam' α' β') (-u) := by
    filter_upwards [hlog, hball] with u hu hnorm2
    rw [← logDeriv_seSymbol hgam hα hβ hsα hsβ hnorm hnorm2,
      ← logDeriv_seSymbol hgam' hα' hβ' hsα' hsβ' hnorm' hnorm2]
    exact hu
  have hneg : Filter.Tendsto (fun u : ℂ => -u) (nhds (0 : ℂ)) (nhds (0 : ℂ)) := by
    simpa using (continuous_neg (G := ℂ)).tendsto' 0 0 neg_zero
  refine eq_of_kernelMeasure_eventuallyEq
    (tauEdrei_compl_Icc hgam hα hβ hsα hsβ hnorm)
    (tauEdrei_compl_Icc hgam' hα' hβ' hsα' hsβ' hnorm') ?_
  simpa only [neg_neg] using hneg.eventually hker

end SymbolRigid

/-! ## Reading the parameters off the atoms -/

section Atoms

variable {m : ℕ → ℝ} {gam gam' : ℝ} {α β α' β' : ℕ → ℝ}

/-- The mass an `atomMeasure` puts on a single point: the indices sitting there, summed. -/
theorem atomMeasure_singleton {pt : ℕ → ℝ} (t : ℝ) :
    atomMeasure m pt {t} = ∑' i, if pt i = t then ENNReal.ofReal (m i) else 0 := by
  rw [atomMeasure_apply (measurableSet_singleton t)]
  refine tsum_congr fun i => ?_
  by_cases h : pt i = t
  · simp [h]
  · simp [h]

/-- **The multiplicity of a parameter value**: the number of indices carrying it, as an element
of `ℝ≥0∞` so that no finiteness argument is needed to state it.  Equality of multiplicities at
every value is the multiset equality of `CountLaw.symbolSeries_rigid`. -/
noncomputable def paramMult (α : ℕ → ℝ) (t : ℝ) : ℝ≥0∞ := ∑' i, if α i = t then 1 else 0

/-- Each atom of `Σ_i α_i δ_{α_i}` carries its own value, so the mass at `t` is `t` times the
multiplicity of `t`. -/
theorem atomMeasure_self_singleton (t : ℝ) :
    atomMeasure m m {t} = ENNReal.ofReal t * paramMult m t := by
  rw [atomMeasure_singleton, paramMult, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun i => ?_
  by_cases h : m i = t
  · simp [h]
  · simp [h]

/-- The same on the reflected side: `Σ_j β_j δ_{-β_j}` puts `t` times the multiplicity of `t`
at the point `-t`. -/
theorem atomMeasure_neg_singleton (t : ℝ) :
    atomMeasure m (fun j => -m j) {-t} = ENNReal.ofReal t * paramMult m t := by
  rw [atomMeasure_singleton, paramMult, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun j => ?_
  by_cases h : m j = t
  · simp [h]
  · have hne : -m j ≠ -t := fun hc => h (neg_injective hc)
    simp [hne, h]

theorem tauEdrei_apply {s : Set ℝ} (hs : MeasurableSet s) :
    tauEdrei gam α β s = ENNReal.ofReal gam * s.indicator 1 0
      + atomMeasure α α s + atomMeasure β (fun j => -β j) s := by
  rw [tauEdrei, Measure.coe_add, Pi.add_apply, Measure.coe_add, Pi.add_apply,
    Measure.smul_apply, smul_eq_mul, Measure.dirac_apply' _ hs]

/-- **`γ` is the mass at the origin.**  A vanishing parameter contributes an atom of mass zero,
so the numerator and denominator families are invisible there. -/
theorem tauEdrei_singleton_zero : tauEdrei gam α β {0} = ENNReal.ofReal gam := by
  rw [tauEdrei_apply (measurableSet_singleton 0), atomMeasure_singleton, atomMeasure_singleton]
  have hA : (∑' i, if α i = (0 : ℝ) then ENNReal.ofReal (α i) else 0) = 0 := by
    refine (tsum_congr fun i => ?_).trans tsum_zero
    by_cases h : α i = (0 : ℝ)
    · simp [h]
    · simp [h]
  have hB : (∑' j, if -β j = (0 : ℝ) then ENNReal.ofReal (β j) else 0) = 0 := by
    refine (tsum_congr fun j => ?_).trans tsum_zero
    by_cases h : -β j = (0 : ℝ)
    · simp [neg_eq_zero.mp h]
    · simp [h]
  rw [hA, hB]
  simp

/-- **The numerator parameters are the atoms in `(0, ∞)`.** -/
theorem tauEdrei_singleton_pos (hβ : ∀ j, 0 ≤ β j) {t : ℝ} (ht : 0 < t) :
    tauEdrei gam α β {t} = ENNReal.ofReal t * paramMult α t := by
  rw [tauEdrei_apply (measurableSet_singleton t), atomMeasure_self_singleton,
    atomMeasure_singleton]
  have hB : (∑' j, if -β j = t then ENNReal.ofReal (β j) else 0) = 0 := by
    refine (tsum_congr fun j => ?_).trans tsum_zero
    have hne : -β j ≠ t := by have := hβ j; intro hc; linarith [hc ▸ ht]
    simp [hne]
  have h0 : ({t} : Set ℝ).indicator (1 : ℝ → ℝ≥0∞) 0 = 0 := by
    simp [ht.ne]
  rw [hB, h0]
  simp

/-- **The denominator parameters are the atoms in `(-∞, 0)`**, each at the reflected point. -/
theorem tauEdrei_singleton_neg (hα : ∀ i, 0 ≤ α i) {t : ℝ} (ht : 0 < t) :
    tauEdrei gam α β {-t} = ENNReal.ofReal t * paramMult β t := by
  rw [tauEdrei_apply (measurableSet_singleton (-t)), atomMeasure_neg_singleton,
    atomMeasure_singleton]
  have hA : (∑' i, if α i = -t then ENNReal.ofReal (α i) else 0) = 0 := by
    refine (tsum_congr fun i => ?_).trans tsum_zero
    have hne : α i ≠ -t := by have := hα i; intro hc; rw [hc] at this; linarith
    simp [hne]
  have h0 : ({-t} : Set ℝ).indicator (1 : ℝ → ℝ≥0∞) 0 = 0 := by
    simp [ht.ne']
  rw [hA, h0]
  simp

/-- The total mass on the positive half-line is `Σ α_i`. -/
theorem tauEdrei_Ioi (hα : ∀ i, 0 ≤ α i) (hβ : ∀ j, 0 ≤ β j) (hsα : Summable α) :
    tauEdrei gam α β (Set.Ioi 0) = ENNReal.ofReal (∑' i, α i) := by
  rw [tauEdrei_apply measurableSet_Ioi, atomMeasure_apply measurableSet_Ioi,
    atomMeasure_apply measurableSet_Ioi]
  have hA : (∑' i, ENNReal.ofReal (α i) * (Set.Ioi (0 : ℝ)).indicator 1 (α i))
      = ENNReal.ofReal (∑' i, α i) := by
    rw [ENNReal.ofReal_tsum_of_nonneg hα hsα]
    refine tsum_congr fun i => ?_
    rcases eq_or_lt_of_le (hα i) with h | h
    · simp [← h]
    · simp [h]
  have hB : (∑' j, ENNReal.ofReal (β j) * (Set.Ioi (0 : ℝ)).indicator 1 (-β j)) = 0 := by
    refine (tsum_congr fun j => ?_).trans tsum_zero
    have : -β j ∉ Set.Ioi (0 : ℝ) := by simp [Set.mem_Ioi]; linarith [hβ j]
    simp [Set.indicator_of_notMem this]
  have h0 : (Set.Ioi (0 : ℝ)).indicator (1 : ℝ → ℝ≥0∞) 0 = 0 := by simp
  rw [hA, hB, h0]
  simp

/-- The total mass on the negative half-line is `Σ β_j`. -/
theorem tauEdrei_Iio (hα : ∀ i, 0 ≤ α i) (hβ : ∀ j, 0 ≤ β j) (hsβ : Summable β) :
    tauEdrei gam α β (Set.Iio 0) = ENNReal.ofReal (∑' j, β j) := by
  rw [tauEdrei_apply measurableSet_Iio, atomMeasure_apply measurableSet_Iio,
    atomMeasure_apply measurableSet_Iio]
  have hA : (∑' i, ENNReal.ofReal (α i) * (Set.Iio (0 : ℝ)).indicator 1 (α i)) = 0 := by
    refine (tsum_congr fun i => ?_).trans tsum_zero
    have : α i ∉ Set.Iio (0 : ℝ) := by simp [Set.mem_Iio]; linarith [hα i]
    simp [Set.indicator_of_notMem this]
  have hB : (∑' j, ENNReal.ofReal (β j) * (Set.Iio (0 : ℝ)).indicator 1 (-β j))
      = ENNReal.ofReal (∑' j, β j) := by
    rw [ENNReal.ofReal_tsum_of_nonneg hβ hsβ]
    refine tsum_congr fun j => ?_
    rcases eq_or_lt_of_le (hβ j) with h | h
    · simp [← h]
    · have : -β j ∈ Set.Iio (0 : ℝ) := by simp [Set.mem_Iio]; linarith
      simp [Set.indicator_of_mem this]
  have h0 : (Set.Iio (0 : ℝ)).indicator (1 : ℝ → ℝ≥0∞) 0 = 0 := by simp
  rw [hA, hB, h0]
  simp

end Atoms

/-! ## `cor:all-arrays-recovered`: the parameters are determined -/

section Rigid

variable {gam gam' : ℝ} {α β α' β' : ℕ → ℝ}

/-- **`cor:all-arrays-recovered`, the rigidity half, at countably many parameters.**  Two
normalized Schoenberg--Edrei symbols that agree near the origin have the same exponential rate,
the same numerator family and the same denominator family -- the families being compared through
the multiplicity of each parameter value, which is what `Multiset.map` compares in the finite
statement `CountLaw.symbolSeries_rigid`.

The two parameter sums are recorded as well: they are the masses of the two half-lines, and they
are what `eq:Qn` reads to recover `d_1`. -/
theorem seSymbol_rigid (hgam : 0 ≤ gam) (hα : ∀ i, 0 ≤ α i) (hβ : ∀ j, 0 ≤ β j)
    (hsα : Summable α) (hsβ : Summable β) (hnorm : gam + (∑' i, α i) + ∑' j, β j = 1)
    (hgam' : 0 ≤ gam') (hα' : ∀ i, 0 ≤ α' i) (hβ' : ∀ j, 0 ≤ β' j)
    (hsα' : Summable α') (hsβ' : Summable β')
    (hnorm' : gam' + (∑' i, α' i) + ∑' j, β' j = 1)
    (h : seSymbol gam α β =ᶠ[nhds (0 : ℂ)] seSymbol gam' α' β') :
    gam = gam' ∧ (∑' i, α i) = ∑' i, α' i ∧ (∑' j, β j) = ∑' j, β' j
      ∧ (∀ t, 0 < t → paramMult α t = paramMult α' t)
      ∧ ∀ t, 0 < t → paramMult β t = paramMult β' t := by
  have hτ : tauEdrei gam α β = tauEdrei gam' α' β' :=
    tauEdrei_eq_of_seSymbol_eventuallyEq hgam hα hβ hsα hsβ hnorm hgam' hα' hβ' hsα' hsβ' hnorm' h
  refine ⟨?_, ?_, ?_, fun t ht => ?_, fun t ht => ?_⟩
  · have hz : tauEdrei gam α β {0} = tauEdrei gam' α' β' {0} := by rw [hτ]
    rw [tauEdrei_singleton_zero, tauEdrei_singleton_zero] at hz
    exact (ENNReal.ofReal_eq_ofReal_iff hgam hgam').mp hz
  · have hz : tauEdrei gam α β (Set.Ioi 0) = tauEdrei gam' α' β' (Set.Ioi 0) := by rw [hτ]
    rw [tauEdrei_Ioi hα hβ hsα, tauEdrei_Ioi hα' hβ' hsα'] at hz
    exact (ENNReal.ofReal_eq_ofReal_iff (tsum_nonneg hα) (tsum_nonneg hα')).mp hz
  · have hz : tauEdrei gam α β (Set.Iio 0) = tauEdrei gam' α' β' (Set.Iio 0) := by rw [hτ]
    rw [tauEdrei_Iio hα hβ hsβ, tauEdrei_Iio hα' hβ' hsβ'] at hz
    exact (ENNReal.ofReal_eq_ofReal_iff (tsum_nonneg hβ) (tsum_nonneg hβ')).mp hz
  · have hz : tauEdrei gam α β {t} = tauEdrei gam' α' β' {t} := by rw [hτ]
    rw [tauEdrei_singleton_pos hβ ht, tauEdrei_singleton_pos hβ' ht] at hz
    exact (ENNReal.mul_right_inj (ENNReal.ofReal_pos.mpr ht).ne' ENNReal.ofReal_ne_top).mp hz
  · have hz : tauEdrei gam α β {-t} = tauEdrei gam' α' β' {-t} := by rw [hτ]
    rw [tauEdrei_singleton_neg hα ht, tauEdrei_singleton_neg hα' ht] at hz
    exact (ENNReal.mul_right_inj (ENNReal.ofReal_pos.mpr ht).ne' ENNReal.ofReal_ne_top).mp hz

/-! ## Non-vacuity: the multiplicity is a count

`paramMult` is an `ℝ≥0∞`-valued tsum, so it is worth pinning that it evaluates to a finite count
on a family that carries one parameter.  `SymbolLogDerivative.oneParam` is the family
`α_0 = 1/2`, all other parameters zero. -/

theorem paramMult_oneParam : paramMult oneParam (1 / 2) = 1 := by
  rw [paramMult, tsum_eq_single 0 fun i hi => by simp [oneParam, hi]]
  simp [oneParam]

/-- A value no parameter carries has multiplicity zero. -/
theorem paramMult_oneParam_one : paramMult oneParam 1 = 0 := by
  rw [paramMult]
  refine (tsum_congr fun i => ?_).trans tsum_zero
  by_cases hi : i = 0 <;> simp [oneParam, hi]

end Rigid

end EdreiRecon
