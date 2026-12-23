/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
-/
import EdreiRecon.PickImage
import EdreiRecon.WeakLimit

/-!
# Clause (2) of `cor:topological-embedding`: weak limits of parameter measures

Formalizes `shields-2026-zero-reconstruction-edrei.tex`, §4.3
(`cor:topological-embedding`), clause (2), on the finite-parameter stratum where the
parameter measure `τ_μ` of `thm:spectral-image` is an object of this development
(`EdreiRecon.ParamMeasure`, a finitely supported quantized mass function).

The corollary's leg `(3) ⟹ (2)` runs through one sentence of its proof: *"`K_{μ_m}` is a
function analytic on the unit disk whose Taylor coefficients at the origin are the moments of
`τ_{μ_m}`.  Those moments therefore converge, and `τ_{μ_m}` is supported in the fixed compact
`[-1,1]`, so (2) follows."*  Both halves are proved here.

* `hasSum_kernelOf` is the first half: for `|u| < 1` the kernel `K_τ(u) = ∫ dτ(s)/(1-su)` of
  `eq:parameter-measure` has the moments of `τ` as its Taylor coefficients.  Nothing is
  assumed beyond `|s| ≤ 1` on the support, which `ParamMeasure.support_subset_Icc` supplies;
  the interchange is a finite sum against a geometric series, so no convergence theorem beyond
  `hasSum_geometric_of_norm_lt_one` enters.
* `tendsto_toProbabilityMeasure_iff` is the second: a sequence of parameter measures converges
  weakly exactly when all of its moments converge.  That is
  `Shields.tendsto_iff_tendsto_integral_pow` on the compact interval `[-1,1]`, which is
  legitimate precisely because the support bound is uniform -- the same fact the paper cites
  when it says the measures are "supported in the fixed compact `[-1,1]`".

`tendsto_of_tendsto_momentOf` is the composite in the direction the corollary uses: moment
convergence, which the Taylor coefficients deliver, gives the weak limit.

What is **not** covered.  The corollary is stated for an arbitrary sequence of
Schoenberg--Edrei symbols, and for a symbol with infinitely many parameters `τ_μ` is not a
`ParamMeasure`: it is a genuine atomic measure with infinite support, and constructing it
needs the infinite-product side of `thm:spectral-image` that this development does not carry.
So this is clause (2) on the finite stratum, not clause (2).

Sorry-free.
-/

open MeasureTheory Filter Topology Set

namespace EdreiRecon

/-! ## Moments, and the Taylor coefficients of the kernel -/

/-- The `k`-th moment `∫ s^k dτ(s)` of a finitely supported mass function.

Named `paramMoment` rather than `momentOf`, which `EdreiRecon.LagrangeInversion` already uses
for the moments `m_j` of the *spectral* measure read off `L_μ` -- a different sequence of a
different measure, and the build rejects the clash rather than letting two of them answer to
one name. -/
def paramMoment (τ : ℝ →₀ ℝ) (k : ℕ) : ℝ := τ.sum fun s m => m * s ^ k

@[simp] theorem momentOf_zero (τ : ℝ →₀ ℝ) : paramMoment τ 0 = τ.sum fun _ m => m := by
  simp [paramMoment]

/-- **The Taylor coefficients of `K_τ` at the origin are the moments of `τ`.**  This is the
sentence `cor:topological-embedding`'s leg `(3) ⟹ (2)` turns on.

The interchange is a finite sum against a geometric series: `τ` has finite support and every
atom satisfies `|s| ≤ 1`, so `1/(1-su) = Σ_k s^k u^k` converges for `|u| < 1` and summing over
the support is a finite operation. -/
theorem hasSum_kernelOf {τ : ℝ →₀ ℝ} {u : ℂ}
    (hsupp : ∀ s ∈ τ.support, |s| ≤ 1) (hu : ‖u‖ < 1) :
    HasSum (fun k : ℕ => ((paramMoment τ k : ℝ) : ℂ) * u ^ k) (kernelOf τ u) := by
  classical
  have hterm : ∀ s ∈ τ.support,
      HasSum (fun k : ℕ => ((τ s : ℝ) : ℂ) * ((s : ℂ) * u) ^ k)
        (((τ s : ℝ) : ℂ) / (1 - (s : ℂ) * u)) := by
    intro s hs
    have hns : ‖(s : ℂ) * u‖ < 1 := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      calc |s| * ‖u‖ ≤ 1 * ‖u‖ :=
            mul_le_mul_of_nonneg_right (hsupp s hs) (norm_nonneg u)
        _ < 1 := by rw [one_mul]; exact hu
    simpa [div_eq_mul_inv] using
      (hasSum_geometric_of_norm_lt_one hns).mul_left ((τ s : ℝ) : ℂ)
  rw [kernelOf, Finsupp.sum]
  have hfun : ∀ k : ℕ, ((paramMoment τ k : ℝ) : ℂ) * u ^ k
      = ∑ s ∈ τ.support, ((τ s : ℝ) : ℂ) * ((s : ℂ) * u) ^ k := by
    intro k
    rw [paramMoment, Finsupp.sum]
    push_cast
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun s _ => by ring
  simpa only [← hfun] using hasSum_sum hterm

/-! ## The parameter measure as a measure -/

namespace ParamMeasure

variable (P : ParamMeasure)

/-- `τ` as a measure on the line: the weighted sum of its atoms. -/
noncomputable def toMeasure : Measure ℝ :=
  ∑ s ∈ P.mass.support, ENNReal.ofReal (P.mass s) • Measure.dirac s

theorem integral_toMeasure (f : ℝ → ℝ) :
    ∫ x, f x ∂P.toMeasure = ∑ s ∈ P.mass.support, P.mass s * f s := by
  rw [toMeasure, integral_finsetSum_measure fun s _ =>
    (integrable_dirac (by simp)).smul_measure (by simp)]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [integral_smul_measure, integral_dirac, smul_eq_mul,
    ENNReal.toReal_ofReal (P.nonneg s)]

theorem toMeasure_apply_univ : P.toMeasure Set.univ = 1 := by
  have h : P.toMeasure Set.univ = ∑ s ∈ P.mass.support, ENNReal.ofReal (P.mass s) := by
    simp only [toMeasure, Measure.finsetSum_apply, Measure.smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, mul_one]
  rw [h, ← ENNReal.ofReal_sum_of_nonneg fun s _ => P.nonneg s]
  have := P.total
  rw [Finsupp.sum] at this
  rw [this, ENNReal.ofReal_one]

instance : IsProbabilityMeasure P.toMeasure := ⟨P.toMeasure_apply_univ⟩

/-- `τ` charges nothing outside `[-1,1]`: `support_subset_Icc` is the paper's "total mass one
forces `|s| ≤ 1`". -/
theorem toMeasure_compl_Icc : P.toMeasure (Set.Icc (-1 : ℝ) 1)ᶜ = 0 := by
  simp only [toMeasure, Measure.finsetSum_apply, Measure.smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ measurableSet_Icc.compl]
  refine Finset.sum_eq_zero fun s hs => ?_
  have hmem : s ∈ Set.Icc (-1 : ℝ) 1 := P.support_subset_Icc hs
  rw [Set.indicator_of_notMem (by simpa using hmem), mul_zero]

/-- The `k`-th moment of the measure is `paramMoment`. -/
theorem integral_pow_toMeasure (k : ℕ) :
    ∫ x, x ^ k ∂P.toMeasure = paramMoment P.mass k := by
  rw [integral_toMeasure, paramMoment, Finsupp.sum]

/-- `τ` packaged as a `ProbabilityMeasure`, which is what weak convergence is stated for. -/
noncomputable def toProbabilityMeasure : ProbabilityMeasure ℝ := ⟨P.toMeasure, inferInstance⟩

@[simp] theorem coe_toProbabilityMeasure :
    (P.toProbabilityMeasure : Measure ℝ) = P.toMeasure := rfl

end ParamMeasure

/-! ## Weak convergence of parameter measures -/

/-- **Clause (2) of `cor:topological-embedding` on the finite stratum.**  A sequence of
parameter measures converges weakly exactly when all of its moments converge.

This is `Shields.tendsto_iff_tendsto_integral_pow` on `[-1,1]`, and the uniform support bound
is what makes that interval legitimate -- it is the paper's "`τ_{μ_m}` is supported in the
fixed compact `[-1,1]`".  Combined with `hasSum_kernelOf`, whose moments are the Taylor
coefficients of `K_{μ_m}`, this is the corollary's leg `(3) ⟹ (2)`. -/
theorem tendsto_toProbabilityMeasure_iff {ι : Type*} {L : Filter ι} {Ps : ι → ParamMeasure}
    {P : ParamMeasure} :
    Tendsto (fun i => (Ps i).toProbabilityMeasure) L (𝓝 P.toProbabilityMeasure) ↔
      ∀ k : ℕ, Tendsto (fun i => paramMoment (Ps i).mass k) L (𝓝 (paramMoment P.mass k)) := by
  have hiff := Shields.tendsto_iff_tendsto_integral_pow (a := (-1 : ℝ)) (b := 1) (L := L)
    (by norm_num) (μs := fun i => (Ps i).toProbabilityMeasure)
    (μ := P.toProbabilityMeasure)
    (fun i => (Ps i).toMeasure_compl_Icc) P.toMeasure_compl_Icc
  simpa only [ParamMeasure.coe_toProbabilityMeasure, ParamMeasure.integral_pow_toMeasure]
    using hiff

/-- The direction the corollary uses: moment convergence gives the weak limit. -/
theorem tendsto_of_tendsto_momentOf {ι : Type*} {L : Filter ι} {Ps : ι → ParamMeasure}
    {P : ParamMeasure}
    (h : ∀ k : ℕ, Tendsto (fun i => paramMoment (Ps i).mass k) L (𝓝 (paramMoment P.mass k))) :
    Tendsto (fun i => (Ps i).toProbabilityMeasure) L (𝓝 P.toProbabilityMeasure) :=
  tendsto_toProbabilityMeasure_iff.mpr h

/-! ## Clause (2) off the finite-parameter stratum

Neither half of the leg `(3) ⟹ (2)` reads the finite support.

The weak-limit half never read it at all: `Shields.tendsto_iff_tendsto_integral_pow` is stated
for arbitrary probability measures on a compact interval, and `EdreiRecon.WeakLimit` already
carries it in the corollary's vocabulary.  Only `hasSum_kernelOf` was tied to the `Finsupp`,
because it interchanged a *finite* sum with a geometric series.  `hasSum_kernelMeasure` is the
same interchange by dominated convergence, and `|s| ≤ 1` enters in exactly the place it did
before -- as the bound `‖(su)^k‖ ≤ ‖u‖^k`.

So the corollary's own content holds for **every** parameter measure carried by `[-1,1]`,
finitely supported or not.  What the finite stratum is still needed for is the *construction*
of `τ_μ` from the symbol, which is `thm:spectral-image`(1) ⟹ (3) and belongs to `PickImage`.
-/

section General

/-- `K_τ(u) = ∫ dτ(s)/(1-su)` of `eq:parameter-measure` for an arbitrary measure. -/
noncomputable def kernelMeasure (τ : Measure ℝ) (u : ℂ) : ℂ := ∫ s, (1 - (s : ℂ) * u)⁻¹ ∂τ

/-- On a parameter measure the two kernels agree, so the general statement subsumes the finitely
supported one. -/
theorem kernelMeasure_toMeasure (P : ParamMeasure) (u : ℂ) :
    kernelMeasure P.toMeasure u = kernelOf P.mass u := by
  classical
  rw [kernelMeasure, ParamMeasure.toMeasure, integral_finsetSum_measure fun s _ =>
    (integrable_dirac (by finiteness)).smul_measure (by simp), kernelOf, Finsupp.sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (P.nonneg s),
    Complex.real_smul, div_eq_mul_inv]

/-- **The Taylor coefficients of `K_τ` at the origin are the moments of `τ`, for every parameter
measure carried by `[-1,1]`.**  This is the sentence the leg `(3) ⟹ (2)` of
`cor:topological-embedding` turns on, with no finiteness assumption.

The interchange is dominated convergence against `‖u‖^k`, which is summable for `|u| < 1` and
integrable because `τ` is a probability measure. -/
theorem hasSum_kernelMeasure {τ : Measure ℝ} [IsProbabilityMeasure τ]
    (hsupp : τ (Set.Icc (-1 : ℝ) 1)ᶜ = 0) {u : ℂ} (hu : ‖u‖ < 1) :
    HasSum (fun k : ℕ => ((∫ s, s ^ k ∂τ : ℝ) : ℂ) * u ^ k) (kernelMeasure τ u) := by
  have hae : ∀ᵐ (s : ℝ) ∂τ, |s| ≤ 1 := by
    rw [ae_iff]
    refine measure_mono_null (fun s hs => ?_) hsupp
    simp only [Set.mem_ofPred_eq, not_le] at hs
    simp only [Set.mem_compl_iff, Set.mem_Icc, not_and_or, not_le]
    rcases abs_cases s with hc | hc
    · exact Or.inr (by rw [hc.1] at hs; linarith)
    · exact Or.inl (by rw [hc.1] at hs; linarith)
  have hmul : ∀ s : ℝ, |s| ≤ 1 → ‖(s : ℂ) * u‖ ≤ ‖u‖ := by
    intro s hs
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    calc |s| * ‖u‖ ≤ 1 * ‖u‖ := mul_le_mul_of_nonneg_right hs (norm_nonneg u)
      _ = ‖u‖ := one_mul _
  have hbound : ∀ k : ℕ, ∀ᵐ (s : ℝ) ∂τ, ‖((s : ℂ) * u) ^ k‖ ≤ ‖u‖ ^ k := by
    intro k
    filter_upwards [hae] with s hs
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hmul s hs) k
  have hlim : ∀ᵐ (s : ℝ) ∂τ, HasSum (fun k : ℕ => ((s : ℂ) * u) ^ k) (1 - (s : ℂ) * u)⁻¹ := by
    filter_upwards [hae] with s hs
    exact hasSum_geometric_of_norm_lt_one (lt_of_le_of_lt (hmul s hs) hu)
  have hkey := hasSum_integral_of_dominated_convergence (μ := τ)
    (F := fun (k : ℕ) (s : ℝ) => ((s : ℂ) * u) ^ k)
    (f := fun s : ℝ => (1 - (s : ℂ) * u)⁻¹)
    (bound := fun (k : ℕ) (_ : ℝ) => ‖u‖ ^ k)
    (fun k => by fun_prop) hbound
    (Filter.Eventually.of_forall fun _ => summable_geometric_of_lt_one (norm_nonneg u) hu)
    (integrable_const _) hlim
  have hfun : (fun k : ℕ => ((∫ s, s ^ k ∂τ : ℝ) : ℂ) * u ^ k)
      = fun k : ℕ => ∫ s, ((s : ℂ) * u) ^ k ∂τ := by
    funext k
    rw [show (fun s : ℝ => ((s : ℂ) * u) ^ k) = fun s : ℝ => ((s ^ k : ℝ) : ℂ) * u ^ k by
      funext s; push_cast; ring, integral_mul_const, integral_complex_ofReal]
  rw [kernelMeasure, hfun]
  exact hkey

end General

end EdreiRecon
