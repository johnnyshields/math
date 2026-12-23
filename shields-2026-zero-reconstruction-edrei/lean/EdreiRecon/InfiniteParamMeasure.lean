/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
-/
import EdreiRecon.ParamWeakLimit

/-!
# The parameter measure at infinitely many parameters

Formalizes `shields-2026-zero-reconstruction-edrei.tex`, §4.1 (`thm:spectral-image`,
`eq:tau-Edrei`, `eq:parameter-measure`) for a Schoenberg--Edrei symbol with countably many
parameters.

`PickImage` carries the parameter measure as `ParamMeasure`, a **finitely supported** mass
function, and says so: "finite support is the narrowing of the paper's *purely atomic*".  The
paper's `eq:tau-Edrei` is

  `τ_μ = γ δ_0 + Σ_i α_i δ_{α_i} + Σ_j β_j δ_{-β_j}`,

which for a normalized symbol has countably many atoms and total mass `γ + Σα + Σβ = 1`.  With
the parameters summable -- which is what `eq:SE-symbol` asks and what `InfiniteSymbol` consumes
-- that is a perfectly good probability measure, and this file builds it.

* `atomMeasure` is a countable weighted sum of Diracs, with its mass, support and integral.
* `tauEdrei` is `eq:tau-Edrei`, a probability measure carried by `[-1,1]`
  (`tauEdrei_compl_Icc`): every atom is bounded by the total mass, which is `1`.
* `kernelMeasure_tauEdrei` is `eq:parameter-measure`'s right-hand side evaluated:
  `K_τ(u) = γ + Σ_i α_i/(1-α_i u) + Σ_j β_j/(1+β_j u)`, the logarithmic derivative `-f'/f`
  of the symbol.  The atom at `-β_j` carrying mass `β_j` is what turns `1/(1-su)` into
  `1/(1+β_j u)`, which is why the denominator parameters enter with a sign in the support and
  not in the mass.

With `ParamWeakLimit.hasSum_kernelMeasure` this makes clause (2) of `cor:topological-embedding`
apply to an infinite-parameter symbol: `τ_μ` is an object, it is carried by the fixed compact
`[-1,1]`, and the Taylor coefficients of its kernel are its moments.

The identity proved here is the one `eq:tau-Edrei` asserts about the measure, not the one that
ties it to `μ`.  `SymbolLogDerivative` supplies that tie: `logDeriv_seSymbol` is
`f'/f = K_τ(-u)` on `‖u‖ < 1/2`, where the symbol is built as a convergent product of the same
parameters.  What is still open on the (1) ⟹ (3) leg is the coefficient side -- that the Taylor
coefficients of that symbol are the sequence `InfiniteSymbol.seSeqInf` builds.

Sorry-free.
-/

open MeasureTheory Filter Topology Set

namespace EdreiRecon

/-! ## Countable atomic measures -/

section AtomMeasure

variable {m pt : ℕ → ℝ}

/-- Mass `m i` at the point `pt i`, summed over `i`. -/
noncomputable def atomMeasure (m pt : ℕ → ℝ) : Measure ℝ :=
  Measure.sum fun i => ENNReal.ofReal (m i) • Measure.dirac (pt i)

theorem atomMeasure_apply {s : Set ℝ} (hs : MeasurableSet s) :
    atomMeasure m pt s = ∑' i, ENNReal.ofReal (m i) * s.indicator 1 (pt i) := by
  rw [atomMeasure, Measure.sum_apply _ hs]
  exact tsum_congr fun i => by
    rw [Measure.smul_apply, smul_eq_mul, Measure.dirac_apply' _ hs]

theorem atomMeasure_univ (hm : ∀ i, 0 ≤ m i) (hsum : Summable m) :
    atomMeasure m pt Set.univ = ENNReal.ofReal (∑' i, m i) := by
  rw [atomMeasure_apply MeasurableSet.univ,
    tsum_congr fun i => (by simp :
      ENNReal.ofReal (m i) * (Set.univ : Set ℝ).indicator 1 (pt i) = ENNReal.ofReal (m i)),
    ENNReal.ofReal_tsum_of_nonneg hm hsum]

/-- The atoms sit where the points are, so the measure charges nothing outside any measurable
set containing them. -/
theorem atomMeasure_compl_eq_zero {s : Set ℝ} (hs : MeasurableSet s) (h : ∀ i, pt i ∈ s) :
    atomMeasure m pt sᶜ = 0 := by
  rw [atomMeasure_apply hs.compl]
  refine (tsum_congr fun i => ?_).trans tsum_zero
  simp [h i]

theorem isFiniteMeasure_atomMeasure (hm : ∀ i, 0 ≤ m i) (hsum : Summable m) :
    IsFiniteMeasure (atomMeasure m pt) :=
  ⟨by rw [atomMeasure_univ hm hsum]; exact ENNReal.ofReal_lt_top⟩

/-- Integration against a countable atomic measure is the weighted sum over the atoms. -/
theorem integral_atomMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {f : ℝ → E} (hf : Integrable f (atomMeasure m pt)) (hm : ∀ i, 0 ≤ m i) :
    ∫ x, f x ∂(atomMeasure m pt) = ∑' i, m i • f (pt i) := by
  have hf' : Integrable f (Measure.sum fun i => ENNReal.ofReal (m i) • Measure.dirac (pt i)) := hf
  rw [atomMeasure, integral_sum_measure hf']
  exact tsum_congr fun i => by
    rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (hm i)]

end AtomMeasure

/-! ## `eq:tau-Edrei` -/

section TauEdrei

variable {gam : ℝ} {α β : ℕ → ℝ}

/-- **Paper `eq:tau-Edrei`.**  `τ_μ = γδ_0 + Σ_i α_i δ_{α_i} + Σ_j β_j δ_{-β_j}`, the parameter
measure of a normalized Schoenberg--Edrei symbol, with no restriction on how many parameters
are nonzero. -/
noncomputable def tauEdrei (gam : ℝ) (α β : ℕ → ℝ) : Measure ℝ :=
  ENNReal.ofReal gam • Measure.dirac 0 + atomMeasure α α + atomMeasure β (fun j => -β j)

/-- The normalization `γ + Σα + Σβ = 1` of `thm:spectral-image`(1) makes `τ_μ` a probability
measure. -/
theorem tauEdrei_univ (hα : ∀ i, 0 ≤ α i) (hβ : ∀ j, 0 ≤ β j)
    (hsα : Summable α) (hsβ : Summable β) :
    tauEdrei gam α β Set.univ
      = ENNReal.ofReal gam + ENNReal.ofReal (∑' i, α i) + ENNReal.ofReal (∑' j, β j) := by
  rw [tauEdrei, Measure.coe_add, Pi.add_apply, Measure.coe_add, Pi.add_apply,
    atomMeasure_univ hα hsα, atomMeasure_univ hβ hsβ, Measure.smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, mul_one]

theorem isProbabilityMeasure_tauEdrei (hgam : 0 ≤ gam) (hα : ∀ i, 0 ≤ α i) (hβ : ∀ j, 0 ≤ β j)
    (hsα : Summable α) (hsβ : Summable β)
    (hnorm : gam + (∑' i, α i) + ∑' j, β j = 1) :
    IsProbabilityMeasure (tauEdrei gam α β) := by
  have hsa : (0 : ℝ) ≤ ∑' i, α i := tsum_nonneg hα
  have hsb : (0 : ℝ) ≤ ∑' j, β j := tsum_nonneg hβ
  refine ⟨?_⟩
  rw [tauEdrei_univ hα hβ hsα hsβ, ← ENNReal.ofReal_add hgam hsa,
    ← ENNReal.ofReal_add (by linarith) hsb, hnorm, ENNReal.ofReal_one]

/-- Every parameter is bounded by the total mass, which is `1`.  This is the paper's "total mass
one forces `|s| ≤ 1`", read on the parameters rather than on the atoms. -/
theorem param_le_one (hgam : 0 ≤ gam) (hα : ∀ i, 0 ≤ α i) (hβ : ∀ j, 0 ≤ β j)
    (hsα : Summable α) (hsβ : Summable β)
    (hnorm : gam + (∑' i, α i) + ∑' j, β j = 1) :
    (∀ i, α i ≤ 1) ∧ ∀ j, β j ≤ 1 := by
  have hsa : (0 : ℝ) ≤ ∑' i, α i := tsum_nonneg hα
  have hsb : (0 : ℝ) ≤ ∑' j, β j := tsum_nonneg hβ
  constructor
  · intro i
    have := hsα.le_tsum i fun k _ => hα k
    linarith
  · intro j
    have := hsβ.le_tsum j fun k _ => hβ k
    linarith

/-- `τ_μ` is carried by the fixed compact `[-1,1]`, which is the hypothesis
`ParamWeakLimit.hasSum_kernelMeasure` and `Shields.tendsto_iff_tendsto_integral_pow` read. -/
theorem tauEdrei_compl_Icc (hgam : 0 ≤ gam) (hα : ∀ i, 0 ≤ α i) (hβ : ∀ j, 0 ≤ β j)
    (hsα : Summable α) (hsβ : Summable β)
    (hnorm : gam + (∑' i, α i) + ∑' j, β j = 1) :
    tauEdrei gam α β (Set.Icc (-1 : ℝ) 1)ᶜ = 0 := by
  obtain ⟨hα1, hβ1⟩ := param_le_one hgam hα hβ hsα hsβ hnorm
  have h0 : (ENNReal.ofReal gam • Measure.dirac (0 : ℝ)) (Set.Icc (-1 : ℝ) 1)ᶜ = 0 := by
    rw [Measure.smul_apply, smul_eq_mul, Measure.dirac_apply' _ measurableSet_Icc.compl,
      Set.indicator_of_notMem (by simp), mul_zero]
  have hA : atomMeasure α α (Set.Icc (-1 : ℝ) 1)ᶜ = 0 :=
    atomMeasure_compl_eq_zero measurableSet_Icc fun i =>
      Set.mem_Icc.mpr ⟨by linarith [hα i], hα1 i⟩
  have hB : atomMeasure β (fun j => -β j) (Set.Icc (-1 : ℝ) 1)ᶜ = 0 :=
    atomMeasure_compl_eq_zero measurableSet_Icc fun j =>
      Set.mem_Icc.mpr ⟨by linarith [hβ1 j], by linarith [hβ j]⟩
  rw [tauEdrei, Measure.coe_add, Pi.add_apply, Measure.coe_add, Pi.add_apply, h0, hA, hB]
  simp

/-! ## `eq:parameter-measure` evaluated -/

/-- The kernel integrand is bounded on `[-1,1]` when `|u| < 1`, so it is integrable against any
finite measure carried there. -/
theorem integrable_kernelIntegrand {τ : Measure ℝ} [IsFiniteMeasure τ]
    (hsupp : τ (Set.Icc (-1 : ℝ) 1)ᶜ = 0) {u : ℂ} (hu : ‖u‖ < 1) :
    Integrable (fun s : ℝ => (1 - (s : ℂ) * u)⁻¹) τ := by
  have hae : ∀ᵐ (s : ℝ) ∂τ, |s| ≤ 1 := by
    rw [ae_iff]
    refine measure_mono_null (fun s hs => ?_) hsupp
    simp only [Set.mem_ofPred_eq, not_le] at hs
    simp only [Set.mem_compl_iff, Set.mem_Icc, not_and_or, not_le]
    rcases abs_cases s with hc | hc
    · exact Or.inr (by rw [hc.1] at hs; linarith)
    · exact Or.inl (by rw [hc.1] at hs; linarith)
  refine Integrable.mono' (integrable_const ((1 - ‖u‖)⁻¹)) (by fun_prop) ?_
  filter_upwards [hae] with s hs
  have hsu : ‖(s : ℂ) * u‖ ≤ ‖u‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    calc |s| * ‖u‖ ≤ 1 * ‖u‖ := mul_le_mul_of_nonneg_right hs (norm_nonneg u)
      _ = ‖u‖ := one_mul _
  have hge : (1 : ℝ) - ‖u‖ ≤ ‖1 - (s : ℂ) * u‖ := by
    have := norm_sub_norm_le (1 : ℂ) ((s : ℂ) * u)
    simp only [norm_one] at this
    linarith
  have hpos : (0 : ℝ) < 1 - ‖u‖ := by linarith
  rw [norm_inv]
  exact (inv_le_inv₀ (lt_of_lt_of_le hpos hge) hpos).mpr hge

/-- **Paper `eq:parameter-measure`, evaluated on `eq:tau-Edrei`.**
`K_τ(u) = γ + Σ_i α_i/(1-α_i u) + Σ_j β_j/(1+β_j u)`, which is the logarithmic derivative
`-f'/f` of the Schoenberg--Edrei symbol.

The atom at `-β_j` carrying mass `β_j` is what turns `1/(1-su)` into `1/(1+β_j u)`: a
denominator parameter enters with a sign in the *support* and not in the mass. -/
theorem kernelMeasure_tauEdrei (hgam : 0 ≤ gam) (hα : ∀ i, 0 ≤ α i) (hβ : ∀ j, 0 ≤ β j)
    (hsα : Summable α) (hsβ : Summable β)
    (hnorm : gam + (∑' i, α i) + ∑' j, β j = 1) {u : ℂ} (hu : ‖u‖ < 1) :
    kernelMeasure (tauEdrei gam α β) u
      = (gam : ℂ) + (∑' i, (α i : ℂ) * (1 - (α i : ℂ) * u)⁻¹)
        + ∑' j, (β j : ℂ) * (1 + (β j : ℂ) * u)⁻¹ := by
  obtain ⟨hα1, hβ1⟩ := param_le_one hgam hα hβ hsα hsβ hnorm
  haveI : IsProbabilityMeasure (tauEdrei gam α β) :=
    isProbabilityMeasure_tauEdrei hgam hα hβ hsα hsβ hnorm
  have hint : Integrable (fun s : ℝ => (1 - (s : ℂ) * u)⁻¹) (tauEdrei gam α β) :=
    integrable_kernelIntegrand (tauEdrei_compl_Icc hgam hα hβ hsα hsβ hnorm) hu
  rw [kernelMeasure]
  rw [tauEdrei] at hint ⊢
  have hint01 : Integrable (fun s : ℝ => (1 - (s : ℂ) * u)⁻¹)
      (ENNReal.ofReal gam • Measure.dirac 0 + atomMeasure α α) := hint.left_of_add_measure
  have hintC : Integrable (fun s : ℝ => (1 - (s : ℂ) * u)⁻¹)
      (atomMeasure β fun j => -β j) := hint.right_of_add_measure
  have hint0 : Integrable (fun s : ℝ => (1 - (s : ℂ) * u)⁻¹)
      (ENNReal.ofReal gam • Measure.dirac 0) := hint01.left_of_add_measure
  have hintB : Integrable (fun s : ℝ => (1 - (s : ℂ) * u)⁻¹) (atomMeasure α α) :=
    hint01.right_of_add_measure
  rw [integral_add_measure hint01 hintC, integral_add_measure hint0 hintB]
  congr 1
  · congr 1
    · rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal hgam]
      push_cast
      simp
    · rw [integral_atomMeasure hintB hα]
      exact tsum_congr fun i => by rw [Complex.real_smul]
  · rw [integral_atomMeasure hintC hβ]
    refine tsum_congr fun j => ?_
    rw [Complex.real_smul]
    push_cast
    ring_nf

/-- Non-vacuity: at `γ = 1` with no root parameters the symbol is `e^{-u}`, `τ_μ = δ_0`, and
`K_τ ≡ 1`.  This exercises the normalization and both `tsum`s at once. -/
theorem kernelMeasure_tauEdrei_exp {u : ℂ} (hu : ‖u‖ < 1) :
    kernelMeasure (tauEdrei 1 (fun _ => 0) fun _ => 0) u = 1 := by
  have hz : ∀ _i : ℕ, (0 : ℝ) ≤ (0 : ℝ) := fun _ => le_rfl
  have hs : Summable (fun _ : ℕ => (0 : ℝ)) := summable_zero
  have hnorm : (1 : ℝ) + (∑' _i : ℕ, (0 : ℝ)) + ∑' _j : ℕ, (0 : ℝ) = 1 := by simp
  rw [kernelMeasure_tauEdrei zero_le_one hz hz hs hs hnorm hu]
  norm_num

end TauEdrei

end EdreiRecon
