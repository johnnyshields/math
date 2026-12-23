import EdreiClass.MobiusInvolution
import EdreiClass.QModel
import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Measure.Support
import Mathlib.MeasureTheory.VectorMeasure.Basic
import Mathlib.Probability.CDF

/-!
# Cross-rank increments

Formalizes `shields-2026-edrei-spectral-classification.tex`, §11 «Cross-rank increments and
ordered subclasses» (`sec:increments`, `prop:rank-increment`, `eq:G-increment`), and the
`cor:phase-density` transform `eq:Gk` it builds on.

`prop:rank-increment` has a positive half and a negative half.  The positive half computes the
increment; the negative half says the increment is not of one sign and that consecutive ranks
carry no stochastic order.

What is proved, and unconditionally:

* The Cauchy–Stieltjes transform `G_{f,k}` of `eq:Gk` (`cauchyTransform`), which no earlier
  module defines, together with the integrability that makes it a genuine Bochner integral off
  the support (`integrable_cauchyKernel`, and the two cases the paper uses:
  `integrable_cauchyKernel_of_im_ne_zero` off the real axis and
  `integrable_cauchyKernel_of_support_subset` at a real point outside a band).
* The telescoping of the exterior product, `𝔛_{k+2} = 𝔛_k · χ_{k+1} · χ_{k+2}`
  (`exteriorProd_add_two`), and its logarithmic-derivative form
  (`logDeriv_exteriorProd_comp_inv_sub`).
* Mass zero of the signed increment `μ_{f,k+2} - μ_{f,k}` (`signedIncrement_univ`) and its
  confinement to the union of the two adjacent bands
  (`signedIncrement_eq_zero_of_disjoint_support`, `signedIncrement_eq_zero_of_bands`), and its
  nonnegativity off the inner band (`signedIncrement_nonneg_of_disjoint_inner`).
* The negative half in the abstract: two probability measures whose supports are intervals
  nested strictly at both ends have crossing distribution functions
  (`cdf_lt_and_lt_cdf_of_support_ssubset`), so neither stochastic order holds
  (`not_stochasticallyLE_and_not_stochasticallyLE`) and the signed increment takes both signs
  (`exists_signedIncrement_pos_and_exists_neg`).  Those hypotheses are satisfiable, by the
  uniform measures on two strictly nested intervals (`support_cond_Icc`,
  `not_stochasticallyLE_nonvacuous`), so the conclusion is not vacuous.
* The instantiation on the geometric `q`-model of `thm:q-rank-order`, whose bands are strictly
  nested outward (`QModel.band_ssubset`): `q_no_stochastic_order`, and
  `q_no_stochastic_order_nonvacuous`, which supplies the band ordering from the rank recursion
  rather than assuming it.

The paper routes the crossing through self-duality of `D_q` and the resulting symmetry of every
`μ_{q,k}` about `1/2`.  That symmetry is not used below: strict two-sided nesting of the interval
supports is enough, because a distribution function vanishes to the left of its support and
equals `1` to the right of it.  The symmetry shortens the argument by deriving the right-endpoint
statement from the left-endpoint one; each is direct.

What is conditional here: `eq:Gk` itself, as a field of the bundle `StieltjesLaw`, never a
`sorry`; `eq:G-increment` is proved from it unconditionally (`cauchyTransform_add_two_sub`).

The attribution above was wrong and is corrected: the paper does **not** get `eq:Gk` from
Sokhotski–Plemelj.  At `cor:phase-density` it says the jump formula gives \eqref{eq:phase-law},
and that *differentiating the logarithmic potential* gives \eqref{eq:Gk}.  Appendix A supplies a
second, independent route through \eqref{eq:app-stieltjes-limit}, and that is the one
`PotentialTheory.cauchy_eq_of_tendsto_logDeriv` formalizes — so what `eq:Gk` still waits on is
the Andréief cluster estimate, not a jump formula.  `stieltjesLaw_nonvacuous` checks the bundle is
satisfiable by a family that is not the zero family.

What is not formalized: `eq:measure-increment`, the Riesz form
`μ_{f,k+2} - μ_{f,k} = -(1/2π) Δ log|χ_{k+1}(1/z)χ_{k+2}(1/z)|`.  It is `eq:G-increment` read
through `thm:riesz`, and the distributional Laplacian it needs is the second field of
`EdreiClass.Missing`, still absent from Mathlib.  The mass and support statements below are
proved directly about the two measures instead, so they do not depend on it.

Indexing: the paper numbers the inverse branches `χ_1, …, χ_k`, so its `χ_{k+1}χ_{k+2}` is
`χ k · χ (k+1)` in the zero-based indexing of `exteriorProd`.

Mathlib carries `ProbabilityTheory.cdf` but no stochastic order at that revision: a search of
`Mathlib/Probability` and `Mathlib/Order` by statement shape — a relation between measures given
by a pointwise inequality of `Iic`-measures, or by a coupling — returns nothing, and no open pull
request supplies one.  `StochasticallyLE` below is therefore defined here, in terms of `cdf`, and
the crossing theorem is also stated in the name-independent `cdf` form.

Sorry-free.
-/

open MeasureTheory Filter Topology Set ProbabilityTheory
open scoped ENNReal NNReal

namespace EdreiClass.Increment

/-! ### The Cauchy–Stieltjes transform -/

/-- The Cauchy–Stieltjes transform of a measure on the real line, evaluated at a complex point:
the left-hand side of `eq:Gk`.  The convention matches `logPotential`, which integrates the real
kernel `log ‖z - p‖` against the same measures. -/
noncomputable def cauchyTransform (μ : Measure ℝ) (z : ℂ) : ℂ := ∫ p, (z - (p : ℂ))⁻¹ ∂μ

/-- The Cauchy kernel is integrable against a finite measure carried by a set on which it is
bounded.  This is what makes `eq:Gk` an identity between numbers rather than between formal
integrals. -/
theorem integrable_cauchyKernel {μ : Measure ℝ} [IsFiniteMeasure μ] {z : ℂ} {δ : ℝ} {s : Set ℝ}
    (hs : MeasurableSet s) (hμ : μ sᶜ = 0) (hδ : 0 < δ)
    (hbd : ∀ p ∈ s, δ ≤ ‖z - (p : ℂ)‖) :
    Integrable (fun p : ℝ => (z - (p : ℂ))⁻¹) μ := by
  have hmem : s ∈ ae μ := mem_ae_iff.mpr hμ
  have hne : ∀ p ∈ s, z - (p : ℂ) ≠ 0 := fun p hp =>
    norm_pos_iff.mp (lt_of_lt_of_le hδ (hbd p hp))
  have hcont : ContinuousOn (fun p : ℝ => (z - (p : ℂ))⁻¹) s :=
    ContinuousOn.inv₀ (continuous_const.sub Complex.continuous_ofReal).continuousOn hne
  have hrs : μ.restrict s = μ := Measure.restrict_eq_self_of_ae_mem hmem
  have hmeas : AEStronglyMeasurable (fun p : ℝ => (z - (p : ℂ))⁻¹) μ := by
    have h := hcont.aestronglyMeasurable (μ := μ) hs
    rwa [hrs] at h
  refine Integrable.mono' (integrable_const δ⁻¹) hmeas ?_
  filter_upwards [hmem] with p hp
  rw [norm_inv]
  exact inv_anti₀ hδ (hbd p hp)

/-- Off the real axis the kernel is bounded by `|Im z|⁻¹` everywhere, so the transform of any
finite measure is defined there. -/
theorem integrable_cauchyKernel_of_im_ne_zero {μ : Measure ℝ} [IsFiniteMeasure μ] {z : ℂ}
    (hz : z.im ≠ 0) : Integrable (fun p : ℝ => (z - (p : ℂ))⁻¹) μ := by
  refine integrable_cauchyKernel MeasurableSet.univ (by simp) (abs_pos.mpr hz) fun p _ => ?_
  simpa using Complex.abs_im_le_norm (z - (p : ℂ))

/-- At a real point outside a band, the kernel is bounded on the band, so the transform of a
measure carried by the band is defined.  This is the case `eq:Gk` is stated in: `z` outside
`[p_{k,-}, p_{k,+}]`. -/
theorem integrable_cauchyKernel_of_support_subset {μ : Measure ℝ} [IsFiniteMeasure μ] {a b x : ℝ}
    (hμ : μ.support ⊆ Icc a b) (hx : b < x) :
    Integrable (fun p : ℝ => ((x : ℂ) - (p : ℂ))⁻¹) μ := by
  refine integrable_cauchyKernel (s := Icc a b) measurableSet_Icc ?_ (sub_pos.mpr hx)
    fun p hp => ?_
  · exact measure_mono_null (compl_subset_compl.mpr hμ) (Measure.measure_compl_support (μ := μ))
  · rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    rw [le_abs]
    exact Or.inl (by linarith [hp.2])

/-- The transform of a point mass, which is what the transform of an empirical measure is built
from: `G(z) = (z - t)⁻¹`. -/
theorem cauchyTransform_dirac (t : ℝ) (z : ℂ) :
    cauchyTransform (Measure.dirac t) z = (z - (t : ℂ))⁻¹ :=
  integral_dirac _ t

/-! ### The telescoping exterior product and `eq:G-increment` -/

/-- Fact (1) of `prop:rank-increment`: the exterior product telescopes,
`𝔛_{k+2}/𝔛_k = χ_{k+1}χ_{k+2}`.  Definitional in `exteriorProd`; no nonvanishing hypothesis is
needed because the statement is multiplicative rather than a quotient. -/
theorem exteriorProd_add_two {K : Type*} [Field K] (χ : ℕ → K → K) (k : ℕ) (w : K) :
    exteriorProd χ (k + 2) w = exteriorProd χ k w * (χ k w * χ (k + 1) w) := by
  simp only [exteriorProd, Finset.prod_range_succ, mul_assoc]

/-- The logarithmic derivative of `z ↦ 𝔛_k(1/z)` is the sum of the logarithmic derivatives of
the branches, which is the form `eq:Gk` differentiates. -/
theorem logDeriv_exteriorProd_comp_inv {χ : ℕ → ℂ → ℂ} {k : ℕ} {z : ℂ}
    (hne : ∀ ν < k, χ ν z⁻¹ ≠ 0) (hdiff : ∀ ν < k, DifferentiableAt ℂ (fun w => χ ν w⁻¹) z) :
    logDeriv (fun w => exteriorProd χ k w⁻¹) z
      = ∑ ν ∈ Finset.range k, logDeriv (fun w => χ ν w⁻¹) z := by
  simpa only [exteriorProd] using
    logDeriv_fun_prod (f := fun ν => fun w : ℂ => χ ν w⁻¹) (s := Finset.range k) (x := z)
      (fun ν hν => hne ν (Finset.mem_range.mp hν))
      (fun ν hν => hdiff ν (Finset.mem_range.mp hν))

/-- The logarithmic-derivative form of the telescoping: the two extra branches are all that
separates consecutive odd ranks. -/
theorem logDeriv_exteriorProd_comp_inv_sub {χ : ℕ → ℂ → ℂ} {k : ℕ} {z : ℂ}
    (hne : ∀ ν < k + 2, χ ν z⁻¹ ≠ 0)
    (hdiff : ∀ ν < k + 2, DifferentiableAt ℂ (fun w => χ ν w⁻¹) z) :
    logDeriv (fun w => exteriorProd χ (k + 2) w⁻¹) z
        - logDeriv (fun w => exteriorProd χ k w⁻¹) z
      = logDeriv (fun w => χ k w⁻¹ * χ (k + 1) w⁻¹) z := by
  rw [logDeriv_exteriorProd_comp_inv (fun ν hν => hne ν (by omega))
        (fun ν hν => hdiff ν (by omega)),
    logDeriv_exteriorProd_comp_inv (fun ν hν => hne ν (by omega))
        (fun ν hν => hdiff ν (by omega)),
    logDeriv_fun_mul z (hne k (by omega)) (hne (k + 1) (by omega)) (hdiff k (by omega))
        (hdiff (k + 1) (by omega)), Finset.sum_range_succ, Finset.sum_range_succ]
  ring

/-- `eq:Gk` of `cor:phase-density`, recorded as a hypothesis rather than proved.

The paper obtains it by differentiating the logarithmic potential, and gives a second route in
Appendix A through \eqref{eq:app-stieltjes-limit}.  `PotentialTheory.cauchy_eq_of_tendsto_logDeriv`
takes that second route and reduces this field to the Andréief cluster estimate.  Mathlib has no
Plemelj/Privalov boundary identity by name, but `PotentialTheory` builds the Poisson kernel and
Stieltjes inversion from `Probability/Distributions/Cauchy.lean`, so no jump formula is missing
for what this file needs.

`Ω` is the set where the identity is asserted; in the paper it is the complement of the active
switching interval `[p_{k,-}, p_{k,+}]`, where the selected product is a single branch. -/
structure StieltjesLaw (χ : ℕ → ℂ → ℂ) (μ : ℕ → Measure ℝ) (Ω : Set ℂ) : Prop where
  /-- `eq:Gk`: on `Ω` the transform of the rank-`k` limiting measure is minus the logarithmic
  derivative of `z ↦ 𝔛_k(1/z)`. -/
  cauchy_eq : ∀ k, ∀ z ∈ Ω,
    cauchyTransform (μ k) z = -logDeriv (fun w => exteriorProd χ k w⁻¹) z

/-- `eq:G-increment` of `prop:rank-increment`, proved from `eq:Gk` and nothing else.  In the
paper's one-based branch numbering the right-hand side is
`-(d/dz) log(χ_{k+1}(1/z) χ_{k+2}(1/z))`. -/
theorem cauchyTransform_add_two_sub {χ : ℕ → ℂ → ℂ} {μ : ℕ → Measure ℝ} {Ω : Set ℂ}
    (h : StieltjesLaw χ μ Ω) {k : ℕ} {z : ℂ} (hz : z ∈ Ω)
    (hne : ∀ ν < k + 2, χ ν z⁻¹ ≠ 0)
    (hdiff : ∀ ν < k + 2, DifferentiableAt ℂ (fun w => χ ν w⁻¹) z) :
    cauchyTransform (μ (k + 2)) z - cauchyTransform (μ k) z
      = -logDeriv (fun w => χ k w⁻¹ * χ (k + 1) w⁻¹) z := by
  rw [h.cauchy_eq (k + 2) z hz, h.cauchy_eq k z hz, neg_sub_neg,
    ← logDeriv_exteriorProd_comp_inv_sub hne hdiff]
  ring

/-- `StieltjesLaw` is satisfiable by a family that is not the zero family, so it is not a
disguised contradiction that would discharge everything downstream: with every branch the
identity, `𝔛_k(1/z) = z^{-k}` and the transform of `k · δ_0` is `k/z`. -/
theorem stieltjesLaw_nonvacuous :
    StieltjesLaw (fun _ => id) (fun k => (k : ℝ≥0∞) • Measure.dirac (0 : ℝ)) {z : ℂ | z ≠ 0} := by
  refine ⟨fun k z hz => ?_⟩
  have hz0 : z ≠ 0 := hz
  have hprod : (fun w : ℂ => exteriorProd (fun _ => id) k w⁻¹) = fun w : ℂ => w ^ (-(k : ℤ)) := by
    funext w
    simp [exteriorProd, Finset.prod_const, ← zpow_natCast, ← zpow_neg]
  rw [cauchyTransform, integral_smul_measure, integral_dirac, hprod, logDeriv_zpow]
  simp [Complex.real_smul, div_eq_mul_inv]

/-! ### Mass zero and the support of the signed increment -/

section Signed

variable {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]

/-- The signed increment `μ_{f,k+2} - μ_{f,k}` of `eq:measure-increment`, as a signed measure. -/
noncomputable def signedIncrement (μ ν : Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    SignedMeasure ℝ := ν.toSignedMeasure - μ.toSignedMeasure

theorem signedIncrement_apply {s : Set ℝ} (hs : MeasurableSet s) :
    signedIncrement μ ν s = ν.real s - μ.real s := by
  rw [signedIncrement, sub_apply, Measure.toSignedMeasure_apply_measurable hs,
    Measure.toSignedMeasure_apply_measurable hs]

/-- The signed increment has total mass zero: both ranks carry probability measures. -/
theorem signedIncrement_univ [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    signedIncrement μ ν univ = 0 := by
  rw [signedIncrement_apply MeasurableSet.univ]
  simp [Measure.real]

/-- The signed increment is carried by the union of the two supports: it vanishes on every
measurable set disjoint from that union. -/
theorem signedIncrement_eq_zero_of_disjoint_support {s : Set ℝ} (hs : MeasurableSet s)
    (hdisj : Disjoint s (μ.support ∪ ν.support)) : signedIncrement μ ν s = 0 := by
  have hsub : s ⊆ μ.supportᶜ ∩ ν.supportᶜ := by
    rw [← Set.compl_union]
    exact hdisj.subset_compl_right
  have hμs : μ s = 0 :=
    measure_mono_null (hsub.trans inter_subset_left) (Measure.measure_compl_support (μ := μ))
  have hνs : ν s = 0 :=
    measure_mono_null (hsub.trans inter_subset_right) (Measure.measure_compl_support (μ := ν))
  rw [signedIncrement_apply hs, Measure.real, Measure.real, hμs, hνs]
  simp

/-- `prop:rank-increment`, support half: with the two ranks carried by their bands, the signed
increment is supported in the union of the two adjacent rank bands. -/
theorem signedIncrement_eq_zero_of_bands {I J s : Set ℝ} (hs : MeasurableSet s)
    (hμ : μ Iᶜ = 0) (hν : ν Jᶜ = 0) (hdisj : Disjoint s (I ∪ J)) :
    signedIncrement μ ν s = 0 := by
  have hsub : s ⊆ Iᶜ ∩ Jᶜ := by
    rw [← Set.compl_union]
    exact hdisj.subset_compl_right
  rw [signedIncrement_apply hs, Measure.real, Measure.real,
    measure_mono_null (hsub.trans inter_subset_left) hμ,
    measure_mono_null (hsub.trans inter_subset_right) hν]
  simp

/-- `prop:rank-increment`: the increment is nonnegative on every measurable set the inner band
misses, which is the paper's "positive on `I_{k+2} ∖ I_k`".  Strict positivity is a statement
about a set the outer band charges, not about every subset of the difference: a null subset of
the difference carries increment zero. -/
theorem signedIncrement_nonneg_of_disjoint_inner {I s : Set ℝ} (hs : MeasurableSet s)
    (hμ : μ Iᶜ = 0) (hdisj : Disjoint s I) : 0 ≤ signedIncrement μ ν s := by
  have hμs : μ.real s = 0 := by
    rw [measureReal_def, measure_mono_null hdisj.subset_compl_right hμ, ENNReal.toReal_zero]
  rw [signedIncrement_apply hs, hμs, sub_zero]
  exact measureReal_nonneg

end Signed

/-! ### No universal sign and no stochastic order -/

section NoOrder

variable {μ ν : Measure ℝ}

/-- The usual (first-order) stochastic order on real probability measures: `μ` is stochastically
at most `ν` exactly when `cdf ν ≤ cdf μ` pointwise.  Mathlib carries `ProbabilityTheory.cdf` but
no such relation at revision `8e45b0548034eeda677a64e1e0b07837390835b6`. -/
def StochasticallyLE (μ ν : Measure ℝ) : Prop := ∀ x : ℝ, cdf ν x ≤ cdf μ x

/-- A distribution function vanishes strictly to the left of the support. -/
theorem cdf_eq_zero_of_lt [IsProbabilityMeasure μ] {a b x : ℝ} (hμ : μ.support ⊆ Icc a b)
    (hx : x < a) : cdf μ x = 0 := by
  have : μ (Iic x) = 0 := by
    refine measure_mono_null (fun p hp => ?_) (Measure.measure_compl_support (μ := μ))
    exact fun hmem => absurd (hμ hmem).1 (by simpa using lt_of_le_of_lt hp hx)
  rw [cdf_eq_real, Measure.real, this, ENNReal.toReal_zero]

/-- A distribution function equals `1` strictly to the right of the support. -/
theorem cdf_eq_one_of_lt [IsProbabilityMeasure μ] {a b y : ℝ} (hμ : μ.support ⊆ Icc a b)
    (hy : b < y) : cdf μ y = 1 := by
  have h : μ (Iic y)ᶜ = 0 := by
    rw [compl_Iic]
    refine measure_mono_null (fun p hp => ?_) (Measure.measure_compl_support (μ := μ))
    exact fun hmem => absurd (hμ hmem).2 (by simpa using lt_of_lt_of_le hy (le_of_lt hp))
  have h0 : μ.real (Iic y)ᶜ = 0 := by rw [measureReal_def, h, ENNReal.toReal_zero]
  have hsum := measureReal_add_measureReal_compl (μ := μ) (s := Iic y) measurableSet_Iic
  rw [h0, add_zero] at hsum
  rw [cdf_eq_real, hsum, measureReal_def, measure_univ, ENNReal.toReal_one]

/-- A distribution function is strictly positive to the right of any support point. -/
theorem cdf_pos_of_mem_support [IsProbabilityMeasure ν] {c x : ℝ} (hc : c ∈ ν.support)
    (hx : c < x) : 0 < cdf ν x := by
  have hpos : 0 < ν (Iio x) :=
    (Measure.mem_support_iff_forall c).mp hc _ (Iio_mem_nhds hx)
  rw [cdf_eq_real]
  refine lt_of_lt_of_le ?_ (measureReal_mono Iio_subset_Iic_self)
  exact ENNReal.toReal_pos hpos.ne' (measure_ne_top _ _)

/-- A distribution function is strictly below `1` to the left of any support point. -/
theorem cdf_lt_one_of_mem_support [IsProbabilityMeasure ν] {d y : ℝ} (hd : d ∈ ν.support)
    (hy : y < d) : cdf ν y < 1 := by
  have hpos : 0 < ν (Ioi y) :=
    (Measure.mem_support_iff_forall d).mp hd _ (Ioi_mem_nhds hy)
  have hposr : 0 < ν.real (Ioi y) := ENNReal.toReal_pos hpos.ne' (measure_ne_top _ _)
  have huniv : ν.real univ = 1 := by rw [measureReal_def, measure_univ, ENNReal.toReal_one]
  have hsum := measureReal_add_measureReal_compl (μ := ν) (s := Iic y) measurableSet_Iic
  rw [compl_Iic, huniv] at hsum
  rw [cdf_eq_real]
  linarith

/-- The negative half of `prop:rank-increment`, in the abstract.  Two probability measures whose
supports are intervals nested strictly at both ends have crossing distribution functions: `cdf μ`
is below `cdf ν` in the left gap and above it in the right gap.

Only strict two-sided nesting of the interval supports is used.  No symmetry, self-duality or
absolute continuity enters. -/
theorem cdf_lt_and_lt_cdf_of_support_ssubset [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {a b c d : ℝ} (hμ : μ.support = Icc a b) (hν : ν.support = Icc c d)
    (hca : c < a) (hbd : b < d) :
    (∃ x : ℝ, cdf μ x < cdf ν x) ∧ (∃ y : ℝ, cdf ν y < cdf μ y) := by
  have hνne : ν.support.Nonempty := Measure.nonempty_support (IsProbabilityMeasure.ne_zero ν)
  have hcd : c ≤ d := nonempty_Icc.mp (hν ▸ hνne)
  have hc : c ∈ ν.support := hν ▸ left_mem_Icc.mpr hcd
  have hd : d ∈ ν.support := hν ▸ right_mem_Icc.mpr hcd
  constructor
  · refine ⟨(c + a) / 2, ?_⟩
    rw [cdf_eq_zero_of_lt hμ.le (by linarith)]
    exact cdf_pos_of_mem_support hc (by linarith)
  · refine ⟨(b + d) / 2, ?_⟩
    rw [cdf_eq_one_of_lt hμ.le (by linarith)]
    exact cdf_lt_one_of_mem_support hd (by linarith)

/-- `prop:rank-increment`: no stochastic order holds between two probability measures whose
interval supports are strictly nested at both ends. -/
theorem not_stochasticallyLE_and_not_stochasticallyLE [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {a b c d : ℝ} (hμ : μ.support = Icc a b) (hν : ν.support = Icc c d)
    (hca : c < a) (hbd : b < d) :
    ¬ StochasticallyLE μ ν ∧ ¬ StochasticallyLE ν μ := by
  obtain ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ := cdf_lt_and_lt_cdf_of_support_ssubset hμ hν hca hbd
  exact ⟨fun h => absurd (h x) (not_le.mpr hx), fun h => absurd (h y) (not_le.mpr hy)⟩

/-- `prop:rank-increment`: the signed increment takes both signs, so it has no universal sign.
The two witnesses are the left tails at a point of the left gap and at a point of the right
gap. -/
theorem exists_signedIncrement_pos_and_exists_neg [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {a b c d : ℝ} (hμ : μ.support = Icc a b) (hν : ν.support = Icc c d)
    (hca : c < a) (hbd : b < d) :
    (∃ s : Set ℝ, MeasurableSet s ∧ 0 < signedIncrement μ ν s) ∧
      (∃ t : Set ℝ, MeasurableSet t ∧ signedIncrement μ ν t < 0) := by
  have hνne : ν.support.Nonempty := Measure.nonempty_support (IsProbabilityMeasure.ne_zero ν)
  have hcd : c ≤ d := nonempty_Icc.mp (hν ▸ hνne)
  have hc : c ∈ ν.support := hν ▸ left_mem_Icc.mpr hcd
  have hd : d ∈ ν.support := hν ▸ right_mem_Icc.mpr hcd
  constructor
  · refine ⟨Iic ((c + a) / 2), measurableSet_Iic, ?_⟩
    rw [signedIncrement_apply measurableSet_Iic, ← cdf_eq_real, ← cdf_eq_real,
      cdf_eq_zero_of_lt hμ.le (show (c + a) / 2 < a by linarith), sub_zero]
    exact cdf_pos_of_mem_support hc (by linarith)
  · refine ⟨Iic ((b + d) / 2), measurableSet_Iic, ?_⟩
    rw [signedIncrement_apply measurableSet_Iic, ← cdf_eq_real, ← cdf_eq_real,
      cdf_eq_one_of_lt hμ.le (show b < (b + d) / 2 by linarith), sub_neg]
    exact cdf_lt_one_of_mem_support hd (by linarith)

/-- The support of the uniform measure on a nondegenerate compact interval is that interval. -/
theorem support_cond_Icc {a b : ℝ} (hab : a < b) :
    (volume[|Icc a b] : Measure ℝ).support = Icc a b := by
  have hfin : volume (Icc a b) ≠ ∞ := by simp [Real.volume_Icc]
  have hne : (volume (Icc a b))⁻¹ ≠ 0 := ENNReal.inv_ne_zero.mpr hfin
  have hsm : (volume[|Icc a b] : Measure ℝ).support
      = (volume.restrict (Icc a b) : Measure ℝ).support :=
    Subset.antisymm (Measure.smul_absolutelyContinuous).support_mono
      (Measure.absolutelyContinuous_smul hne).support_mono
  have hupper : (volume.restrict (Icc a b) : Measure ℝ).support ⊆ Icc a b := by
    refine Measure.support_restrict_subset.trans ?_
    rw [isClosed_Icc.closure_eq]
    exact inter_subset_left
  have hlower : Icc a b ⊆ (volume.restrict (Icc a b) : Measure ℝ).support := by
    have h1 : Ioo a b ⊆ (volume.restrict (Icc a b) : Measure ℝ).support := fun x hx =>
      Measure.interior_inter_support ⟨by rwa [interior_Icc], by
        rw [Measure.support_eq_univ]; trivial⟩
    calc Icc a b = closure (Ioo a b) := (closure_Ioo hab.ne).symm
      _ ⊆ _ := closure_minimal h1 Measure.isClosed_support
  rw [hsm]
  exact Subset.antisymm hupper hlower

/-- The hypotheses of `cdf_lt_and_lt_cdf_of_support_ssubset` are simultaneously satisfiable, so
its conclusion is not vacuous: the uniform measures on `[0,1]` and `[-1,2]` are probability
measures whose supports are those intervals, strictly nested at both ends, and neither
stochastic order holds between them. -/
theorem not_stochasticallyLE_nonvacuous :
    ¬ StochasticallyLE (volume[|Icc (0 : ℝ) 1]) (volume[|Icc (-1 : ℝ) 2]) ∧
      ¬ StochasticallyLE (volume[|Icc (-1 : ℝ) 2]) (volume[|Icc (0 : ℝ) 1]) := by
  have h1 : IsProbabilityMeasure (volume[|Icc (0 : ℝ) 1]) :=
    cond_isProbabilityMeasure_of_finite (by simp [Real.volume_Icc]) (by simp [Real.volume_Icc])
  have h2 : IsProbabilityMeasure (volume[|Icc (-1 : ℝ) 2]) :=
    cond_isProbabilityMeasure_of_finite (by norm_num [Real.volume_Icc])
      (by simp [Real.volume_Icc])
  exact not_stochasticallyLE_and_not_stochasticallyLE (support_cond_Icc (by norm_num))
    (support_cond_Icc (by norm_num)) (by norm_num) (by norm_num)

end NoOrder

/-! ### The geometric `q`-model -/

section QInstance

open EdreiClass.QModel

/-- The band endpoints behind `QModel.q_band_ssubset`, exposed rather than left inside its
proof: one step of the rank recursion moves the upper endpoint strictly outward, and the outer
band contains `1/2`. -/
theorem bandUpper_lt_of_isGreatest {a : ℝ} (ha : 0 < a) {S : Set ℝ} (hS : S ⊆ uDomain a)
    {k : ℕ} (hk : 0 < k) {v w : ℝ} (hv : IsGreatest (bigL a (k + 2) '' S) v)
    (hw : IsGreatest (bigL a k '' S) w) :
    bandUpper (Real.exp w) < bandUpper (Real.exp v) ∧ 1 / 2 < bandUpper (Real.exp v) := by
  have hvw : v < w := bigL_max_lt ha hS k hv hw
  obtain ⟨u, huS, hu⟩ := hv.1
  have hvneg : v < 0 := hu ▸ bigL_neg ha (hS huS) (by omega)
  have hv1 : Real.exp v < 1 := by simpa using Real.exp_lt_one_iff.mpr hvneg
  have hev : (0 : ℝ) < Real.exp v := Real.exp_pos v
  have hew : (0 : ℝ) < Real.exp w := Real.exp_pos w
  exact ⟨bandUpper_lt_bandUpper (by linarith) (Real.exp_lt_exp.mpr hvw),
    half_lt_bandUpper (by linarith) hv1⟩

/-- `prop:rank-increment` on the geometric model `D_q` of `thm:q-rank-order`: consecutive odd
ranks carry no stochastic order, and the signed increment takes both signs.  The input is the
strict outward nesting `I_k ⊊ I_{k+2}` of `eq:q-band-order` — the same `p < p'` and `1/2 < p'`
that `QModel.band_ssubset` consumes.  Self-duality of `D_q` is not used. -/
theorem q_no_stochastic_order {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {p p' : ℝ} (hpp' : p < p') (hμ : μ.support = band p) (hν : ν.support = band p') :
    (¬ StochasticallyLE μ ν ∧ ¬ StochasticallyLE ν μ) ∧
      (∃ s : Set ℝ, MeasurableSet s ∧ 0 < signedIncrement μ ν s) ∧
      (∃ t : Set ℝ, MeasurableSet t ∧ signedIncrement μ ν t < 0) :=
  ⟨not_stochasticallyLE_and_not_stochasticallyLE hμ hν (by linarith) hpp',
    exists_signedIncrement_pos_and_exists_neg hμ hν (by linarith) hpp'⟩

/-- The band ordering `q_no_stochastic_order` consumes is not an assumption about the model: one
step of the rank recursion produces it, on the parameter value `u = 0` that
`QModel.q_band_ssubset_nonvacuous` uses. -/
theorem q_no_stochastic_order_nonvacuous {μ ν : Measure ℝ} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {a : ℝ} (ha : 0 < a) {k : ℕ} (hk : 0 < k)
    (hμ : μ.support = band (bandUpper (Real.exp (bigL a k 0))))
    (hν : ν.support = band (bandUpper (Real.exp (bigL a (k + 2) 0)))) :
    (¬ StochasticallyLE μ ν ∧ ¬ StochasticallyLE ν μ) ∧
      (∃ s : Set ℝ, MeasurableSet s ∧ 0 < signedIncrement μ ν s) ∧
      (∃ t : Set ℝ, MeasurableSet t ∧ signedIncrement μ ν t < 0) := by
  have hmem : (0 : ℝ) ∈ uDomain a := ⟨by linarith, by linarith⟩
  have hlt := bandUpper_lt_of_isGreatest ha (S := {0}) (Set.singleton_subset_iff.mpr hmem) hk
    (by rw [Set.image_singleton]; exact isGreatest_singleton)
    (by rw [Set.image_singleton]; exact isGreatest_singleton)
  exact q_no_stochastic_order hlt.1 hμ hν

end QInstance

end EdreiClass.Increment
