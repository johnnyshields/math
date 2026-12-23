import Shields.Analysis.Complex.LogPotential
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Measure.Support
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Normed.Field.Lemmas
import Shields.MeasureTheory.Measure.Empirical

/-!
[COPIED] from edrei-spectral-classification/lean/EdreiClass/Potential.lean

# Exterior potentials, empirical zero measures, and the reflection `p ↦ 1 - p`

Formalizes `shields-2026-zero-reconstruction-edrei.tex`, §2.2 «Inverse branches and the exterior
potential» (`subsec:setup-inverse`, `eq:ak`, `eq:Uk`), §2.3 (`thm:riesz`, `eq:weak-exterior`,
`eq:potential-identity`, `eq:support-switching`), §3.5 «Reflection duality and mixed moments»
(`subsec:scalar-weak`, `lem:reflection-duality`, `eq:mu-reflection`) and §4.3 (`cor:tau-duality`).

The empirical zero measures of the paper live on the real line and the exterior potential is
evaluated at complex points, so a measure here is a `Measure ℝ` and a potential is a function
`ℂ → ℝ`.

What is proved:

* The reflection `p ↦ 1 - p` of `eq:mu-reflection` is a continuous involution, and pushing a
  measure forward along it twice is the identity (`map_reflect_map_reflect`).
* Normalized counting measures of a finite root family are permutation-invariant
  (`empirical_comp_perm`) and transform under a root reflection exactly as `eq:Pnk-reflection`
  requires (`empirical_eq_map_reflect`).  This is the finite-`n` half of `eq:mu-reflection`.
* Weak convergence commutes with the reflection pushforward (`tendsto_map_reflect`), so the two
  finite-`n` facts plus weak convergence of both families give `eq:mu-reflection` itself
  (`measure_duality_of_tendsto`) — the last sentence of the proof of `lem:reflection-duality`,
  "the correspondence passes to the weak limit".  `EdreiRecon.WeakLimit` discharges the weak
  convergence from the power sums, so this is not conditional in the tree as a whole.
* The logarithmic potential of a pushforward is the potential at the reflected point
  (`logPotential_map_reflect`), which is the potential-side form of `eq:mu-reflection`; combined
  with `eq:potential-identity` this yields `potential_duality`, the limiting form of
  `eq:Tk-reflection`; `EdreiRecon.PotentialTheory.potential_duality_exterior` discharges that
  hypothesis off `[0,1]` rather than carrying it.
* The normalization of `eq:Uk`: the exterior potential differs from `log ‖z‖` by a quantity
  tending to zero at infinity (`tendsto_potential_sub_log_norm_cobounded`), given only `eq:ak`.
* The finite-`n` instance of `eq:potential-identity`: for a monic product over a finite root
  family, `(1/m) log ‖Q z‖` is exactly the logarithmic potential of the empirical measure
  (`logPotential_empirical`).
* The containment half of `eq:support-switching`: an empirical measure of roots in a closed set
  is supported there (`support_empirical_subset`), and so is any weak limit
  (`support_subset_of_tendsto`).
* The measure consequence of `cor:tau-duality`: a reflection-invariant measure assigns equal mass
  to reflected sets and, when it has a first moment, has mean `1/2`
  (`integral_id_eq_half_of_map_reflect`).  This is the symmetry of `μ_f` about `1/2`.

What is NOT proved here is `thm:riesz` itself, which the paper quotes from the companion
classification paper rather than proving.  Its two potential-theoretic inputs are recorded in the
structure `Missing` below: the `L¹_loc` convergence of the normalized logarithms to the exterior
potential `eq:Uk`, and the identification of the distributional Laplacian of an `L¹_loc` limit of
subharmonic functions with the weak limit of the Laplacians, which is what turns that convergence
into `eq:weak-exterior`.  They are hypotheses, not a `sorry`, and `missing_nonvacuous` checks that
the bundle is satisfiable.

Both fields are **discharged** in `EdreiRecon.PotentialTheory`, for the objects `thm:riesz`
applies them to, from convergence of the normalized power sums alone
(`missing_of_tendsto_powerSum`).  Neither step needs the general theory it is usually stated
with: monicity makes the approximant equal to the potential of the empirical measure
(`logPotential_empirical`), so `l1_loc` is the `L¹` continuity of the logarithmic kernel, and
every zero lies in `[0,1]`, so `laplacian` is Hausdorff moment convergence and needs no
distributional Laplacian.  `eq:potential-identity` is proved there as well: pointwise on the
exterior of `[0,1]` (`tendsto_approx_logPotential`), and almost everywhere on all of `ℂ`
including the segment (`eq_logPotential_ae_of_l1`), which is the sense `eq:Uk` supplies.

`EdreiRecon.WeakLimit` supplies a direct route to `eq:weak-exterior` as well, available because
every zero lies in `[0,1]`, which needs neither field of `Missing`.

Sorry-free.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

namespace EdreiRecon

export Shields (empirical empirical_apply empirical_comp_perm empirical_compl_eq_zero
  integral_empirical isProbabilityMeasure_empirical logPotential_empirical map_empirical
  measure_eq_one_of_tendsto support_empirical_subset support_empirical_subset_Icc
  support_subset_of_tendsto)

/-! ## The reflection `p ↦ 1 - p` -/

/-- The reflection `p ↦ 1 - p` of `eq:mu-reflection`.  On finite spectra it is the zero
correspondence of `lem:reflection-duality` and `eq:Pnk-reflection`. -/
def reflect (p : ℝ) : ℝ := 1 - p

@[simp] theorem reflect_apply (p : ℝ) : reflect p = 1 - p := rfl

theorem reflect_involutive : Function.Involutive reflect := fun p => by simp [reflect]

@[simp] theorem reflect_comp_reflect : reflect ∘ reflect = id :=
  reflect_involutive.comp_self

theorem continuous_reflect : Continuous reflect := continuous_const.sub continuous_id

theorem measurable_reflect : Measurable reflect := continuous_reflect.measurable

/-- Pushing forward twice along the reflection recovers the measure.  This holds for every
measure, finite or not. -/
theorem map_reflect_map_reflect (μ : Measure ℝ) :
    (μ.map reflect).map reflect = μ := by
  rw [Measure.map_map measurable_reflect measurable_reflect, reflect_comp_reflect,
    Measure.map_id]

/-- The preimage of a closed interval under the reflection is the reflected interval.  Used to
turn reflection invariance into symmetry about `1/2`. -/
theorem reflect_preimage_Icc (a b : ℝ) :
    reflect ⁻¹' Set.Icc a b = Set.Icc (1 - b) (1 - a) := by
  ext p
  simp only [Set.mem_preimage, reflect_apply, Set.mem_Icc]
  constructor
  · rintro ⟨h₁, h₂⟩; exact ⟨by linarith, by linarith⟩
  · rintro ⟨h₁, h₂⟩; exact ⟨by linarith, by linarith⟩

/-! ## Empirical zero measures -/

theorem empirical_eq_map_reflect {m : ℕ} {ρ ρ' : Fin m → ℝ} (σ : Equiv.Perm (Fin m))
    (h : ∀ j, ρ' j = 1 - ρ (σ j)) :
    empirical ρ' = (empirical ρ).map reflect := by
  rw [map_empirical _ measurable_reflect]
  have hρ' : ρ' = (reflect ∘ ρ) ∘ σ := by
    funext j; simpa [reflect, Function.comp] using h j
  rw [hρ']
  exact empirical_comp_perm (reflect ∘ ρ) σ

/-! ## Weak convergence and the reflection pushforward -/

/-- Weak convergence of probability measures commutes with the reflection pushforward.  A
direct instance of `MeasureTheory.ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous`. -/
theorem tendsto_map_reflect {ι : Type*} {L : Filter ι} (μs : ι → ProbabilityMeasure ℝ)
    (μ : ProbabilityMeasure ℝ) (hlim : Tendsto μs L (𝓝 μ)) :
    Tendsto (fun i => (μs i).map reflect) L
      (𝓝 (μ.map reflect)) :=
  ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous μs μ hlim continuous_reflect

/-- `eq:mu-reflection`.  Given the finite-`n` zero correspondence of `lem:reflection-duality` and
weak convergence of both families, the weak limits are related by the reflection pushforward:
"the correspondence passes to the weak limit of Theorem `thm:power-sums`".  The weak convergence
is a hypothesis here; `EdreiRecon.WeakLimit.tendsto_empirical_of_tendsto_powerSum` supplies it
from the power sums, and `reflection_duality_of_tendsto_powerSum` there combines the two. -/
theorem measure_duality_of_tendsto {ι : Type*} {L : Filter ι} [L.NeBot]
    {μs νs : ι → ProbabilityMeasure ℝ} {μ ν : ProbabilityMeasure ℝ}
    (hstep : ∀ i, (μs i : Measure ℝ) = (νs i : Measure ℝ).map reflect)
    (hμ : Tendsto μs L (𝓝 μ)) (hν : Tendsto νs L (𝓝 ν)) :
    (μ : Measure ℝ) = (ν : Measure ℝ).map reflect := by
  have hmap := tendsto_map_reflect νs ν hν
  have hcoe : ∀ i, (νs i).map reflect = μs i := by
    intro i
    apply ProbabilityMeasure.toMeasure_injective
    rw [ProbabilityMeasure.toMeasure_map, hstep i]
  simp only [hcoe] at hmap
  have := tendsto_nhds_unique hμ hmap
  rw [this, ProbabilityMeasure.toMeasure_map]

/-! ## The logarithmic potential

`logPotential μ z = ∫ log ‖z - p‖ dμ(p)` is the right-hand side of `eq:potential-identity`.
It and its `L¹` theory live in `Shields.Analysis.Complex.LogPotential`, shared across the
papers in this repository; what follows re-exports the definition so that every reference
here resolves as before. -/

export Shields (logPotential measurable_logPotentialKernel)

/-- The potential-side form of `eq:mu-reflection`: the logarithmic potential of a reflected
measure is the potential of the original at the reflected point.  Unconditional — no
integrability hypothesis is needed, because `MeasureTheory.integral_map` compares the two sides
of a change of variables even where neither is integrable. -/
theorem logPotential_map_reflect (μ : Measure ℝ) (z : ℂ) :
    logPotential (μ.map reflect) z = logPotential μ (1 - z) := by
  rw [logPotential, integral_map measurable_reflect.aemeasurable
    (measurable_logPotentialKernel z).aestronglyMeasurable]
  refine integral_congr_ae (.of_forall fun p => ?_)
  simp only [reflect_apply, Complex.ofReal_sub, Complex.ofReal_one]
  congr 1
  rw [show z - (1 - (p : ℂ)) = -(1 - z - (p : ℂ)) by ring, norm_neg]

/-- The limiting form of `eq:Tk-reflection`.  Given `eq:mu-reflection` and
`eq:potential-identity` for both symbols, the exterior potentials `eq:Uk` are reflections of each
other. -/
theorem potential_duality {μ ν : Measure ℝ} {U V : ℂ → ℝ}
    (hmeas : μ = ν.map reflect)
    (hU : ∀ z, U z = logPotential μ z) (hV : ∀ z, V z = logPotential ν z) (z : ℂ) :
    U z = V (1 - z) := by
  rw [hU, hV, hmeas, logPotential_map_reflect]

/-! ## Support -/

/-! ## The normalization of `eq:Uk` -/

/-- The normalization asserted after `eq:Uk`.  Given only `eq:ak` — that `𝔛_k(w)/w` has a
nonzero limit `a_k` as `w → 0` — the exterior potential `-log ‖𝔛_k(1/z)/a_k‖` differs from
`log ‖z‖` by a quantity tending to zero as `z → ∞`. -/
theorem tendsto_potential_sub_log_norm_cobounded {g : ℂ → ℂ} {a : ℂ} (ha : a ≠ 0)
    (hg : Tendsto (fun w => g w / w) (𝓝[≠] (0 : ℂ)) (𝓝 a)) :
    Tendsto (fun z : ℂ => (-Real.log ‖g z⁻¹ / a‖) - Real.log ‖z‖)
      (Bornology.cobounded ℂ) (𝓝 0) := by
  have hinv : Tendsto (fun z : ℂ => z⁻¹) (Bornology.cobounded ℂ) (𝓝[≠] (0 : ℂ)) :=
    Filter.tendsto_inv₀_cobounded'
  have hcomp : Tendsto (fun z : ℂ => g z⁻¹ / z⁻¹) (Bornology.cobounded ℂ) (𝓝 a) := hg.comp hinv
  -- The comparison quantity tends to `log ‖a‖`.
  have hlog : Tendsto (fun z : ℂ => Real.log ‖g z⁻¹ / z⁻¹‖) (Bornology.cobounded ℂ)
      (𝓝 (Real.log ‖a‖)) :=
    ((Real.continuousAt_log (norm_ne_zero_iff.mpr ha)).tendsto).comp hcomp.norm
  -- Eventually the two expressions agree.
  have hw : ∀ᶠ z : ℂ in Bornology.cobounded ℂ, z⁻¹ ≠ 0 :=
    hinv (self_mem_nhdsWithin (a := (0 : ℂ)) (s := {0}ᶜ))
  have hgw : ∀ᶠ z : ℂ in Bornology.cobounded ℂ, g z⁻¹ ≠ 0 := by
    filter_upwards [hcomp.eventually (eventually_ne_nhds ha)] with z hz
    exact (div_ne_zero_iff.mp hz).1
  have heq : ∀ᶠ z : ℂ in Bornology.cobounded ℂ,
      Real.log ‖a‖ - Real.log ‖g z⁻¹ / z⁻¹‖ = (-Real.log ‖g z⁻¹ / a‖) - Real.log ‖z‖ := by
    filter_upwards [hw, hgw] with z hz hgz
    rw [norm_div, norm_div, Real.log_div (norm_ne_zero_iff.mpr hgz) (norm_ne_zero_iff.mpr ha),
      Real.log_div (norm_ne_zero_iff.mpr hgz) (norm_ne_zero_iff.mpr hz),
      show ‖z‖ = ‖z⁻¹‖⁻¹ by rw [norm_inv, inv_inv], Real.log_inv]
    ring
  have : Tendsto (fun z : ℂ => Real.log ‖a‖ - Real.log ‖g z⁻¹ / z⁻¹‖) (Bornology.cobounded ℂ)
      (𝓝 (Real.log ‖a‖ - Real.log ‖a‖)) := tendsto_const_nhds.sub hlog
  rw [sub_self] at this
  exact this.congr' heq

/-! ## Self-dual symbols -/

/-- The measure consequence of `cor:tau-duality`: for a self-dual symbol the limiting zero
measure is invariant under the reflection. -/
theorem map_reflect_eq_self {μ ν : Measure ℝ} (hdual : μ = ν.map reflect) (hself : μ = ν) :
    μ.map reflect = μ := by
  rw [hself, ← hdual, hself]

/-- A reflection-invariant measure assigns equal mass to a set and its reflection.  With
`reflect_preimage_Icc` this is the symmetry about `1/2` of `cor:tau-duality`. -/
theorem measure_preimage_reflect {μ : Measure ℝ} (h : μ.map reflect = μ) {s : Set ℝ}
    (hs : MeasurableSet s) : μ (reflect ⁻¹' s) = μ s := by
  conv_rhs => rw [← h]
  rw [Measure.map_apply measurable_reflect hs]

/-- Symmetry about `1/2` of a reflection-invariant measure, stated on intervals. -/
theorem measure_Icc_reflect {μ : Measure ℝ} (h : μ.map reflect = μ) (a b : ℝ) :
    μ (Set.Icc (1 - b) (1 - a)) = μ (Set.Icc a b) := by
  rw [← reflect_preimage_Icc, measure_preimage_reflect h measurableSet_Icc]

/-- A reflection-invariant probability measure with a first moment has mean `1/2`: the first
moment `m_1` of a `μ_f` symmetric about `1/2` in the sense of `cor:tau-duality`. -/
theorem integral_id_eq_half_of_map_reflect {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h : μ.map reflect = μ) (hint : Integrable (fun p : ℝ => p) μ) :
    ∫ p, p ∂μ = 1 / 2 := by
  have key : ∫ p, p ∂μ = ∫ p, ((1 : ℝ) - p) ∂μ := by
    conv_lhs => rw [← h]
    rw [integral_map (φ := reflect) measurable_reflect.aemeasurable
      (f := fun p : ℝ => p) aestronglyMeasurable_id]
    rfl
  rw [integral_sub (integrable_const (1 : ℝ)) hint] at key
  simp only [integral_const, smul_eq_mul, mul_one, probReal_univ] at key
  linarith

/-! ## What the potential-theoretic route to `thm:riesz` still needs -/

section Riesz

/-- The two sub-statements the potential-theoretic proof of `thm:riesz` needs beyond everything
proved above, recorded as a proposition-valued bundle rather than as a `sorry`, so that nothing
downstream can consume them by accident.  Nothing here is proved; this is a statement of what is
missing.  The paper quotes `thm:riesz` from the companion classification paper rather than
proving it, so this bundle is what a formalization of that proof would have to supply.

`l1_loc` is the analytic input: after monic normalization, the normalized logarithms converge to
the exterior potential `eq:Uk` in `L¹_loc`.  `laplacian` is the potential-theoretic step that
turns that convergence into `eq:weak-exterior`, by identifying the distributional Laplacian of an
`L¹_loc` limit with the limit of the distributional Laplacians.  It is stated as an implication
with `l1_loc`'s conclusion as its hypothesis, so that no field of this structure is the
conclusion `thm:riesz` is after.

Neither is available in Mathlib at revision `8e45b0548034eeda677a64e1e0b07837390835b6`:
there is no development of subharmonic functions, no logarithmic potential, and no
distributional Laplacian.  Searching by statement shape over `Mathlib/Analysis` and
`Mathlib/MeasureTheory` returns nothing for either, and no open pull request supplies them.

`EdreiRecon.WeakLimit` reaches `eq:weak-exterior` without either field, from the power sums of
the zeros and their confinement to `[0,1]`. -/
structure Missing (u : ℕ → ℂ → ℝ) (U : ℂ → ℝ) (μs : ℕ → ProbabilityMeasure ℝ)
    (μ : ProbabilityMeasure ℝ) : Prop where
  /-- The normalized logarithms converge to the exterior potential in `L¹_loc(ℂ)`.  Stated as
  convergence of the integrals over every compact set, which is what the distributional argument
  consumes. -/
  l1_loc : ∀ K : Set ℂ, IsCompact K →
    Tendsto (fun n => ∫ z in K, |u n z - U z| ∂(volume : Measure ℂ)) atTop (𝓝 0)
  /-- The identification of the distributional Laplacian: `L¹_loc` convergence of the `u n`
  carries the weak convergence of their Riesz measures to the Riesz measure of the limit. -/
  laplacian : (∀ K : Set ℂ, IsCompact K →
      Tendsto (fun n => ∫ z in K, |u n z - U z| ∂(volume : Measure ℂ)) atTop (𝓝 0)) →
    Tendsto μs atTop (𝓝 μ)

/-- `eq:weak-exterior` from the two missing inputs, by modus ponens.  This proves nothing new;
it records exactly which two statements the potential-theoretic route rests on. -/
theorem tendsto_of_missing {u : ℕ → ℂ → ℝ} {U : ℂ → ℝ} {μs : ℕ → ProbabilityMeasure ℝ}
    {μ : ProbabilityMeasure ℝ} (h : Missing u U μs μ) :
    Tendsto μs atTop (𝓝 μ) := h.laplacian h.l1_loc

/-- `Missing` is satisfiable, so it is not a disguised contradiction that would discharge
everything downstream: the constant families satisfy both fields. -/
theorem missing_nonvacuous (U : ℂ → ℝ) (μ : ProbabilityMeasure ℝ) :
    Missing (fun _ => U) U (fun _ => μ) μ :=
  { l1_loc := fun K _ => by simp
    laplacian := fun _ => tendsto_const_nhds }

end Riesz

end EdreiRecon
