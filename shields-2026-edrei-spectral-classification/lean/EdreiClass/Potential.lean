import Shields.Analysis.Complex.LogPotential
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Measure.Support
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Normed.Field.Lemmas
import Shields.MeasureTheory.Measure.Empirical

/-!
# Exterior potentials, empirical zero measures, and the duality reflection

Formalizes `shields-2026-edrei-spectral-classification.tex`, §8 «Exterior inverse-root
envelopes and Riesz measures» (`sec:riesz`, `def:Uk`, `thm:riesz`) and §4 (`thm:X-duality`,
`eq:measure-duality`).

The rank-`k` empirical zero measures of the paper live on the real line, and the exterior
potential is evaluated at complex points, so a measure here is a `Measure ℝ` and a potential
is a function `ℂ → ℝ`.

What is proved:

* The duality reflection `p ↦ 1 - p` is a continuous involution, and pushing a measure
  forward along it twice is the identity (`map_reflect_map_reflect`).
* Normalized counting measures of a finite root family are permutation-invariant
  (`empirical_comp_perm`) and transform under a root reflection exactly as `cor:zero-reflection`
  requires (`empirical_eq_map_reflect`).  This is the finite-`n` half of `eq:measure-duality`.
* Weak convergence commutes with the reflection pushforward
  (`tendsto_map_reflect`), so the two finite-`n` facts plus weak convergence of both families
  give the measure half of `eq:measure-duality` (`measure_duality_of_tendsto`), with the weak
  convergence appearing as a hypothesis.
* The logarithmic potential of a pushforward is the potential at the reflected point
  (`logPotential_map_reflect`), which is the potential half of `eq:measure-duality`; combined
  with `eq:potential-identity` as a hypothesis this yields `potential_duality`.
* The normalization of `def:Uk`: the exterior potential differs from `log ‖z‖` by a quantity
  tending to zero at infinity (`tendsto_potential_sub_log_norm_cobounded`), given only
  `eq:ak`.
* The finite-`n` instance of `eq:potential-identity`: for a monic product over a finite root
  family, `(1/m) log ‖Q z‖` is exactly the logarithmic potential of the empirical measure
  (`logPotential_empirical`).
* The containment half of `eq:support-switching`: an empirical measure of roots in a closed set
  is supported there (`support_empirical_subset`), and so is any weak limit
  (`support_subset_of_tendsto`).
* The measure consequence of `cor:self-dual`: a reflection-invariant measure assigns equal mass
  to reflected sets and, when it has a first moment, has mean `1/2`
  (`integral_id_eq_half_of_map_reflect`).

What is NOT proved is `thm:riesz` itself.  Its two missing inputs are recorded in the
structure `Missing` below: the `L¹_loc` convergence of the normalized logarithms `u_{n,k}` to
the exterior potential (the paper's `prop:app-L1`), and the identification of the
distributional Laplacian of an `L¹_loc` limit of subharmonic functions with the weak limit of
the Laplacians.  Mathlib carries neither subharmonic functions nor logarithmic potentials at
revision `8e45b0548034eeda677a64e1e0b07837390835b6`.  They are hypotheses, not a `sorry`, and
`missing_nonvacuous` checks that the bundle is satisfiable.

Sorry-free.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

namespace EdreiClass

export Shields (empirical empirical_apply empirical_comp_perm empirical_compl_eq_zero
  integral_empirical isProbabilityMeasure_empirical logPotential_empirical map_empirical
  measure_eq_one_of_tendsto support_empirical_subset support_empirical_subset_Icc
  support_subset_of_tendsto)

/-! ## The duality reflection -/

/-- The reflection `p ↦ 1 - p` of `eq:measure-duality`.  On finite spectra it is the map of
`cor:zero-reflection`. -/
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

/-- The measure half of `eq:measure-duality`.  Given the finite-`n` reflection of
`cor:zero-reflection` and weak convergence of both families, the weak limits are related by the
reflection pushforward.  Weak convergence is a hypothesis: it is what `thm:riesz` supplies and
what is not proved here. -/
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
here resolves as before.  Its kernel-measurability lemma is `measurable_logPotentialKernel`
there. -/

export Shields (logPotential measurable_logPotentialKernel)

/-- The potential half of `eq:measure-duality`: the logarithmic potential of a reflected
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

/-- `eq:measure-duality`, second identity.  Given the measure identity and
`eq:potential-identity` for both symbols, the exterior potentials are reflections of each
other. -/
theorem potential_duality {μ ν : Measure ℝ} {U V : ℂ → ℝ}
    (hmeas : μ = ν.map reflect)
    (hU : ∀ z, U z = logPotential μ z) (hV : ∀ z, V z = logPotential ν z) (z : ℂ) :
    U z = V (1 - z) := by
  rw [hU, hV, hmeas, logPotential_map_reflect]

/-! ## Support -/

/-! ## The normalization of `def:Uk` -/

/-- The normalization asserted after `eq:Uk`.  Given only `eq:ak` — that `X_k(w)/w` has a
nonzero limit `a` as `w → 0` — the exterior potential `-log ‖X_k(1/z)/a‖` differs from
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

/-- The measure consequence of `cor:self-dual`: for a self-dual symbol the exterior Riesz
measure is invariant under the reflection. -/
theorem map_reflect_eq_self {μ ν : Measure ℝ} (hdual : μ = ν.map reflect) (hself : μ = ν) :
    μ.map reflect = μ := by
  rw [hself, ← hdual, hself]

/-- A reflection-invariant measure assigns equal mass to a set and its reflection.  With
`reflect_preimage_Icc` this is the symmetry about `1/2` of `cor:self-dual`. -/
theorem measure_preimage_reflect {μ : Measure ℝ} (h : μ.map reflect = μ) {s : Set ℝ}
    (hs : MeasurableSet s) : μ (reflect ⁻¹' s) = μ s := by
  conv_rhs => rw [← h]
  rw [Measure.map_apply measurable_reflect hs]

/-- Symmetry about `1/2` of a reflection-invariant measure, stated on intervals. -/
theorem measure_Icc_reflect {μ : Measure ℝ} (h : μ.map reflect = μ) (a b : ℝ) :
    μ (Set.Icc (1 - b) (1 - a)) = μ (Set.Icc a b) := by
  rw [← reflect_preimage_Icc, measure_preimage_reflect h measurableSet_Icc]

/-- A reflection-invariant probability measure with a first moment has mean `1/2`. -/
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

/-! ## What `thm:riesz` still needs -/

section Riesz

/-- The two sub-statements `thm:riesz` needs beyond everything proved above, recorded as a
proposition-valued bundle rather than as a `sorry`, so that nothing downstream can consume
them by accident.  Nothing here is proved; this is a statement of what is missing.

`l1_loc` is the paper's `prop:app-L1`: after monic normalization, the normalized logarithms
converge to the exterior potential in `L¹_loc`.  `laplacian` is the potential-theoretic step
that turns that convergence into the weak convergence `eq:weak-exterior`, by identifying the
distributional Laplacian of an `L¹_loc` limit with the limit of the distributional Laplacians.
It is stated as an implication with `l1_loc`'s conclusion as its hypothesis, so that no field
of this structure is the conclusion `thm:riesz` is after.

Mathlib has no subharmonic functions, no logarithmic potential and no distributional Laplacian
by those names, at revision `8e45b0548034eeda677a64e1e0b07837390835b6`, and no open pull request
supplies them.  **That absence turned out not to matter**, and the earlier text here — which
read it as making this bundle unreachable — was wrong.  Neither field needs subharmonic-function
theory: monicity makes the paper's `u_{n,k}` the logarithmic potential of `μ_{n,k}` identically,
so `l1_loc` is `LogKernel`'s conclusion, and `laplacian`'s conclusion is what `WeakLimit` already
reaches by Hausdorff moments.  `PotentialTheory.missing_logPotential_of_tendsto_powerSum` proves
the whole bundle from power-sum convergence alone, for the objects `thm:riesz` applies it to.
`missing_nonvacuous` below understates that by a wide margin; it is kept as the cheapest
satisfiability witness. -/
structure Missing (u : ℕ → ℂ → ℝ) (U : ℂ → ℝ) (μs : ℕ → ProbabilityMeasure ℝ)
    (μ : ProbabilityMeasure ℝ) : Prop where
  /-- `prop:app-L1`: the normalized logarithms converge to the exterior potential in
  `L¹_loc(ℂ)`.  Stated as convergence of the integrals over every compact set, which is what
  the distributional argument consumes. -/
  l1_loc : ∀ K : Set ℂ, IsCompact K →
    Tendsto (fun n => ∫ z in K, |u n z - U z| ∂(volume : Measure ℂ)) atTop (𝓝 0)
  /-- The identification of the distributional Laplacian: `L¹_loc` convergence of the `u n`
  carries the weak convergence of their Riesz measures to the Riesz measure of the limit. -/
  laplacian : (∀ K : Set ℂ, IsCompact K →
      Tendsto (fun n => ∫ z in K, |u n z - U z| ∂(volume : Measure ℂ)) atTop (𝓝 0)) →
    Tendsto μs atTop (𝓝 μ)

/-- `eq:weak-exterior` from the two missing inputs, by modus ponens.  This proves nothing new;
it records exactly which two statements the weak convergence rests on. -/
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

end EdreiClass
