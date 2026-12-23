/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
-/
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.Integral.Lebesgue.Sub
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.Probability.Kernel.Basic

/-!
# No affine transform of the scalar measure

Formalizes `shields-2026-zero-reconstruction-edrei.tex`, §5.7 «Duality and intrinsic
nonlinearity» (`subsec:riesz-nonlinear`, `prop:no-Markov`), in the strength the proposition
is stated: no **affine** map on the Borel probability measures agrees with `𝒯_k`, the
universal pushforward and the fixed Markov kernel being special cases.

`NoMarkov` proves the two special cases directly and from a weaker overlap hypothesis
(`¬ μ₁ ⟂ₘ μ₂`).  The affine statement genuinely needs more, and this module supplies it.

*The extension to the cone.*  `coneExtend T ν := ν(univ) • T (ν(univ)⁻¹ • ν)`, and `0` at the
zero measure.  `coneExtend_add` is the one substantial step: on the finite measures the
extension is additive, because a convex combination of the two normalizations is the
normalization of the sum, and that is exactly what affineness converts.  Additivity gives
monotonicity (`coneExtend_le_of_add_eq`) without any order hypothesis on `T`, positive
homogeneity is immediate from the formula (`coneExtend_smul`), and mass preservation
(`coneExtend_apply_univ`) is `T` carrying probability measures to probability measures.

*The truncation.*  With `μ₂ = h μ₁` the paper's `ν_M = min{h, M} μ₁` and its two complements
`M μ₁ - ν_M` and `μ₂ - ν_M` are all `withDensity` measures of `μ₁`, so no signed measure
enters: truncated subtraction in `ℝ≥0∞` supplies both complements, and `add_tsub_cancel_of_le`
supplies the two decompositions `ν_M + (M - min{h,M})μ₁ = M μ₁` and `ν_M + (h - min{h,M})μ₁ = μ₂`.

*The contradiction.*  `not_exists_affine_of_absolutelyContinuous`: from `T μ₁ = δ q₁`,
`T μ₂ = δ q₂` with `q₁ ≠ q₂` and `μ₂ ≪ μ₁`, the first decomposition forces `coneExtend T ν_M`
to give no mass to `S = {q₁}ᶜ`, the second bounds `T μ₂ (S)` by the mass
`∫ (h - min{h,M}) dμ₁` of the tail, and `lintegral_iInf` sends that to `0` along `M = n + 1`.
Then `δ q₂ (S) = 1` is `0`.

*The two special cases.*  `isAffineOnProb_bind` and `isAffineOnProb_map` are the affineness of
`μ ↦ μ.bind κ` and of `μ ↦ μ.map φ`; `no_affine_transform` assembles the proposition with all
three clauses.  For the two special cases alone `NoMarkov.no_universal_kernel_or_pushforward`
remains the sharper statement, its hypothesis being non-singularity rather than absolute
continuity.

Sorry-free.
-/

namespace EdreiRecon

open MeasureTheory ProbabilityTheory
open scoped ENNReal

/-! ### Affine maps on the probability measures -/

/-- **A map is affine on the Borel probability measures** when it respects convex
combinations of them.  The coefficient is taken in `ℝ≥0∞`, where `1 - θ` for `θ ≤ 1` is the
exact complement and no coercion is needed to scale a measure. -/
def IsAffineOnProb {α : Type*} [MeasurableSpace α] (T : Measure α → Measure α) : Prop :=
  ∀ μ ν : Measure α, IsProbabilityMeasure μ → IsProbabilityMeasure ν →
    ∀ θ : ℝ≥0∞, θ ≤ 1 → T (θ • μ + (1 - θ) • ν) = θ • T μ + (1 - θ) • T ν

/-- **A map takes probability measures to probability measures.**  This is what makes the
extension mass-preserving, and it is the codomain half of the paper's hypothesis that `T`
maps the Borel probability measures of `[0,1]` to themselves. -/
def MapsProbToProb {α : Type*} [MeasurableSpace α] (T : Measure α → Measure α) : Prop :=
  ∀ μ : Measure α, IsProbabilityMeasure μ → IsProbabilityMeasure (T μ)

variable {α : Type*} [MeasurableSpace α]

/-! ### The extension to the cone of finite positive measures -/

/-- **The paper's extension of `T` to the nonzero finite positive measures**,
`Tν := ν([0,1]) · T(ν/ν([0,1]))`, with `T0 = 0`. -/
noncomputable def coneExtend (T : Measure α → Measure α) (ν : Measure α) : Measure α :=
  if ν Set.univ = 0 then 0 else ν Set.univ • T ((ν Set.univ)⁻¹ • ν)

@[simp] theorem coneExtend_of_univ_eq_zero (T : Measure α → Measure α) {ν : Measure α}
    (h : ν Set.univ = 0) : coneExtend T ν = 0 := by
  simp [coneExtend, h]

theorem coneExtend_of_univ_ne_zero (T : Measure α → Measure α) {ν : Measure α}
    (h : ν Set.univ ≠ 0) :
    coneExtend T ν = ν Set.univ • T ((ν Set.univ)⁻¹ • ν) := by
  simp [coneExtend, h]

/-- The normalization of a nonzero finite measure is a probability measure. -/
theorem isProbabilityMeasure_inv_smul {ν : Measure α} (h0 : ν Set.univ ≠ 0)
    (htop : ν Set.univ ≠ ∞) : IsProbabilityMeasure ((ν Set.univ)⁻¹ • ν) :=
  ⟨by rw [Measure.smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel h0 htop]⟩

/-- On the probability measures the extension is `T` itself. -/
theorem coneExtend_eq (T : Measure α → Measure α) (ν : Measure α) [IsProbabilityMeasure ν] :
    coneExtend T ν = T ν := by
  rw [coneExtend_of_univ_ne_zero T (by simp [measure_univ])]
  simp [measure_univ]

/-- **The extension is positively homogeneous**, directly from the formula. -/
theorem coneExtend_smul (T : Measure α → Measure α) {c : ℝ≥0∞} (hc : c ≠ 0) (hc' : c ≠ ∞)
    (ν : Measure α) : coneExtend T (c • ν) = c • coneExtend T ν := by
  by_cases h : ν Set.univ = 0
  · rw [coneExtend_of_univ_eq_zero T h, coneExtend_of_univ_eq_zero T (by simp [h]), smul_zero]
  · have hcv : (c • ν) Set.univ = c * ν Set.univ := by rw [Measure.smul_apply, smul_eq_mul]
    have hne : (c • ν) Set.univ ≠ 0 := by
      rw [hcv]; exact mul_ne_zero hc h
    rw [coneExtend_of_univ_ne_zero T hne, coneExtend_of_univ_ne_zero T h, hcv]
    have hnorm : (c * ν Set.univ)⁻¹ • (c • ν) = (ν Set.univ)⁻¹ • ν := by
      rw [smul_smul, ENNReal.mul_inv (Or.inl hc) (Or.inl hc'), mul_comm (c⁻¹) _,
        mul_assoc, ENNReal.inv_mul_cancel hc hc', mul_one]
    rw [hnorm, smul_smul]

/-- **The extension preserves mass on the cone.** -/
theorem coneExtend_apply_univ {T : Measure α → Measure α} (hmap : MapsProbToProb T)
    {ν : Measure α} (htop : ν Set.univ ≠ ∞) : coneExtend T ν Set.univ = ν Set.univ := by
  by_cases h : ν Set.univ = 0
  · simp [h]
  · have hprob := hmap _ (isProbabilityMeasure_inv_smul h htop)
    rw [coneExtend_of_univ_ne_zero T h, Measure.smul_apply, smul_eq_mul,
      hprob.measure_univ, mul_one]

/-- **The extension is additive on the finite positive measures.**  A convex combination of
the two normalizations is the normalization of the sum, which is what affineness converts. -/
theorem coneExtend_add {T : Measure α → Measure α} (haff : IsAffineOnProb T)
    {ν₁ ν₂ : Measure α} (h₁ : ν₁ Set.univ ≠ ∞) (h₂ : ν₂ Set.univ ≠ ∞) :
    coneExtend T (ν₁ + ν₂) = coneExtend T ν₁ + coneExtend T ν₂ := by
  by_cases e₁ : ν₁ Set.univ = 0
  · have hz : ν₁ = 0 := Measure.measure_univ_eq_zero.mp e₁
    subst hz
    rw [zero_add, coneExtend_of_univ_eq_zero T (show (0 : Measure α) Set.univ = 0 from rfl),
      zero_add]
  by_cases e₂ : ν₂ Set.univ = 0
  · have hz : ν₂ = 0 := Measure.measure_univ_eq_zero.mp e₂
    subst hz
    rw [add_zero, coneExtend_of_univ_eq_zero T (show (0 : Measure α) Set.univ = 0 from rfl),
      add_zero]
  set a := ν₁ Set.univ with ha
  set b := ν₂ Set.univ with hb
  have hsum : (ν₁ + ν₂) Set.univ = a + b := Measure.add_apply _ _ _
  have hstop : a + b ≠ ∞ := ENNReal.add_ne_top.mpr ⟨h₁, h₂⟩
  have hs0 : a + b ≠ 0 := fun h => e₁ (by simpa using (add_eq_zero.mp h).1)
  set θ := a * (a + b)⁻¹ with hθ
  have hcompl : θ + b * (a + b)⁻¹ = 1 := by
    rw [hθ, ← add_mul, ENNReal.mul_inv_cancel hs0 hstop]
  have hθ1 : θ ≤ 1 := hcompl ▸ le_self_add
  have hθtop : θ ≠ ∞ := by
    rw [hθ]; exact ENNReal.mul_ne_top h₁ (ENNReal.inv_ne_top.mpr hs0)
  have hθsub : 1 - θ = b * (a + b)⁻¹ :=
    (ENNReal.eq_sub_of_add_eq hθtop (by rw [add_comm]; exact hcompl)).symm
  -- the two normalizations, and the convex combination that reassembles the sum
  have hP₁ := isProbabilityMeasure_inv_smul e₁ h₁
  have hP₂ := isProbabilityMeasure_inv_smul e₂ h₂
  have hsplit : (a + b)⁻¹ • (ν₁ + ν₂) = θ • (a⁻¹ • ν₁) + (1 - θ) • (b⁻¹ • ν₂) := by
    rw [hθsub, smul_add, smul_smul, smul_smul, hθ]
    congr 1
    · congr 1
      rw [mul_comm a _, mul_assoc, ENNReal.mul_inv_cancel e₁ h₁, mul_one]
    · congr 1
      rw [mul_comm b _, mul_assoc, ENNReal.mul_inv_cancel e₂ h₂, mul_one]
  rw [coneExtend_of_univ_ne_zero T (by rw [hsum]; exact hs0),
    coneExtend_of_univ_ne_zero T e₁, coneExtend_of_univ_ne_zero T e₂, hsum, hsplit,
    haff _ _ hP₁ hP₂ θ hθ1, smul_add, smul_smul, smul_smul, hθ, hθsub]
  congr 1
  · congr 1
    rw [← mul_assoc, mul_comm (a + b) a, mul_assoc, ENNReal.mul_inv_cancel hs0 hstop, mul_one]
  · congr 1
    rw [← mul_assoc, mul_comm (a + b) b, mul_assoc, ENNReal.mul_inv_cancel hs0 hstop, mul_one]

/-- **The extension is monotone**, a consequence of additivity: the complement's image is a
measure, hence nonnegative. -/
theorem coneExtend_le_of_add_eq {T : Measure α → Measure α} (haff : IsAffineOnProb T)
    {ν σ ρ : Measure α} (h₁ : ν Set.univ ≠ ∞) (h₂ : σ Set.univ ≠ ∞) (hadd : ν + σ = ρ) :
    coneExtend T ν ≤ coneExtend T ρ := by
  rw [← hadd, coneExtend_add haff h₁ h₂]
  exact Measure.le_add_right le_rfl

/-! ### The truncation argument -/

/-- **The affine no-go.**  No affine map on the probability measures carries two of them,
one absolutely continuous with respect to the other, to two distinct point masses.

This is `prop:no-Markov`'s argument: extend `T` to the cone, truncate the density at `M`,
and let the tail mass go to zero. -/
theorem not_exists_affine_of_absolutelyContinuous {β : Type*} [MeasurableSpace β]
    [MeasurableSingletonClass β] (T : Measure β → Measure β) (haff : IsAffineOnProb T)
    (hmap : MapsProbToProb T) (μ₁ μ₂ : Measure β) [IsProbabilityMeasure μ₁]
    [IsProbabilityMeasure μ₂] (hac : μ₂ ≪ μ₁) {q₁ q₂ : β} (hq : q₁ ≠ q₂)
    (hT₁ : T μ₁ = Measure.dirac q₁) (hT₂ : T μ₂ = Measure.dirac q₂) : False := by
  classical
  -- the density, and its total mass
  set h : β → ℝ≥0∞ := μ₂.rnDeriv μ₁ with hhdef
  have hmeas : Measurable h := Measure.measurable_rnDeriv _ _
  have hden : μ₁.withDensity h = μ₂ := Measure.withDensity_rnDeriv_eq _ _ hac
  have hmass : ∫⁻ x, h x ∂μ₁ = 1 := by
    have := congrArg (fun ν : Measure β => ν Set.univ) hden
    rwa [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      measure_univ] at this
  -- the truncation levels `M = n + 1`, the truncated density and the two complements
  set c : ℕ → ℝ≥0∞ := fun n => (n : ℝ≥0∞) + 1 with hc
  have hc0 : ∀ n, c n ≠ 0 := fun n => by simp [hc]
  have hctop : ∀ n, c n ≠ ∞ := fun n => by simp [hc]
  set tr : ℕ → β → ℝ≥0∞ := fun n x => min (h x) (c n) with htr
  set tail : ℕ → β → ℝ≥0∞ := fun n x => h x - min (h x) (c n) with htail
  set gap : ℕ → β → ℝ≥0∞ := fun n x => c n - min (h x) (c n) with hgap
  have hmtr : ∀ n, Measurable (tr n) := fun n => hmeas.min measurable_const
  have hmtail : ∀ n, Measurable (tail n) := fun n => hmeas.sub (hmtr n)
  have hmgap : ∀ n, Measurable (gap n) := fun n => measurable_const.sub (hmtr n)
  -- the two decompositions, with no signed measure anywhere
  have hdec₂ : ∀ n, μ₁.withDensity (tr n) + μ₁.withDensity (tail n) = μ₂ := by
    intro n
    rw [← withDensity_add_left (hmtr n), ← hden]
    congr 1
    funext x
    exact add_tsub_cancel_of_le (min_le_left _ _)
  have hdec₁ : ∀ n, μ₁.withDensity (tr n) + μ₁.withDensity (gap n) = c n • μ₁ := by
    intro n
    rw [← withDensity_add_left (hmtr n), ← withDensity_const (μ := μ₁) (c n)]
    congr 1
    funext x
    exact add_tsub_cancel_of_le (min_le_right _ _)
  -- finiteness of every piece
  have hfin_tr : ∀ n, (μ₁.withDensity (tr n)) Set.univ ≠ ∞ := by
    intro n
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    have hle : ∫⁻ x, tr n x ∂μ₁ ≤ c n :=
      calc ∫⁻ x, tr n x ∂μ₁ ≤ ∫⁻ _, c n ∂μ₁ := lintegral_mono fun x => min_le_right _ _
        _ = c n := by simp
    exact ne_top_of_le_ne_top (hctop n) hle
  have hfin_gap : ∀ n, (μ₁.withDensity (gap n)) Set.univ ≠ ∞ := by
    intro n
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    have hle : ∫⁻ x, gap n x ∂μ₁ ≤ c n :=
      calc ∫⁻ x, gap n x ∂μ₁ ≤ ∫⁻ _, c n ∂μ₁ := lintegral_mono fun x => tsub_le_self
        _ = c n := by simp
    exact ne_top_of_le_ne_top (hctop n) hle
  have htail_le : ∀ n, ∫⁻ x, tail n x ∂μ₁ ≤ 1 :=
    fun n => hmass ▸ lintegral_mono fun x => tsub_le_self
  have hfin_tail : ∀ n, (μ₁.withDensity (tail n)) Set.univ ≠ ∞ := by
    intro n
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact ne_top_of_le_ne_top ENNReal.one_ne_top (htail_le n)
  -- the set the first decomposition kills
  set S : Set β := ({q₁} : Set β)ᶜ with hS
  have hSmeas : MeasurableSet S := (measurableSet_singleton q₁).compl
  have hzero : ∀ n, coneExtend T (μ₁.withDensity (tr n)) S = 0 := by
    intro n
    have hle := coneExtend_le_of_add_eq haff (hfin_tr n) (hfin_gap n) (hdec₁ n)
    have hval : coneExtend T (c n • μ₁) S = 0 := by
      rw [coneExtend_smul T (hc0 n) (hctop n), coneExtend_eq, hT₁, Measure.smul_apply,
        smul_eq_mul, Measure.dirac_apply' _ hSmeas]
      simp [hS]
    exact le_antisymm (hval ▸ hle S) zero_le
  -- the second decomposition bounds the whole image by the tail mass
  have hbound : ∀ n, coneExtend T μ₂ S ≤ ∫⁻ x, tail n x ∂μ₁ := by
    intro n
    have := hdec₂ n
    rw [← this, coneExtend_add haff (hfin_tr n) (hfin_tail n), Measure.add_apply, hzero n,
      zero_add]
    refine le_trans (measure_mono (Set.subset_univ S)) ?_
    rw [coneExtend_apply_univ hmap (hfin_tail n), withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ]
  -- the tail mass goes to zero
  have hanti : Antitone tail := by
    intro m n hmn x
    have hcle : c m ≤ c n := by
      simp only [hc]
      exact add_le_add (Nat.cast_le.mpr hmn) le_rfl
    exact tsub_le_tsub_left (min_le_min_left _ hcle) _
  have hinf : ∫⁻ x, ⨅ n, tail n x ∂μ₁ = ⨅ n, ∫⁻ x, tail n x ∂μ₁ :=
    lintegral_iInf hmtail hanti (ne_top_of_le_ne_top ENNReal.one_ne_top (htail_le 0))
  have hae : (fun x => ⨅ n, tail n x) =ᵐ[μ₁] 0 := by
    filter_upwards [ae_lt_top hmeas (by rw [hmass]; exact ENNReal.one_ne_top)] with x hx
    obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt hx.ne
    refine le_antisymm (le_trans (iInf_le _ n) ?_) zero_le
    have : min (h x) (c n) = h x :=
      min_eq_left (le_trans hn.le (by simp only [hc]; exact le_self_add))
    simp [htail, this]
  have hzeroInf : (⨅ n, ∫⁻ x, tail n x ∂μ₁) = 0 := by
    rw [← hinf, lintegral_congr_ae hae]
    simp
  have hle1 : coneExtend T μ₂ S ≤ 0 := hzeroInf ▸ le_iInf hbound
  -- but the image of `μ₂` is the point mass at `q₂`, which lives in `S`
  have hone : coneExtend T μ₂ S = 1 := by
    rw [coneExtend_eq, hT₂, Measure.dirac_apply' _ hSmeas]
    simp [hS, hq.symm]
  rw [hone] at hle1
  exact absurd (le_antisymm hle1 zero_le) one_ne_zero

/-! ### The two special cases the paper names -/

/-- **A fixed Markov kernel gives an affine map.** -/
theorem isAffineOnProb_bind {β : Type*} [MeasurableSpace β] (κ : Kernel β β) :
    IsAffineOnProb (fun μ : Measure β => μ.bind κ) := by
  intro μ ν _ _ θ _
  ext s hs
  rw [Measure.bind_apply hs κ.aemeasurable, Measure.add_apply, Measure.smul_apply,
    Measure.smul_apply, Measure.bind_apply hs κ.aemeasurable,
    Measure.bind_apply hs κ.aemeasurable, lintegral_add_measure, lintegral_smul_measure,
    lintegral_smul_measure]

/-- **A universal measurable map gives an affine map**, its kernel being `δ_{φ(p)}`. -/
theorem isAffineOnProb_map {β : Type*} [MeasurableSpace β] {φ : β → β} (hφ : Measurable φ) :
    IsAffineOnProb (fun μ : Measure β => μ.map φ) := by
  intro μ ν _ _ θ _
  change (θ • μ + (1 - θ) • ν).map φ = θ • μ.map φ + (1 - θ) • ν.map φ
  rw [Measure.map_add _ _ hφ, Measure.map_smul _ hφ.aemeasurable,
      Measure.map_smul _ hφ.aemeasurable]

theorem mapsProbToProb_bind {β : Type*} [MeasurableSpace β] (κ : Kernel β β)
    [IsMarkovKernel κ] : MapsProbToProb (fun μ : Measure β => μ.bind κ) := by
  intro μ hμ
  refine ⟨?_⟩
  change (μ.bind κ) Set.univ = 1
  rw [Measure.bind_apply MeasurableSet.univ κ.aemeasurable]
  simp

theorem mapsProbToProb_map {β : Type*} [MeasurableSpace β] {φ : β → β} (hφ : Measurable φ) :
    MapsProbToProb (fun μ : Measure β => μ.map φ) := by
  intro μ hμ
  infer_instance

/-- **`prop:no-Markov`.**  On a domain carrying two probability measures with `μ₂ ≪ μ₁` whose
images are distinct point masses, `𝒯` is not the restriction of any affine map on the
probability measures — and in particular is neither a fixed Markov kernel nor a universal
pushforward.

The two inputs the paper quotes rather than proves are `hT₁`, `hT₂` — the balanced collapse
`eq:balanced-collapse` together with `thm:moment-Toeplitz` — and `hac`, the mutual absolute
continuity supplied by the fractional Cayley density `eq:app-fractional-density`.  Nothing
else about `𝒯` is used. -/
theorem no_affine_transform {β : Type*} [MeasurableSpace β] [MeasurableSingletonClass β]
    (Dom : Set (Measure β)) (𝒯 : Measure β → Measure β) (μ₁ μ₂ : Measure β)
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] (hμ₁ : μ₁ ∈ Dom) (hμ₂ : μ₂ ∈ Dom)
    (hac : μ₂ ≪ μ₁) {q₁ q₂ : β} (hq : q₁ ≠ q₂) (hT₁ : 𝒯 μ₁ = Measure.dirac q₁)
    (hT₂ : 𝒯 μ₂ = Measure.dirac q₂) :
    (¬ ∃ T : Measure β → Measure β, IsAffineOnProb T ∧ MapsProbToProb T ∧
        ∀ μ ∈ Dom, 𝒯 μ = T μ) ∧
      (¬ ∃ κ : Kernel β β, IsMarkovKernel κ ∧ ∀ μ ∈ Dom, 𝒯 μ = μ.bind κ) ∧
      ¬ ∃ φ : β → β, Measurable φ ∧ ∀ μ ∈ Dom, 𝒯 μ = μ.map φ := by
  have key : ∀ T : Measure β → Measure β, IsAffineOnProb T → MapsProbToProb T →
      (∀ μ ∈ Dom, 𝒯 μ = T μ) → False := by
    intro T haff hmap hall
    exact not_exists_affine_of_absolutelyContinuous T haff hmap μ₁ μ₂ hac hq
      ((hall μ₁ hμ₁).symm.trans hT₁) ((hall μ₂ hμ₂).symm.trans hT₂)
  refine ⟨fun ⟨T, haff, hmap, hall⟩ => key T haff hmap hall, ?_, ?_⟩
  · rintro ⟨κ, hκ, hall⟩
    exact key _ (isAffineOnProb_bind κ) (mapsProbToProb_bind κ) hall
  · rintro ⟨φ, hφ, hall⟩
    exact key _ (isAffineOnProb_map hφ) (mapsProbToProb_map hφ) hall

end EdreiRecon
