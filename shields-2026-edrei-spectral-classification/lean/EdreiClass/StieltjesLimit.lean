import EdreiClass.PotentialTheory

/-!
# Weak limits and power sums from the Cauchy–Stieltjes transform

Formalizes `shields-2026-edrei-spectral-classification.tex`, §8 «Exterior inverse-root envelopes
and Riesz measures» (`sec:riesz`, `thm:riesz`, `eq:weak-exterior`) and Appendix A
(`prop:app-L1`, `eq:app-stieltjes-limit`).

`EdreiClass.WeakLimit` reduces `eq:weak-exterior` to convergence of the normalized power sums,
and records that no criterion on normalized *coefficients* can produce them: `m` zeros at `1/2`
and `m/2` at each endpoint agree in every normalized elementary-symmetric limit and differ in the
power sums.  That refutation is about coefficients, and it leaves the transform untouched.

This file takes the route `prop:app-L1` actually takes, which is through the transform:

> Because all zeros of the monic odd-rank polynomials lie in `[0,1]`, the measures `μ_{n,k}` form
> a compact family, and by `eq:app-stieltjes-limit` every weak limit has Stieltjes transform
> `-𝔛_k'/𝔛_k` on `ℂ ∖ ℝ`.  A compactly supported probability measure is determined by its
> Stieltjes transform, so the whole sequence converges weakly to a single measure.

Each of the three steps is available: compactness is `WeakLimit.exists_subseq_tendsto`,
continuity of the transform under weak convergence is
`Increment.tendsto_cauchyTransform_of_tendsto`, and the determinacy is
`Increment.eq_of_cauchyTransform_eq`, which `EdreiClass.PotentialTheory` proves by Stieltjes
inversion.  What is proved here:

* `tendsto_of_tendsto_cauchyTransform` — weak convergence from pointwise convergence of the
  transforms on the upper half-plane, with the limit measure given.
* `exists_tendsto_of_tendsto_cauchyTransform` — the same with no limit measure presupposed, and
  identifying the limit's transform.
* `exists_tendsto_powerSum_of_tendsto_logDeriv` — **convergence of the normalized power sums of
  the rank-`k` zeros from `eq:app-stieltjes-limit` alone**.  The hypothesis is exactly the
  derivative half of `thm:app-cluster`: the normalized logarithmic derivatives of the monic
  rank-`k` polynomials converge off the real axis.  No hypothesis on the coefficients enters, so
  the `WeakLimit` refutation does not apply to it.
* `exists_missing_of_tendsto_logDeriv` — the whole chain, from `eq:app-stieltjes-limit` to both
  fields of `EdreiClass.Missing`, i.e. to `eq:app-L1-limit` and `eq:app-laplacian-limit`.

The consequence for the recorded gaps: convergence of the normalized power sums below the
terminal rank is **not** an independent obstruction.  It is downstream of the Andréief cluster
estimate, exactly as `eq:Gk` is, so the two are one gap rather than two.

Sorry-free.
-/

open MeasureTheory Filter Topology Set

namespace EdreiClass

namespace Increment

/-! ## A real root is never a point of the upper half-plane -/

theorem ne_ofReal_of_im_pos {z : ℂ} (hz : 0 < z.im) (p : ℝ) : z ≠ (p : ℂ) := by
  intro h
  rw [h] at hz
  simp at hz

/-! ## Weak convergence from the transform -/

/-- Weak convergence from the Cauchy–Stieltjes transform.  For probability measures carried by
`[0,1]`, pointwise convergence of the transforms on the upper half-plane forces weak convergence
of the measures.

The argument is the one `prop:app-L1` gives: the family is compact, so every subsequence has a
weakly convergent sub-subsequence; the transform is continuous under weak convergence off the
real axis, so every such limit has the given transform; and a measure carried by `[0,1]` is
determined by its transform there.  The last step is `eq_of_cauchyTransform_eq`, i.e. Stieltjes
inversion. -/
theorem tendsto_of_tendsto_cauchyTransform {μs : ℕ → ProbabilityMeasure ℝ}
    {μ : ProbabilityMeasure ℝ}
    (hμs : ∀ n, (μs n : Measure ℝ) (Icc (0 : ℝ) 1)ᶜ = 0)
    (hμ : (μ : Measure ℝ) (Icc (0 : ℝ) 1)ᶜ = 0)
    (hG : ∀ z : ℂ, 0 < z.im →
      Tendsto (fun n => cauchyTransform (μs n : Measure ℝ) z) atTop
        (𝓝 (cauchyTransform (μ : Measure ℝ) z))) :
    Tendsto μs atTop (𝓝 μ) := by
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  obtain ⟨ν, ms, hms, hν, hlim⟩ :=
    exists_subseq_tendsto isCompact_Icc (fun i => μs (ns i)) fun i => hμs (ns i)
  have hlim' : Tendsto (fun i => μs (ns (ms i))) atTop (𝓝 ν) := hlim
  have hsub : Tendsto (fun i => ns (ms i)) atTop atTop := hns.comp hms.tendsto_atTop
  have heq : ν = μ := by
    refine eq_of_cauchyTransform_eq hν hμ fun z hz => ?_
    exact tendsto_nhds_unique
      (tendsto_cauchyTransform_of_tendsto (fun i => hμs (ns (ms i))) hν hlim' hz.ne')
      ((hG z hz).comp hsub)
  exact ⟨ms, heq ▸ hlim'⟩

/-- The existence form: no limit measure is presupposed.  If the transforms converge pointwise on
the upper half-plane to `G`, the measures converge weakly to a probability measure on `[0,1]`
whose transform is `G` there. -/
theorem exists_tendsto_of_tendsto_cauchyTransform {μs : ℕ → ProbabilityMeasure ℝ} {G : ℂ → ℂ}
    (hμs : ∀ n, (μs n : Measure ℝ) (Icc (0 : ℝ) 1)ᶜ = 0)
    (hG : ∀ z : ℂ, 0 < z.im →
      Tendsto (fun n => cauchyTransform (μs n : Measure ℝ) z) atTop (𝓝 (G z))) :
    ∃ μ : ProbabilityMeasure ℝ, (μ : Measure ℝ) (Icc (0 : ℝ) 1)ᶜ = 0 ∧
      Tendsto μs atTop (𝓝 μ) ∧ ∀ z : ℂ, 0 < z.im → cauchyTransform (μ : Measure ℝ) z = G z := by
  obtain ⟨ν, ms, hms, hν, hlim⟩ := exists_subseq_tendsto isCompact_Icc μs hμs
  have hlim' : Tendsto (fun i => μs (ms i)) atTop (𝓝 ν) := hlim
  have hGν : ∀ z : ℂ, 0 < z.im → cauchyTransform (ν : Measure ℝ) z = G z := fun z hz =>
    tendsto_nhds_unique
      (tendsto_cauchyTransform_of_tendsto (fun i => hμs (ms i)) hν hlim' hz.ne')
      ((hG z hz).comp hms.tendsto_atTop)
  refine ⟨ν, hν, tendsto_of_tendsto_cauchyTransform hμs hν fun z hz => ?_, hGν⟩
  rw [hGν z hz]
  exact hG z hz

/-! ## The normalized power sums of the rank-`k` zeros -/

/-- The empirical zero measure of a root family in `[0,1]`, as a probability measure. -/
noncomputable def empiricalProb {m : ℕ} (hm : m ≠ 0) (ρ : Fin m → ℝ) : ProbabilityMeasure ℝ :=
  ⟨empirical ρ, isProbabilityMeasure_empirical hm ρ⟩

@[simp] theorem empiricalProb_toMeasure {m : ℕ} (hm : m ≠ 0) (ρ : Fin m → ℝ) :
    (empiricalProb hm ρ : Measure ℝ) = empirical ρ := rfl

/-- **Convergence of the normalized power sums from `eq:app-stieltjes-limit`.**

The hypothesis is the derivative half of `thm:app-cluster`, in the form `prop:app-L1` uses it:
the normalized logarithmic derivatives of the monic rank-`k` polynomials converge off the real
axis.  The conclusion is convergence of every normalized power sum of the rank-`k` zeros, which
is the input `WeakLimit` reduces `eq:weak-exterior` to.

Nothing here is a criterion on normalized coefficients, so the refutation recorded in
`EdreiClass.PowerSums` — that no such criterion can exist — does not bear on it.  The
distinguishing pair it exhibits has different transforms, which is precisely what
`eq_of_cauchyTransform_eq` says must happen. -/
theorem exists_tendsto_powerSum_of_tendsto_logDeriv {m : ℕ → ℕ} {ρ : ∀ n, Fin (m n) → ℝ}
    {G : ℂ → ℂ} (hm : ∀ n, m n ≠ 0) (hroot : ∀ n j, ρ n j ∈ Icc (0 : ℝ) 1)
    (hcluster : ∀ z : ℂ, 0 < z.im →
      Tendsto (fun n => (m n : ℝ)⁻¹ • logDeriv (fun w => ∏ j, (w - (ρ n j : ℂ))) z) atTop
        (𝓝 (G z))) :
    ∃ μ : ProbabilityMeasure ℝ, (μ : Measure ℝ) (Icc (0 : ℝ) 1)ᶜ = 0 ∧
      (∀ r : ℕ, Tendsto (fun n => (m n : ℝ)⁻¹ * ∑ j, ρ n j ^ r) atTop
        (𝓝 (∫ x, x ^ r ∂(μ : Measure ℝ)))) ∧
      Tendsto (fun n => empiricalProb (hm n) (ρ n)) atTop (𝓝 μ) ∧
      ∀ z : ℂ, 0 < z.im → cauchyTransform (μ : Measure ℝ) z = G z := by
  set μs : ℕ → ProbabilityMeasure ℝ := fun n => empiricalProb (hm n) (ρ n) with hμsdef
  have hcompl : ∀ n, (μs n : Measure ℝ) (Icc (0 : ℝ) 1)ᶜ = 0 := fun n =>
    empirical_compl_eq_zero measurableSet_Icc (hroot n)
  have htrans : ∀ z : ℂ, 0 < z.im →
      Tendsto (fun n => cauchyTransform (μs n : Measure ℝ) z) atTop (𝓝 (G z)) := by
    intro z hz
    have hrw : ∀ n, cauchyTransform (μs n : Measure ℝ) z
        = (m n : ℝ)⁻¹ • logDeriv (fun w => ∏ j, (w - (ρ n j : ℂ))) z := fun n =>
      cauchyTransform_empirical (ρ n) fun j => ne_ofReal_of_im_pos hz _
    simp only [hrw]
    exact hcluster z hz
  obtain ⟨μ, hμ, hlim, hGμ⟩ := exists_tendsto_of_tendsto_cauchyTransform hcompl htrans
  refine ⟨μ, hμ, fun r => ?_, hlim, hGμ⟩
  have hmom := (tendsto_iff_tendsto_integral_pow zero_le_one hcompl hμ).mp hlim r
  simpa only [hμsdef, empiricalProb_toMeasure, integral_pow_empirical] using hmom

/-- The whole chain, from `eq:app-stieltjes-limit` to `prop:app-L1`.  The hypothesis is the
cluster estimate; the conclusion is both fields of `EdreiClass.Missing`, with `u_{n,k}` the
normalized log-modulus of the monic rank-`k` polynomial and the exterior potential the
logarithmic potential of the weak limit.  Nothing between them is assumed. -/
theorem exists_missing_of_tendsto_logDeriv {m : ℕ → ℕ} {ρ : ∀ n, Fin (m n) → ℝ}
    {G : ℂ → ℂ} (hm : ∀ n, m n ≠ 0) (hroot : ∀ n j, ρ n j ∈ Icc (0 : ℝ) 1)
    (hcluster : ∀ z : ℂ, 0 < z.im →
      Tendsto (fun n => (m n : ℝ)⁻¹ • logDeriv (fun w => ∏ j, (w - (ρ n j : ℂ))) z) atTop
        (𝓝 (G z))) :
    ∃ μ : ProbabilityMeasure ℝ, (μ : Measure ℝ) (Icc (0 : ℝ) 1)ᶜ = 0 ∧
      (∀ z : ℂ, 0 < z.im → cauchyTransform (μ : Measure ℝ) z = G z) ∧
      Missing (fun n z => (m n : ℝ)⁻¹ * Real.log ‖∏ j, (z - (ρ n j : ℂ))‖)
        (logPotential (μ : Measure ℝ)) (fun n => empiricalProb (hm n) (ρ n)) μ := by
  obtain ⟨μ, hμ, hpow, _, hGμ⟩ :=
    exists_tendsto_powerSum_of_tendsto_logDeriv hm hroot hcluster
  exact ⟨μ, hμ, hGμ,
    missing_logPotential_of_tendsto_powerSum (fun _ => rfl) hroot hμ hpow⟩

/-- The hypothesis bundle of `exists_tendsto_powerSum_of_tendsto_logDeriv` is satisfiable by a
family whose root count grows, so it is not a disguised contradiction: `n + 1` roots at the
origin have monic product `w^{n+1}`, normalized logarithmic derivative `z⁻¹`, and empirical
measure `δ₀`. -/
theorem exists_tendsto_powerSum_of_tendsto_logDeriv_nonvacuous :
    ∃ (m : ℕ → ℕ) (ρ : ∀ n, Fin (m n) → ℝ) (G : ℂ → ℂ),
      (∀ n, m n ≠ 0) ∧ (∀ n j, ρ n j ∈ Icc (0 : ℝ) 1) ∧
      (∀ z : ℂ, 0 < z.im →
        Tendsto (fun n => (m n : ℝ)⁻¹ • logDeriv (fun w => ∏ j, (w - (ρ n j : ℂ))) z) atTop
          (𝓝 (G z))) ∧ (∀ n, m n = n + 1) := by
  refine ⟨fun n => n + 1, fun _ _ => 0, fun z => z⁻¹, fun n => Nat.succ_ne_zero n,
    fun _ _ => ⟨le_rfl, zero_le_one⟩, fun z hz => ?_, fun _ => rfl⟩
  have hz0 : z ≠ 0 := fun h => by rw [h] at hz; simp at hz
  have hval : ∀ n : ℕ, ((n : ℝ) + 1)⁻¹ • logDeriv
      (fun w : ℂ => ∏ _j : Fin (n + 1), (w - ((0 : ℝ) : ℂ))) z = z⁻¹ := by
    intro n
    have hprod : (fun w : ℂ => ∏ _j : Fin (n + 1), (w - ((0 : ℝ) : ℂ)))
        = fun w : ℂ => w ^ (n + 1) := by
      funext w; simp
    have hn : ((n : ℂ) + 1) ≠ 0 := by
      exact_mod_cast Nat.cast_add_one_ne_zero (R := ℂ) n
    rw [hprod, logDeriv_pow, Complex.real_smul]
    push_cast
    field_simp
  simp only [Nat.cast_add, Nat.cast_one, hval]
  exact tendsto_const_nhds

end Increment

/-! ## Axiom-footprint guards -/

/-- info: 'EdreiClass.Increment.tendsto_of_tendsto_cauchyTransform' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Increment.tendsto_of_tendsto_cauchyTransform

/-- info: 'EdreiClass.Increment.exists_tendsto_of_tendsto_cauchyTransform' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Increment.exists_tendsto_of_tendsto_cauchyTransform

/-- info: 'EdreiClass.Increment.exists_tendsto_powerSum_of_tendsto_logDeriv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Increment.exists_tendsto_powerSum_of_tendsto_logDeriv

/-- info: 'EdreiClass.Increment.exists_missing_of_tendsto_logDeriv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Increment.exists_missing_of_tendsto_logDeriv

/-- info: 'EdreiClass.Increment.exists_tendsto_powerSum_of_tendsto_logDeriv_nonvacuous' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Increment.exists_tendsto_powerSum_of_tendsto_logDeriv_nonvacuous

end EdreiClass
