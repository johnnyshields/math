import NewtonBoundary.Arcsine
import NewtonBoundary.QuadraticPacket

/-!
# The point-to-band opening

Formalizes `shields-2026-toeplitz-newton-boundary.tex`, §4 «M\"obius collapse and the
point-to-band opening» (`sec:mobius-opening`), the three clauses of
`thm:square-root-opening` that are not pure algebra: `eq:mobius-cdf-estimate`,
`eq:arcsine-limit`, and the radius half of `eq:critical-escape`.

The theorem's route is: the phase law `eq:phase-law` turns the limiting measure's upper tail
into `arg ζ_D(x)/π`; `eq:mobius-root-phase-estimate` makes that `arccos x/π + O(E^{1/2})`
uniformly; and the right side is the upper-tail function of the arcsine law, so the rescaled
measures converge to it.  The width law then follows from the arcsine variance and the exact
identity `Var = 2𝔡` of `cor:variance-defect`, both of which `Defect` already carries.

Proved here:

* `tendsto_arcsine_of_tendsto_Ioo` — the **criterion**: a family of probability measures on
  `ℝ` whose values on bounded open intervals converge to the arcsine law's converges to it in
  distribution.  This is portmanteau on the π-system of such intervals, the same route
  `Arcsine.tendsto_nodeProb` takes for the explicit Chebyshev family, isolated so that it
  applies to a family given only through its distribution function.
* `measure_Ioo_eq_sub` and `tendsto_Ioo_of_tendsto_tail` — the passage from upper tails to
  intervals: `Ioo a b = Ioi a \ Ici b`, so convergence of `μ(Ioi ·)` and `μ(Ici ·)` gives
  convergence on intervals.
* `tendsto_arcsine_of_tendsto_tail` — the two composed: **upper-tail convergence to
  `arccos x/π` gives weak convergence to the arcsine law**.  This is `eq:arcsine-limit` from
  `eq:mobius-cdf-estimate`.
* `abs_cdf_sub_arccos_le` — **`eq:mobius-cdf-estimate`**.  With the phase law
  `μ̃_D([x,1]) = arg ζ_D(x)/π` and the phase estimate
  `|arg ζ_D(x) - arccos x| ≤ κ√E·√(1-x²)`, the distribution function is
  `arccos x/π + O(E^{1/2})`, uniformly on `[-1,1]`, with the explicit constant `κ/π`.
* `tendsto_arcsine_of_cdf_estimate` — the two together, in the form the theorem uses: a family
  whose distribution functions satisfy `eq:mobius-cdf-estimate` with `E → 0` converges to the
  arcsine law.
* `radiusSq_asymptotic` — the radius half of `eq:critical-escape`: on the slice,
  `|r² - α₁β₁E| ≤ E²`, so `r² ∼ α_*β_*E` as `E → 0` with `α₁ → α_*`, `β₁ → β_*`.  The
  escape rate `τ_± ∼ ±(α_*β_*E)^{-1/2}` is that together with
  `τ_± = ±r^{-1}(1 + O(E^{1/2}))`, which is the existence half of `eq:mobius-edge-expansion`
  and is not proved (see `QuadraticPacket`).

**Scope.**  `eq:phase-law` and `cor:variance-defect` are §2 imports from the classification
companion and enter as hypotheses, as they do everywhere else in this development.  What is
proved is the passage from them to the three clauses.  The remaining gap in
`thm:square-root-opening` is the one `lem:mobius-quadratic-packet` still carries: the
existence half of `eq:mobius-edge-expansion`.

Sorry-free.
-/

namespace NewtonBoundary

open MeasureTheory Filter Set Real

open scoped ENNReal Topology

/-! ### Weak convergence from the distribution function -/

/-- **The portmanteau criterion, isolated.**  Convergence on every bounded open interval gives
convergence in distribution.  The π-system of such intervals generates the topology, which is
what `IsPiSystem.tendsto_probabilityMeasure_of_tendsto_of_mem` consumes. -/
theorem tendsto_arcsine_of_tendsto_Ioo {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {μ : ι → ProbabilityMeasure ℝ}
    (h : ∀ a b : ℝ, a < b →
      Tendsto (fun i => ((μ i : Measure ℝ) (Set.Ioo a b))) l (𝓝 (arcsineProb (Set.Ioo a b)))) :
    Tendsto μ l (𝓝 arcsineProbMeasure) := by
  have hpi : IsPiSystem {s : Set ℝ | ∃ l u : ℝ, l < u ∧ Set.Ioo l u = s} :=
    isPiSystem_Ioo (fun x : ℝ => x) (fun x : ℝ => x)
  refine hpi.tendsto_probabilityMeasure_of_tendsto_of_mem ?_ ?_ ?_
  · rintro s ⟨a, b, -, rfl⟩
    exact measurableSet_Ioo
  · intro v hv x hx
    obtain ⟨a, b, hmem, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.1 (hv.mem_nhds hx)
    exact ⟨Set.Ioo a b, ⟨a, b, hmem.1.trans hmem.2, rfl⟩, Ioo_mem_nhds hmem.1 hmem.2, hsub⟩
  · rintro s ⟨a, b, hab, rfl⟩
    rw [← ENNReal.tendsto_coe]
    simp only [ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure,
      arcsineProbMeasure_toMeasure]
    exact h a b hab

/-- `Ioo a b = Ioi a \ Ici b`, so a finite measure of the interval is the difference of the two
upper tails. -/
theorem measure_Ioo_eq_sub (ν : Measure ℝ) [IsFiniteMeasure ν] {a b : ℝ} (hab : a < b) :
    ν (Set.Ioo a b) = ν (Set.Ioi a) - ν (Set.Ici b) := by
  have hdiff : Set.Ioo a b = Set.Ioi a \ Set.Ici b := by
    ext y
    simp only [Set.mem_Ioo, Set.mem_sdiff, Set.mem_Ioi, Set.mem_Ici, not_le]
  rw [hdiff, measure_sdiff (Set.Ici_subset_Ioi.2 hab) measurableSet_Ici.nullMeasurableSet
    (measure_ne_top _ _)]

/-- **Upper tails to intervals.**  If both upper tails converge to the arcsine law's, so does
the measure of every bounded open interval. -/
theorem tendsto_Ioo_of_tendsto_tail {ι : Type*} {l : Filter ι} {μ : ι → ProbabilityMeasure ℝ}
    (hIoi : ∀ x : ℝ,
      Tendsto (fun i => ((μ i : Measure ℝ) (Set.Ioi x))) l (𝓝 (arcsineProb (Set.Ioi x))))
    (hIci : ∀ x : ℝ,
      Tendsto (fun i => ((μ i : Measure ℝ) (Set.Ici x))) l (𝓝 (arcsineProb (Set.Ici x))))
    (a b : ℝ) (hab : a < b) :
    Tendsto (fun i => ((μ i : Measure ℝ) (Set.Ioo a b))) l (𝓝 (arcsineProb (Set.Ioo a b))) := by
  have hlim : Tendsto (fun i => (μ i : Measure ℝ) (Set.Ioi a) - (μ i : Measure ℝ) (Set.Ici b)) l
      (𝓝 (arcsineProb (Set.Ioi a) - arcsineProb (Set.Ici b))) :=
    ENNReal.Tendsto.sub (hIoi a) (hIci b) (Or.inr (measure_ne_top _ _))
  have hrw : ∀ i, (μ i : Measure ℝ) (Set.Ioo a b)
      = (μ i : Measure ℝ) (Set.Ioi a) - (μ i : Measure ℝ) (Set.Ici b) :=
    fun i => measure_Ioo_eq_sub _ hab
  rw [measure_Ioo_eq_sub arcsineProb hab]
  exact hlim.congr fun i => (hrw i).symm

/-- **`eq:arcsine-limit` from `eq:mobius-cdf-estimate`.**  Upper-tail convergence to the
arcsine law's distribution function gives convergence in distribution.  Nothing about the
measures beyond their tails is used, which is why the estimate on `μ̃_D([x,1])` suffices. -/
theorem tendsto_arcsine_of_tendsto_tail {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {μ : ι → ProbabilityMeasure ℝ}
    (hIoi : ∀ x : ℝ,
      Tendsto (fun i => ((μ i : Measure ℝ) (Set.Ioi x))) l (𝓝 (arcsineProb (Set.Ioi x))))
    (hIci : ∀ x : ℝ,
      Tendsto (fun i => ((μ i : Measure ℝ) (Set.Ici x))) l (𝓝 (arcsineProb (Set.Ici x)))) :
    Tendsto μ l (𝓝 arcsineProbMeasure) :=
  tendsto_arcsine_of_tendsto_Ioo (tendsto_Ioo_of_tendsto_tail hIoi hIci)

/-! ### `eq:mobius-cdf-estimate` -/

/-- **`eq:mobius-cdf-estimate`.**  The phase law makes the upper tail `arg ζ_D(x)/π`, and
`eq:mobius-root-phase-estimate` bounds `arg ζ_D(x)` against `arccos x` by `κ√E·√(1-x²)`.
Dividing by `π` and using `√(1-x²) ≤ 1` gives the distribution function
`arccos x/π + O(E^{1/2})`, uniformly on `[-1,1]`, with the constant `κ/π`. -/
theorem abs_cdf_sub_arccos_le {cdf phase : ℝ → ℝ} {κ E : ℝ} (hκ : 0 ≤ κ)
    (hlaw : ∀ x, cdf x = phase x / π)
    (hphase : ∀ x ∈ Set.Icc (-1 : ℝ) 1,
      |phase x - arccos x| ≤ κ * Real.sqrt E * Real.sqrt (1 - x ^ 2))
    {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    |cdf x - arccos x / π| ≤ κ / π * Real.sqrt E := by
  obtain ⟨hx1, hx2⟩ := hx
  have habs : |x| ≤ 1 := abs_le.mpr ⟨hx1, hx2⟩
  have hsq : x ^ 2 ≤ 1 := by nlinarith [abs_nonneg x, le_abs_self x, neg_abs_le x]
  have hroot : Real.sqrt (1 - x ^ 2) ≤ 1 := by
    have h1 : Real.sqrt (1 - x ^ 2) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg x])
    rwa [Real.sqrt_one] at h1
  have hpi : (0 : ℝ) < π := Real.pi_pos
  have hbase := hphase x ⟨hx1, hx2⟩
  have hEs : 0 ≤ Real.sqrt E := Real.sqrt_nonneg E
  have hstep : |phase x - arccos x| ≤ κ * Real.sqrt E := by
    refine hbase.trans ?_
    calc κ * Real.sqrt E * Real.sqrt (1 - x ^ 2) ≤ κ * Real.sqrt E * 1 :=
          mul_le_mul_of_nonneg_left hroot (by positivity)
      _ = κ * Real.sqrt E := by ring
  have hrw : cdf x - arccos x / π = (phase x - arccos x) / π := by
    rw [hlaw x]; ring
  rw [hrw, abs_div, abs_of_pos hpi, div_le_iff₀ hpi]
  calc |phase x - arccos x| ≤ κ * Real.sqrt E := hstep
    _ = κ / π * Real.sqrt E * π := by field_simp

/-! ### `eq:arcsine-limit` -/

/-- A real-valued upper tail converging to `arccos x/π` converges as an `ℝ≥0∞`-valued one to
the arcsine law's, since the measure is finite and `arcsineProb (Ici x) = ofReal(arccos x/π)`. -/
theorem tendsto_Ici_of_tendsto_toReal {ι : Type*} {l : Filter ι} {μ : ι → ProbabilityMeasure ℝ}
    {x : ℝ} (h : Tendsto (fun i => ((μ i : Measure ℝ) (Set.Ici x)).toReal) l
      (𝓝 (arccos x / π))) :
    Tendsto (fun i => ((μ i : Measure ℝ) (Set.Ici x))) l (𝓝 (arcsineProb (Set.Ici x))) := by
  have hrw : (fun i => (μ i : Measure ℝ) (Set.Ici x))
      = fun i => ENNReal.ofReal (((μ i : Measure ℝ) (Set.Ici x)).toReal) := by
    funext i
    rw [ENNReal.ofReal_toReal (measure_ne_top _ _)]
  rw [hrw, arcsineProb_Ici]
  exact ENNReal.tendsto_ofReal h

/-- The same for the open tail. -/
theorem tendsto_Ioi_of_tendsto_toReal {ι : Type*} {l : Filter ι} {μ : ι → ProbabilityMeasure ℝ}
    {x : ℝ} (h : Tendsto (fun i => ((μ i : Measure ℝ) (Set.Ioi x)).toReal) l
      (𝓝 (arccos x / π))) :
    Tendsto (fun i => ((μ i : Measure ℝ) (Set.Ioi x))) l (𝓝 (arcsineProb (Set.Ioi x))) := by
  have hrw : (fun i => (μ i : Measure ℝ) (Set.Ioi x))
      = fun i => ENNReal.ofReal (((μ i : Measure ℝ) (Set.Ioi x)).toReal) := by
    funext i
    rw [ENNReal.ofReal_toReal (measure_ne_top _ _)]
  rw [hrw, arcsineProb_Ioi]
  exact ENNReal.tendsto_ofReal h

/-- An `O(√E)` estimate with `E → 0` is convergence. -/
theorem tendsto_of_sqrt_bound {ι : Type*} {l : Filter ι} {f : ι → ℝ} {c κ : ℝ} {E : ι → ℝ}
    (hE : Tendsto E l (𝓝 0)) (hb : ∀ i, |f i - c| ≤ κ * Real.sqrt (E i)) :
    Tendsto f l (𝓝 c) := by
  have hsqrt : Tendsto (fun i => Real.sqrt (E i)) l (𝓝 0) := by
    have hc : Tendsto Real.sqrt (𝓝 (0 : ℝ)) (𝓝 (Real.sqrt 0)) :=
      (Real.continuous_sqrt.tendsto 0)
    rw [Real.sqrt_zero] at hc
    exact hc.comp hE
  have hg : Tendsto (fun i => κ * Real.sqrt (E i)) l (𝓝 0) := by
    simpa using hsqrt.const_mul κ
  have hzero : Tendsto (fun i => f i - c) l (𝓝 0) :=
    squeeze_zero_norm (fun i => by simpa [Real.norm_eq_abs] using hb i) hg
  simpa using hzero.add_const c

/-- A probability measure giving a subset full mass gives every superset full mass. -/
private theorem prob_eq_one_of_subset {ν : Measure ℝ} [IsProbabilityMeasure ν] {s t : Set ℝ}
    (hst : t ⊆ s) (ht : ν t = 1) : ν s = 1 :=
  le_antisymm prob_le_one (ht ▸ measure_mono hst)

/-- A probability measure giving a subset full mass gives its complement's subsets none. -/
private theorem prob_eq_zero_of_subset_compl {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {s t : Set ℝ} (ht : MeasurableSet t) (ht1 : ν t = 1) (hd : s ⊆ tᶜ) : ν s = 0 := by
  refine measure_mono_null hd ?_
  rw [measure_compl ht (by rw [ht1]; exact ENNReal.one_ne_top), measure_univ, ht1, tsub_self]

/-- **`eq:arcsine-limit`.**  A family of probability measures carried by `[-1,1]` whose
distribution functions satisfy `eq:mobius-cdf-estimate` — both tails within `κ√E` of
`arccos x/π` — with `E → 0` converges in distribution to the arcsine law.

Outside `[-1,1]` nothing is assumed and nothing is needed: `arccos` is constant there, at `π`
below `-1` and at `0` above `1`, and the support hypothesis pins both tails to the same
constants. -/
theorem tendsto_arcsine_of_cdf_estimate {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {μ : ι → ProbabilityMeasure ℝ} {E : ι → ℝ} {κ : ℝ}
    (hE : Tendsto E l (𝓝 0))
    (hsupp : ∀ i, (μ i : Measure ℝ) (Set.Icc (-1 : ℝ) 1) = 1)
    (hIci : ∀ x ∈ Set.Icc (-1 : ℝ) 1, ∀ i,
      |((μ i : Measure ℝ) (Set.Ici x)).toReal - arccos x / π| ≤ κ * Real.sqrt (E i))
    (hIoi : ∀ x ∈ Set.Icc (-1 : ℝ) 1, ∀ i,
      |((μ i : Measure ℝ) (Set.Ioi x)).toReal - arccos x / π| ≤ κ * Real.sqrt (E i)) :
    Tendsto μ l (𝓝 arcsineProbMeasure) := by
  have hmemIcc : ∀ y : ℝ, -1 ≤ y → y ≤ 1 → y ∈ Set.Icc (-1 : ℝ) 1 := fun y h1 h2 => ⟨h1, h2⟩
  refine tendsto_arcsine_of_tendsto_tail (fun x => ?_) (fun x => ?_)
  · rcases lt_trichotomy x (-1 : ℝ) with hlt | heq | hgt
    · have hsub : Set.Icc (-1 : ℝ) 1 ⊆ Set.Ioi x := by
        intro y hy
        exact lt_of_lt_of_le hlt hy.1
      have hfull : ∀ i, (μ i : Measure ℝ) (Set.Ioi x) = 1 :=
        fun i => prob_eq_one_of_subset hsub (hsupp i)
      have harc : arcsineProb (Set.Ioi x) = 1 := by
        rw [arcsineProb_Ioi, Real.arccos_eq_pi.2 hlt.le, div_self Real.pi_ne_zero,
          ENNReal.ofReal_one]
      simp only [hfull, harc]
      exact tendsto_const_nhds
    · exact tendsto_Ioi_of_tendsto_toReal (tendsto_of_sqrt_bound (κ := κ) hE
        (hIoi x (hmemIcc x heq.ge (by rw [heq]; norm_num))))
    · rcases le_or_gt x 1 with hle | hgt1
      · exact tendsto_Ioi_of_tendsto_toReal
          (tendsto_of_sqrt_bound hE (hIoi x (hmemIcc x hgt.le hle)))
      · have hcompl : Set.Ioi x ⊆ (Set.Icc (-1 : ℝ) 1)ᶜ := by
          intro y hy hy2
          exact absurd (le_trans hy2.2 hgt1.le) (not_le.mpr hy)
        have hzero : ∀ i, (μ i : Measure ℝ) (Set.Ioi x) = 0 :=
          fun i => prob_eq_zero_of_subset_compl measurableSet_Icc (hsupp i) hcompl
        have harc : arcsineProb (Set.Ioi x) = 0 := by
          rw [arcsineProb_Ioi, Real.arccos_eq_zero.2 hgt1.le, zero_div, ENNReal.ofReal_zero]
        simp only [hzero, harc]
        exact tendsto_const_nhds
  · rcases lt_trichotomy x (-1 : ℝ) with hlt | heq | hgt
    · have hsub : Set.Icc (-1 : ℝ) 1 ⊆ Set.Ici x := by
        intro y hy
        exact le_trans hlt.le hy.1
      have hfull : ∀ i, (μ i : Measure ℝ) (Set.Ici x) = 1 :=
        fun i => prob_eq_one_of_subset hsub (hsupp i)
      have harc : arcsineProb (Set.Ici x) = 1 := by
        rw [arcsineProb_Ici, Real.arccos_eq_pi.2 hlt.le, div_self Real.pi_ne_zero,
          ENNReal.ofReal_one]
      simp only [hfull, harc]
      exact tendsto_const_nhds
    · exact tendsto_Ici_of_tendsto_toReal (tendsto_of_sqrt_bound (κ := κ) hE
        (hIci x (hmemIcc x heq.ge (by rw [heq]; norm_num))))
    · rcases le_or_gt x 1 with hle | hgt1
      · exact tendsto_Ici_of_tendsto_toReal
          (tendsto_of_sqrt_bound hE (hIci x (hmemIcc x hgt.le hle)))
      · have hcompl : Set.Ici x ⊆ (Set.Icc (-1 : ℝ) 1)ᶜ := by
          intro y hy hy2
          have hxy : x ≤ y := hy
          linarith [hy2.2]
        have hzero : ∀ i, (μ i : Measure ℝ) (Set.Ici x) = 0 :=
          fun i => prob_eq_zero_of_subset_compl measurableSet_Icc (hsupp i) hcompl
        have harc : arcsineProb (Set.Ici x) = 0 := by
          rw [arcsineProb_Ici, Real.arccos_eq_zero.2 hgt1.le, zero_div, ENNReal.ofReal_zero]
        simp only [hzero, harc]
        exact tendsto_const_nhds

/-! ### The radius half of `eq:critical-escape` -/

/-- **The radius asymptotic of `eq:critical-escape`.**  `eq:mobius-p0-r` writes
`r² = α₁β₁E + (1-E)E_AE_C`, and the second term is at most `E²/4` on the slice, so
`|r² - α₁β₁E| ≤ E²`: the radius is `α₁β₁E` to leading order, independent of how the residual
mass splits between `E_A` and `E_C`.  With `α₁ → α_*` and `β₁ → β_*` this is
`r² ∼ α_*β_*E`. -/
theorem radiusSq_asymptotic {α₁ β₁ EA EC : ℝ} (hEA : 0 ≤ EA) (hEC : 0 ≤ EC)
    (hE1 : EA + EC ≤ 1) :
    |(α₁ * β₁ * (EA + EC) + (1 - (EA + EC)) * EA * EC) - α₁ * β₁ * (EA + EC)|
      ≤ (EA + EC) ^ 2 := by
  have hE : 0 ≤ EA + EC := by linarith
  have hprod : EA * EC ≤ (EA + EC) ^ 2 := by nlinarith
  have hle : (1 - (EA + EC)) * (EA * EC) ≤ (EA + EC) ^ 2 := by nlinarith
  have hge : 0 ≤ (1 - (EA + EC)) * (EA * EC) := by
    have : 0 ≤ 1 - (EA + EC) := by linarith
    positivity
  rw [show (α₁ * β₁ * (EA + EC) + (1 - (EA + EC)) * EA * EC) - α₁ * β₁ * (EA + EC)
      = (1 - (EA + EC)) * (EA * EC) by ring, abs_of_nonneg hge]
  exact hle

end NewtonBoundary
