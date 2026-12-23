import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Orthogonality
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Analysis.SpecificLimits.Basic
import NewtonBoundary.Mobius

/-!
# The arcsine law of the unfolded band

Formalizes `shields-2026-toeplitz-newton-boundary.tex`, §4 «M\"obius collapse and the
point-to-band opening» (`sec:mobius-opening`), `thm:chebyshev-unfolding` (`eq:Cheb-roots`,
`eq:arcsine`) and the upper-tail function of `eq:mobius-cdf-estimate`.

The arcsine measure is already in Mathlib: it is `Polynomial.Chebyshev.measureT`, the
orthogonality weight `(1 - x²)^{-1/2}` on `(-1, 1]`, whose total mass is `π`.  It is therefore
not redefined here; `arcsineProb` is `measureT` divided by `π`.

Proved here:

* `measureT_univ`, `IsProbabilityMeasure arcsineProb` — the normalization `π`.
* `arcsineProb_Icc` — the arcsine distribution function `arcsineProb [x, 1] = arccos x / π`
  for `-1 ≤ x ≤ 1`, with `arcsineProb_Ici`, `arcsineProb_Ioi`, `arcsineProb_Ioo` for the other
  interval shapes.  The integral `∫ (1 - x²)^{-1/2}` is evaluated in
  `integral_inv_sqrt_one_sub_sq` from the fundamental theorem of calculus, the endpoint
  singularity being handled by the one-sided form.
* `nodeCountGe_eq`, `nodeCountGt_eq` — the exact count of the nodes `cos(jπ/n)`, `1 ≤ j ≤ n-1`,
  at or above a level: `min (n-1) ⌊n arccos x / π⌋` and `min n ⌈n arccos x / π⌉ - 1`.  These are
  identities valid for every real `x` and every `n`, proved by elementary counting through the
  strict antitonicity of `cos` on `[0, π]`.
* `tendsto_nodeCountGe`, `tendsto_nodeCountGt` — `eq:arcsine` as convergence of the empirical
  distribution function: the proportion of the `n-1` nodes at or above `x` tends to
  `arccos x / π`.  This is the upper-tail function of `eq:mobius-cdf-estimate`.
* `tendsto_nodeProb` — `eq:arcsine` as weak convergence, `nodeProb → arcsineProbMeasure` in
  distribution, obtained from the interval limits by portmanteau on the π-system of bounded
  open intervals.
* `integral_arcsineProb_affine`, `integral_arcsineProb_eps` — `eq:arcsine` in the paper's
  coordinates.  The density claim is proved in integral form: for `h > 0`,
  `∫ f(m + h x) darcsineProb(x) = ∫_{m-h}^{m+h} f(p) · (π √(h² - (p - m)²))⁻¹ dp`, which is
  the assertion that the image of `arcsineProb` under `x ↦ m + h x` has the density
  `1_{[m-h, m+h]}(p) / (π √(h² - (p - m)²))`.  The image measure itself is computed on
  intervals in `map_arcsineProb_Icc`.
* `arcsine_band_eps` — the band `[m_ε - h_ε, m_ε + h_ε]` is `[p_{ε,-}, p_{ε,+}]` of
  `eq:eps-band`, by `Mobius.eps_band`.
* `rootCount_eq`, `tendsto_rootCount`, `map_nodeMeasure_apply`, `tendsto_nodeProb_map`,
  `tendsto_nodeProb_map_eps` — the same limit for the roots `eq:Cheb-roots` themselves,
  `ρ_{n,j}^{(ε)} = m_ε + h_ε cos(jπ/n)`, whose empirical law is the image of the node law
  under `x ↦ m_ε + h_ε x`.

**Scope.** What is proved is the arcsine law of the explicit Chebyshev family: the roots
`eq:Cheb-roots` of `eq:Cheb-Q` are given in closed form, so the limit law is a statement about
`cos(jπ/n)` and no asymptotics of Toeplitz minors enter.  `eq:arcsine-limit` of
`thm:square-root-opening` is the corresponding statement for a general symbol, and it rests on
`lem:mobius-quadratic-packet`, which is not formalized; nothing here bears on that case.  The
generating-function step of `thm:chebyshev-unfolding` — that `Q_{n,ε}` is the rank-one
staircase polynomial of the pencil — is likewise outside this file, as is the phase estimate
`eq:mobius-root-phase-estimate`.

Sorry-free.
-/

namespace NewtonBoundary

open MeasureTheory Filter Topology Real
open Polynomial.Chebyshev
open scoped ENNReal NNReal

/-- The arcsine probability law on `(-1, 1]`. -/
noncomputable def arcsineProb : Measure ℝ := (ENNReal.ofReal π)⁻¹ • measureT

/-- Mathlib's `measureT` with its density written through `ENNReal.ofReal`. -/
theorem measureT_eq : measureT
    = (volume.withDensity fun y : ℝ => ENNReal.ofReal ((Real.sqrt (1 - y ^ 2))⁻¹)).restrict
        (Set.Ioc (-1) 1) := by
  rw [measureT]
  refine congrArg (Measure.restrict · _) (congrArg _ (funext fun y => ?_))
  rw [ENNReal.ofReal_eq_coe_nnreal (by positivity : (0 : ℝ) ≤ (Real.sqrt (1 - y ^ 2))⁻¹)]
  exact congrArg _ (NNReal.coe_injective (Real.sqrt_inv _))

/-- Mathlib's Chebyshev weight has total mass `π`. -/
theorem measureT_univ : measureT Set.univ = ENNReal.ofReal π := by
  have hint : Integrable (fun _ : ℝ => (1 : ℝ)) measureT :=
    integrable_measureT continuousOn_const
  have hfin : IsFiniteMeasure measureT := by
    rcases integrable_const_iff.1 hint with h | h
    · exact absurd h one_ne_zero
    · exact h
  have h1 : ∫ _x : ℝ, (1 : ℝ) ∂measureT = π := by
    rw [integral_measureT_eq_integral_cos]; simp
  rw [integral_const, smul_eq_mul, mul_one] at h1
  rw [← h1, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]

instance isFiniteMeasure_measureT : IsFiniteMeasure measureT :=
  ⟨by rw [measureT_univ]; exact ENNReal.ofReal_lt_top⟩

/-- The Chebyshev weight is absolutely continuous, so it charges no point. -/
theorem measureT_singleton (x : ℝ) : measureT {x} = 0 := by
  rw [measureT_eq, Measure.restrict_apply (measurableSet_singleton x),
    withDensity_apply _ ((measurableSet_singleton x).inter measurableSet_Ioc)]
  exact setLIntegral_measure_zero _ _ (measure_mono_null Set.inter_subset_left (by simp))

instance : IsProbabilityMeasure arcsineProb := by
  constructor
  rw [arcsineProb, Measure.smul_apply, measureT_univ, smul_eq_mul,
    ENNReal.inv_mul_cancel (by simpa using pi_pos) ENNReal.ofReal_ne_top]

/-- `∫ dy/√(1-y²)` from `x` to `1` is `arccos x`. -/
theorem integral_inv_sqrt_one_sub_sq {x : ℝ} (hx₁ : -1 ≤ x) (hx₂ : x ≤ 1) :
    ∫ y in x..1, (Real.sqrt (1 - y ^ 2))⁻¹ = arccos x := by
  have hsub : Set.uIcc x 1 ⊆ Set.uIcc (-1 : ℝ) 1 := by
    rw [Set.uIcc_of_le hx₂, Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    exact Set.Icc_subset_Icc hx₁ le_rfl
  have hint : IntervalIntegrable (fun y : ℝ => (Real.sqrt (1 - y ^ 2))⁻¹) volume x 1 := by
    have h := intervalIntegrable_sqrt_one_sub_sq_inv.mono_set hsub
    simpa [Real.sqrt_inv] using h
  have hderiv : ∀ y ∈ Set.Ioo x 1,
      HasDerivWithinAt (fun y : ℝ => -arccos y) ((Real.sqrt (1 - y ^ 2))⁻¹) (Set.Ioi y) y := by
    intro y hy
    have h1 : y ≠ -1 := by
      have : (-1 : ℝ) < y := lt_of_le_of_lt hx₁ hy.1
      exact ne_of_gt this
    have h2 : y ≠ 1 := ne_of_lt hy.2
    have h := ((hasDerivAt_arccos h1 h2).neg).hasDerivWithinAt (s := Set.Ioi y)
    have he : -(-(1 / Real.sqrt (1 - y ^ 2))) = (Real.sqrt (1 - y ^ 2))⁻¹ := by
      rw [neg_neg, one_div]
    rwa [he] at h
  have key := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hx₂
    continuous_arccos.neg.continuousOn hderiv hint
  simpa using key

/-- The upper tail of the Chebyshev weight, `eq:mobius-cdf-estimate` before normalization. -/
theorem measureT_Icc {x : ℝ} (hx₁ : -1 ≤ x) (hx₂ : x ≤ 1) :
    measureT (Set.Icc x 1) = ENNReal.ofReal (arccos x) := by
  have hinter : Set.Ioc x 1 ∩ Set.Ioc (-1 : ℝ) 1 = Set.Ioc x 1 :=
    Set.inter_eq_left.2 (Set.Ioc_subset_Ioc_left hx₁)
  have hnn : ∀ y : ℝ, (0 : ℝ) ≤ (Real.sqrt (1 - y ^ 2))⁻¹ := fun y => by positivity
  have hintOn : IntegrableOn (fun y : ℝ => (Real.sqrt (1 - y ^ 2))⁻¹) (Set.Ioc x 1) volume := by
    have hsub : Set.uIcc x 1 ⊆ Set.uIcc (-1 : ℝ) 1 := by
      rw [Set.uIcc_of_le hx₂, Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
      exact Set.Icc_subset_Icc hx₁ le_rfl
    have h := intervalIntegrable_sqrt_one_sub_sq_inv.mono_set hsub
    rw [intervalIntegrable_iff, Set.uIoc_of_le hx₂] at h
    simpa [Real.sqrt_inv] using h
  have hlint : ∫⁻ y in Set.Ioc x 1, ENNReal.ofReal ((Real.sqrt (1 - y ^ 2))⁻¹)
      = ENNReal.ofReal (∫ y in Set.Ioc x 1, (Real.sqrt (1 - y ^ 2))⁻¹) :=
    (ofReal_integral_eq_lintegral_ofReal hintOn (Filter.Eventually.of_forall hnn)).symm
  have hIoc : measureT (Set.Ioc x 1) = ENNReal.ofReal (arccos x) := by
    rw [measureT_eq, Measure.restrict_apply measurableSet_Ioc, hinter,
      withDensity_apply _ measurableSet_Ioc, hlint,
      ← intervalIntegral.integral_of_le hx₂, integral_inv_sqrt_one_sub_sq hx₁ hx₂]
  have hae : Set.Icc x 1 =ᵐ[measureT] Set.Ioc x 1 := by
    rw [MeasureTheory.ae_eq_set]
    refine ⟨measure_mono_null (fun y hy => ?_) (measureT_singleton x), ?_⟩
    · obtain ⟨hmem, hnot⟩ := hy
      obtain ⟨h1, h2⟩ := Set.mem_Icc.1 hmem
      rcases eq_or_lt_of_le h1 with h | h
      · exact h.symm
      · exact absurd (Set.mem_Ioc.2 ⟨h, h2⟩) hnot
    · simp [Set.sdiff_eq_empty.2 Set.Ioc_subset_Icc_self]
  rw [measure_congr hae, hIoc]

/-- `eq:mobius-cdf-estimate`: the arcsine law's upper-tail function is `arccos x / π`. -/
theorem arcsineProb_Icc {x : ℝ} (hx₁ : -1 ≤ x) (hx₂ : x ≤ 1) :
    arcsineProb (Set.Icc x 1) = ENNReal.ofReal (arccos x / π) := by
  rw [arcsineProb, Measure.smul_apply, measureT_Icc hx₁ hx₂, smul_eq_mul,
    ENNReal.ofReal_div_of_pos pi_pos, ENNReal.div_eq_inv_mul]

/-! ### Counting the Chebyshev nodes -/

/-- On `(0, π]` the node `cos θ` lies at or above `x` exactly when `θ ≤ arccos x`.  No bound on
`x` is needed: outside `[-1, 1]` both sides are decided by `arccos x ∈ {0, π}`. -/
theorem le_cos_iff_le_arccos {x θ : ℝ} (hθ₀ : 0 < θ) (hθπ : θ ≤ π) :
    x ≤ Real.cos θ ↔ θ ≤ arccos x := by
  rcases lt_or_ge x (-1) with hx | hx
  · simp only [arccos_of_le_neg_one hx.le, hθπ, iff_true]
    exact hx.le.trans (neg_one_le_cos θ)
  rcases le_or_gt x 1 with hx₁ | hx₁
  · constructor
    · intro h
      have h' := arccos_le_arccos h
      rwa [arccos_cos hθ₀.le hθπ] at h'
    · intro h
      have h' := cos_le_cos_of_nonneg_of_le_pi hθ₀.le (arccos_le_pi x) h
      rwa [cos_arccos hx hx₁] at h'
  · simp only [arccos_of_one_le hx₁.le, not_le.2 hθ₀, iff_false, not_le]
    exact (cos_le_one θ).trans_lt hx₁

/-- On `(0, π)` the node `cos θ` lies strictly above `x` exactly when `θ < arccos x`. -/
theorem lt_cos_iff_lt_arccos {x θ : ℝ} (hθ₀ : 0 < θ) (hθπ : θ < π) :
    x < Real.cos θ ↔ θ < arccos x := by
  rcases lt_or_ge x (-1) with hx | hx
  · simp only [arccos_of_le_neg_one hx.le, hθπ, iff_true]
    exact hx.trans_le (neg_one_le_cos θ)
  rcases le_or_gt x 1 with hx₁ | hx₁
  · constructor
    · intro h
      have h' := arccos_lt_arccos hx h (cos_le_one θ)
      rwa [arccos_cos hθ₀.le hθπ.le] at h'
    · intro h
      have h' := strictAntiOn_cos ⟨hθ₀.le, hθπ.le⟩ ⟨arccos_nonneg x, arccos_le_pi x⟩ h
      rwa [cos_arccos hx hx₁] at h'
  · simp only [arccos_of_one_le hx₁.le, not_lt.2 hθ₀.le, iff_false, not_lt]
    exact (cos_le_one θ).trans hx₁.le

/-- The number of Chebyshev nodes `eq:Cheb-roots` of order `n`, normalized to `[-1, 1]`, at or
above `x`. -/
noncomputable def nodeCountGe (n : ℕ) (x : ℝ) : ℕ :=
  (Finset.filter (fun j : ℕ => x ≤ Real.cos ((j : ℝ) * π / (n : ℝ))) (Finset.Ioo 0 n)).card

/-- The number of normalized Chebyshev nodes of order `n` strictly above `x`. -/
noncomputable def nodeCountGt (n : ℕ) (x : ℝ) : ℕ :=
  (Finset.filter (fun j : ℕ => x < Real.cos ((j : ℝ) * π / (n : ℝ))) (Finset.Ioo 0 n)).card

/-- The node angles `jπ/n` for `1 ≤ j ≤ n-1` lie in `(0, π)`. -/
theorem node_angle_mem {n j : ℕ} (hj : j ∈ Finset.Ioo 0 n) :
    0 < (j : ℝ) * π / n ∧ (j : ℝ) * π / n < π := by
  rw [Finset.mem_Ioo] at hj
  have hnpos : (0 : ℝ) < n := by exact_mod_cast Nat.lt_of_lt_of_le hj.1 hj.2.le
  have hj0 : (0 : ℝ) < j := by exact_mod_cast hj.1
  have hjn : (j : ℝ) < n := by exact_mod_cast hj.2
  refine ⟨by positivity, ?_⟩
  rw [div_lt_iff₀ hnpos]
  nlinarith [pi_pos]

/-- The counting identity behind `eq:arcsine`: exactly `min (n-1) ⌊n arccos x / π⌋` of the `n-1`
nodes lie at or above `x`, because `cos` is decreasing on `[0, π]`. -/
theorem nodeCountGe_eq (n : ℕ) (x : ℝ) :
    nodeCountGe n x = min (n - 1) ⌊(n : ℝ) * arccos x / π⌋₊ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [nodeCountGe]
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hy : (0 : ℝ) ≤ (n : ℝ) * arccos x / π := by
    have := arccos_nonneg x
    positivity
  have hfilter : ∀ j ∈ Finset.Ioo 0 n,
      (x ≤ Real.cos ((j : ℝ) * π / (n : ℝ)) ↔ j ≤ ⌊(n : ℝ) * arccos x / π⌋₊) := by
    intro j hj
    obtain ⟨hθ₀, hθπ⟩ := node_angle_mem hj
    rw [le_cos_iff_le_arccos hθ₀ hθπ.le, Nat.le_floor_iff hy, div_le_iff₀ hnpos,
      le_div_iff₀ pi_pos]
    constructor <;> intro h <;> nlinarith
  have hset : Finset.filter (fun j : ℕ => x ≤ Real.cos ((j : ℝ) * π / (n : ℝ))) (Finset.Ioo 0 n)
      = Finset.Ioc 0 (min (n - 1) ⌊(n : ℝ) * arccos x / π⌋₊) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_Ioo, Finset.mem_Ioc, le_min_iff]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨h1, by omega, (hfilter j (Finset.mem_Ioo.2 ⟨h1, h2⟩)).1 h3⟩
    · rintro ⟨h1, hle1, hle2⟩
      have h2 : j < n := by omega
      exact ⟨⟨h1, h2⟩, (hfilter j (Finset.mem_Ioo.2 ⟨h1, h2⟩)).2 hle2⟩
  rw [nodeCountGe, hset]
  simp

/-- The strict counterpart of `nodeCountGe_eq`. -/
theorem nodeCountGt_eq (n : ℕ) (x : ℝ) :
    nodeCountGt n x = min n ⌈(n : ℝ) * arccos x / π⌉₊ - 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [nodeCountGt]
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hfilter : ∀ j ∈ Finset.Ioo 0 n,
      (x < Real.cos ((j : ℝ) * π / (n : ℝ)) ↔ j < ⌈(n : ℝ) * arccos x / π⌉₊) := by
    intro j hj
    obtain ⟨hθ₀, hθπ⟩ := node_angle_mem hj
    rw [lt_cos_iff_lt_arccos hθ₀ hθπ, Nat.lt_ceil, div_lt_iff₀ hnpos, lt_div_iff₀ pi_pos]
    constructor <;> intro h <;> nlinarith
  have hset : Finset.filter (fun j : ℕ => x < Real.cos ((j : ℝ) * π / (n : ℝ))) (Finset.Ioo 0 n)
      = Finset.Ioo 0 (min n ⌈(n : ℝ) * arccos x / π⌉₊) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_Ioo, lt_min_iff]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨h1, h2, (hfilter j (Finset.mem_Ioo.2 ⟨h1, h2⟩)).1 h3⟩
    · rintro ⟨h1, h2, h3⟩
      exact ⟨⟨h1, h2⟩, (hfilter j (Finset.mem_Ioo.2 ⟨h1, h2⟩)).2 h3⟩
  rw [nodeCountGt, hset]
  simp

/-! ### The empirical law of the nodes -/

/-- A count sandwiched between `n c - 1` and `n c`, divided by the node total `n - 1`, converges
to `c`. -/
theorem tendsto_count_div {c : ℝ} {C : ℕ → ℕ} (hlb : ∀ n : ℕ, (n : ℝ) * c - 1 ≤ (C n : ℝ))
    (hub : ∀ n : ℕ, (C n : ℝ) ≤ (n : ℝ) * c) :
    Tendsto (fun n : ℕ => (C n : ℝ) / ((n : ℝ) - 1)) atTop (𝓝 c) := by
  have hn : Tendsto (fun n : ℕ => (n : ℝ) - 1) atTop atTop := by
    simpa [sub_eq_add_neg] using
      Filter.tendsto_atTop_add_const_right atTop (-1 : ℝ) tendsto_natCast_atTop_atTop
  have hlow : Tendsto (fun n : ℕ => c + (c - 1) / ((n : ℝ) - 1)) atTop (𝓝 c) := by
    simpa using tendsto_const_nhds.add (hn.const_div_atTop (c - 1))
  have hhigh : Tendsto (fun n : ℕ => c + c / ((n : ℝ) - 1)) atTop (𝓝 c) := by
    simpa using tendsto_const_nhds.add (hn.const_div_atTop c)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hhigh ?_ ?_
  · filter_upwards [eventually_ge_atTop 2] with n hn2
    have hpos : (0 : ℝ) < (n : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
      linarith
    have heq : c + (c - 1) / ((n : ℝ) - 1) = ((n : ℝ) * c - 1) / ((n : ℝ) - 1) := by
      field_simp; ring
    rw [heq]
    gcongr
    exact hlb n
  · filter_upwards [eventually_ge_atTop 2] with n hn2
    have hpos : (0 : ℝ) < (n : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
      linarith
    have heq : c + c / ((n : ℝ) - 1) = ((n : ℝ) * c) / ((n : ℝ) - 1) := by
      field_simp; ring
    rw [heq]
    gcongr
    exact hub n

/-- The node scale `n arccos x / π` is nonnegative and at most `n`. -/
theorem node_scale_bounds (n : ℕ) (x : ℝ) :
    0 ≤ (n : ℝ) * arccos x / π ∧ (n : ℝ) * arccos x / π ≤ n := by
  have h0 : 0 ≤ arccos x := arccos_nonneg x
  have h1 : arccos x ≤ π := arccos_le_pi x
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  refine ⟨by positivity, ?_⟩
  rw [div_le_iff₀ pi_pos]
  nlinarith

/-- `eq:arcsine` as a limit of counts: the proportion of the `n-1` Chebyshev nodes at or above
`x` tends to `arccos x / π`. -/
theorem tendsto_nodeCountGe (x : ℝ) :
    Tendsto (fun n : ℕ => (nodeCountGe n x : ℝ) / ((n : ℝ) - 1)) atTop
      (𝓝 (arccos x / π)) := by
  refine tendsto_count_div (C := fun n => nodeCountGe n x) (fun n => ?_) (fun n => ?_)
  · obtain ⟨hy0, hyn⟩ := node_scale_bounds n x
    have hmul : (n : ℝ) * (arccos x / π) = (n : ℝ) * arccos x / π := by ring
    rw [hmul, nodeCountGe_eq]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp only [Nat.cast_zero, zero_mul, zero_div] at hy0 hyn ⊢
      simp
    have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      have : (1 : ℕ) ≤ n := hn
      push_cast [Nat.cast_sub this]
      ring
    rcases le_total ((n - 1 : ℕ) : ℕ) ⌊(n : ℝ) * arccos x / π⌋₊ with h | h
    · rw [min_eq_left h, hcast]; linarith
    · rw [min_eq_right h]
      have := Nat.lt_floor_add_one ((n : ℝ) * arccos x / π)
      have hle : ((⌊(n : ℝ) * arccos x / π⌋₊ : ℕ) : ℝ) + 1
          > (n : ℝ) * arccos x / π := this
      linarith
  · obtain ⟨hy0, hyn⟩ := node_scale_bounds n x
    have hmul : (n : ℝ) * (arccos x / π) = (n : ℝ) * arccos x / π := by ring
    rw [hmul, nodeCountGe_eq]
    have h1 : (min (n - 1) ⌊(n : ℝ) * arccos x / π⌋₊ : ℕ) ≤ ⌊(n : ℝ) * arccos x / π⌋₊ :=
      min_le_right _ _
    have h2 : ((min (n - 1) ⌊(n : ℝ) * arccos x / π⌋₊ : ℕ) : ℝ)
        ≤ (⌊(n : ℝ) * arccos x / π⌋₊ : ℝ) := by exact_mod_cast h1
    exact h2.trans (Nat.floor_le hy0)

/-- The strict counterpart of `tendsto_nodeCountGe`. -/
theorem tendsto_nodeCountGt (x : ℝ) :
    Tendsto (fun n : ℕ => (nodeCountGt n x : ℝ) / ((n : ℝ) - 1)) atTop
      (𝓝 (arccos x / π)) := by
  have hmul : ∀ n : ℕ, (n : ℝ) * (arccos x / π) = (n : ℝ) * arccos x / π := fun n => by ring
  refine tendsto_count_div (C := fun n => nodeCountGt n x) (fun n => ?_) (fun n => ?_)
  · obtain ⟨hy0, hyn⟩ := node_scale_bounds n x
    rw [hmul n, nodeCountGt_eq]
    set y : ℝ := (n : ℝ) * arccos x / π with hydef
    set M : ℕ := min n ⌈y⌉₊ with hMdef
    have hyM : y ≤ (M : ℝ) := by
      rw [hMdef]
      rcases le_total n ⌈y⌉₊ with h | h
      · rw [min_eq_left h]; exact hyn
      · rw [min_eq_right h]; exact Nat.le_ceil y
    rcases Nat.eq_zero_or_pos M with hM0 | hM1
    · rw [hM0] at hyM ⊢
      simp only [Nat.cast_zero, Nat.zero_sub] at hyM ⊢
      linarith
    · have hcast : ((M - 1 : ℕ) : ℝ) = (M : ℝ) - 1 := by
        rw [Nat.cast_sub hM1]; push_cast; ring
      rw [hcast]; linarith
  · obtain ⟨hy0, hyn⟩ := node_scale_bounds n x
    rw [hmul n, nodeCountGt_eq]
    set y : ℝ := (n : ℝ) * arccos x / π with hydef
    set M : ℕ := min n ⌈y⌉₊ with hMdef
    have hMc : (M : ℝ) ≤ (⌈y⌉₊ : ℝ) := by
      rw [hMdef]; exact_mod_cast min_le_right n ⌈y⌉₊
    rcases Nat.eq_zero_or_pos M with hM0 | hM1
    · rw [hM0]; simpa using hy0
    · have hcast : ((M - 1 : ℕ) : ℝ) = (M : ℝ) - 1 := by
        rw [Nat.cast_sub hM1]; push_cast; ring
      have hceil := Nat.ceil_lt_add_one hy0
      rw [hcast]; linarith

/-! ### `eq:arcsine` in the paper's affine coordinates -/

/-- The affine map `x ↦ m + h x` of `eq:Cheb-roots`. -/
noncomputable def bandMap (m h : ℝ) : ℝ → ℝ := fun x => m + h * x

/-- `bandMap` is measurable, so it pushes measures forward. -/
theorem measurable_bandMap (m h : ℝ) : Measurable (bandMap m h) := by
  unfold bandMap; fun_prop

/-- The band half-width at `p = m + h x` is `h √(1 - x²)`. -/
theorem sqrt_band {h : ℝ} (hh : 0 < h) (x : ℝ) :
    Real.sqrt (h ^ 2 - (h * x) ^ 2) = h * Real.sqrt (1 - x ^ 2) := by
  rw [show h ^ 2 - (h * x) ^ 2 = h ^ 2 * (1 - x ^ 2) by ring, Real.sqrt_mul (sq_nonneg h),
    Real.sqrt_sq hh.le]

/-- `eq:arcsine` in integral form: the image of `arcsineProb` under `x ↦ m + h x` integrates a
function against the density `1/(π √(h² - (p - m)²))` over the band `[m - h, m + h]`. -/
theorem integral_arcsineProb_affine {m h : ℝ} (hh : 0 < h) (f : ℝ → ℝ) :
    ∫ x, f (m + h * x) ∂arcsineProb
      = ∫ p in (m - h)..(m + h), f p * (π * Real.sqrt (h ^ 2 - (p - m) ^ 2))⁻¹ := by
  set F : ℝ → ℝ := fun p => f p * (Real.sqrt (h ^ 2 - (p - m) ^ 2))⁻¹ with hF
  have hstep : ∀ x : ℝ, f (m + h * x) * (Real.sqrt (1 - x ^ 2))⁻¹ = h * F (m + h * x) := by
    intro x
    simp only [hF, add_sub_cancel_left, sqrt_band hh, mul_inv]
    rw [show h * (f (m + h * x) * (h⁻¹ * (Real.sqrt (1 - x ^ 2))⁻¹))
        = h * h⁻¹ * (f (m + h * x) * (Real.sqrt (1 - x ^ 2))⁻¹) by ring,
      mul_inv_cancel₀ hh.ne', one_mul]
  have h1 : ∫ x, f (m + h * x) ∂arcsineProb = π⁻¹ * ∫ x, f (m + h * x) ∂measureT := by
    rw [arcsineProb, integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_ofReal pi_pos.le,
      smul_eq_mul]
  have hcancel : ∀ X : ℝ, π⁻¹ * (h * (h⁻¹ * X)) = π⁻¹ * X := by
    intro X
    rw [show h * (h⁻¹ * X) = h * h⁻¹ * X by ring, mul_inv_cancel₀ hh.ne', one_mul]
  rw [h1, integral_measureT]
  simp only [Real.sqrt_inv]
  rw [intervalIntegral.integral_congr (g := fun x => h * F (m + h * x)) (fun x _ => hstep x),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_add_mul F hh.ne' m,
    smul_eq_mul, hcancel,
    show m + h * (-1 : ℝ) = m - h by ring, show m + h * (1 : ℝ) = m + h by ring,
    ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr (fun q _ => ?_)
  simp only [hF, mul_inv]
  ring

/-- `eq:arcsine`: the upper-tail function of the band law.  For `p` in the band the pushforward of
`arcsineProb` charges `[p, m + h]` with mass `arccos((p - m)/h)/π`. -/
theorem map_arcsineProb_Icc {m h : ℝ} (hh : 0 < h) {p : ℝ} (h₁ : m - h ≤ p) (h₂ : p ≤ m + h) :
    (arcsineProb.map (bandMap m h)) (Set.Icc p (m + h))
      = ENNReal.ofReal (arccos ((p - m) / h) / π) := by
  have hlb : (-1 : ℝ) ≤ (p - m) / h := (le_div_iff₀ hh).2 (by linarith)
  have hub : (p - m) / h ≤ 1 := (div_le_one hh).2 (by linarith)
  have hpre : bandMap m h ⁻¹' Set.Icc p (m + h) = Set.Icc ((p - m) / h) 1 := by
    ext x
    simp only [bandMap, Set.mem_preimage, Set.mem_Icc]
    constructor
    · rintro ⟨ha, hb⟩
      exact ⟨(div_le_iff₀ hh).2 (by nlinarith), by nlinarith⟩
    · rintro ⟨ha, hb⟩
      have ha' := (div_le_iff₀ hh).1 ha
      exact ⟨by nlinarith, by nlinarith⟩
  rw [Measure.map_apply (measurable_bandMap m h) measurableSet_Icc, hpre, arcsineProb_Icc hlb hub]

/-- The Chebyshev roots `eq:Cheb-roots` at or above `p` are exactly the normalized nodes at or
above `(p - m)/h`. -/
theorem rootCount_eq {m h : ℝ} (hh : 0 < h) (n : ℕ) (p : ℝ) :
    (Finset.filter (fun j : ℕ => p ≤ m + h * Real.cos ((j : ℝ) * π / (n : ℝ)))
        (Finset.Ioo 0 n)).card = nodeCountGe n ((p - m) / h) := by
  rw [nodeCountGe]
  refine congrArg Finset.card (Finset.filter_congr (fun j _ => ?_))
  rw [div_le_iff₀ hh]
  constructor <;> intro hj <;> nlinarith

/-- `eq:arcsine` for the roots themselves: the proportion of the `n-1` roots of `eq:Cheb-Q` at or
above `p` tends to `arccos((p - m)/h)/π`, the upper tail of `map_arcsineProb_Icc`. -/
theorem tendsto_rootCount {m h : ℝ} (hh : 0 < h) (p : ℝ) :
    Tendsto (fun n : ℕ => ((Finset.filter
        (fun j : ℕ => p ≤ m + h * Real.cos ((j : ℝ) * π / (n : ℝ)))
        (Finset.Ioo 0 n)).card : ℝ) / ((n : ℝ) - 1)) atTop
      (𝓝 (arccos ((p - m) / h) / π)) := by
  simpa only [rootCount_eq hh] using tendsto_nodeCountGe ((p - m) / h)

/-- The band scale of `eq:mh-eps` is positive exactly where `thm:chebyshev-unfolding` assumes it. -/
theorem hEps_pos {α β ε : ℝ} (hα : 0 < α) (hβ : 0 < β) (hε : 0 < ε) : 0 < hEps α β ε := by
  have hs : 0 < Real.sqrt (ε * α * β) := Real.sqrt_pos.2 (by positivity)
  have hden : 0 < (α + β) * (1 + ε) := mul_pos (by linarith) (by linarith)
  rw [hEps]
  exact div_pos (by linarith) hden

/-- `eq:eps-band`: the band `[m_ε - h_ε, m_ε + h_ε]` carrying `eq:arcsine` is
`[p_{ε,-}, p_{ε,+}]`.  The endpoint values come from `eps_band`. -/
theorem arcsine_band_eps {α β ε : ℝ} (hα : 0 < α) (hβ : 0 < β) (hε : 0 ≤ ε) :
    Set.Icc (mEps α β ε - hEps α β ε) (mEps α β ε + hEps α β ε)
      = Set.Icc ((Real.sqrt β - Real.sqrt (ε * α)) ^ 2 / ((α + β) * (1 + ε)))
          ((Real.sqrt β + Real.sqrt (ε * α)) ^ 2 / ((α + β) * (1 + ε))) := by
  obtain ⟨hplus, hminus⟩ := eps_band hα hβ hε
  rw [hplus, hminus]

/-- `eq:arcsine` at the paper's parameters: the limit law of the roots of `eq:Cheb-Q` has density
`1/(π √(h_ε² - (p - m_ε)²))` on the band of `eq:eps-band`. -/
theorem integral_arcsineProb_eps {α β ε : ℝ} (hα : 0 < α) (hβ : 0 < β) (hε : 0 < ε) (f : ℝ → ℝ) :
    ∫ x, f (mEps α β ε + hEps α β ε * x) ∂arcsineProb
      = ∫ p in (mEps α β ε - hEps α β ε)..(mEps α β ε + hEps α β ε),
          f p * (π * Real.sqrt (hEps α β ε ^ 2 - (p - mEps α β ε) ^ 2))⁻¹ :=
  integral_arcsineProb_affine (hEps_pos hα hβ hε) f

/-! ### Weak convergence -/

/-- Two sets with the same trace on `(-1, 1]` carry the same `measureT` mass. -/
theorem measureT_congr_inter {s t : Set ℝ} (hs : MeasurableSet s) (ht : MeasurableSet t)
    (h : s ∩ Set.Ioc (-1 : ℝ) 1 = t ∩ Set.Ioc (-1 : ℝ) 1) : measureT s = measureT t := by
  rw [measureT_eq, Measure.restrict_apply hs, Measure.restrict_apply ht, h]

/-- The normalized form of `measureT_congr_inter`. -/
theorem arcsineProb_congr_inter {s t : Set ℝ} (hs : MeasurableSet s) (ht : MeasurableSet t)
    (h : s ∩ Set.Ioc (-1 : ℝ) 1 = t ∩ Set.Ioc (-1 : ℝ) 1) : arcsineProb s = arcsineProb t := by
  rw [arcsineProb, Measure.smul_apply, Measure.smul_apply, measureT_congr_inter hs ht h]

/-- `eq:arcsine` has a density, so it charges no point; this is what makes the endpoints of an
interval immaterial in `arcsineProb_Ioo`. -/
theorem arcsineProb_singleton (x : ℝ) : arcsineProb {x} = 0 := by
  rw [arcsineProb, Measure.smul_apply, measureT_singleton, smul_zero]

/-- The upper-tail function of `arcsineProb` on the whole line: `arccos` already carries the
truncation at `±1`. -/
theorem arcsineProb_Ici (x : ℝ) : arcsineProb (Set.Ici x) = ENNReal.ofReal (arccos x / π) := by
  rcases lt_or_ge x (-1) with hx | hx
  · have hset : Set.Ici x ∩ Set.Ioc (-1 : ℝ) 1 = Set.univ ∩ Set.Ioc (-1 : ℝ) 1 := by
      ext y
      simp only [Set.mem_inter_iff, Set.mem_Ici, Set.mem_Ioc, Set.mem_univ, true_and]
      exact ⟨fun h => h.2, fun h => ⟨by linarith [h.1], h⟩⟩
    rw [arcsineProb_congr_inter measurableSet_Ici MeasurableSet.univ hset, arcsineProb,
      Measure.smul_apply, measureT_univ, smul_eq_mul,
      ENNReal.inv_mul_cancel (by simpa using pi_pos) ENNReal.ofReal_ne_top,
      arccos_of_le_neg_one hx.le, div_self pi_ne_zero, ENNReal.ofReal_one]
  rcases le_or_gt x 1 with hx₁ | hx₁
  · have hset : Set.Ici x ∩ Set.Ioc (-1 : ℝ) 1 = Set.Icc x 1 ∩ Set.Ioc (-1 : ℝ) 1 := by
      ext y
      simp only [Set.mem_inter_iff, Set.mem_Ici, Set.mem_Icc, Set.mem_Ioc]
      exact ⟨fun h => ⟨⟨h.1, h.2.2⟩, h.2⟩, fun h => ⟨h.1.1, h.2⟩⟩
    rw [arcsineProb_congr_inter measurableSet_Ici measurableSet_Icc hset, arcsineProb_Icc hx hx₁]
  · have hset : Set.Ici x ∩ Set.Ioc (-1 : ℝ) 1 = (∅ : Set ℝ) ∩ Set.Ioc (-1 : ℝ) 1 := by
      ext y
      simp only [Set.mem_inter_iff, Set.mem_Ici, Set.mem_Ioc, Set.mem_empty_iff_false, false_and,
        iff_false, not_and, not_le]
      intro h _
      linarith
    rw [arcsineProb_congr_inter measurableSet_Ici MeasurableSet.empty hset, measure_empty,
      arccos_of_one_le hx₁.le]
    simp

/-- The open form of `arcsineProb_Ici`. -/
theorem arcsineProb_Ioi (x : ℝ) : arcsineProb (Set.Ioi x) = ENNReal.ofReal (arccos x / π) := by
  rw [← arcsineProb_Ici x]
  refine measure_congr ?_
  rw [MeasureTheory.ae_eq_set]
  refine ⟨?_, ?_⟩
  · simp [Set.sdiff_eq_empty.2 Set.Ioi_subset_Ici_self]
  · have hs : Set.Ici x \ Set.Ioi x = {x} := by
      ext y
      simp only [Set.mem_sdiff, Set.mem_Ici, Set.mem_Ioi, Set.mem_singleton_iff, not_lt]
      exact ⟨fun h => le_antisymm h.2 h.1, fun h => ⟨h.ge, h.le⟩⟩
    rw [hs]
    exact arcsineProb_singleton x

/-- The mass `arcsineProb` gives to an open interval, for every pair of reals. -/
theorem arcsineProb_Ioo (a b : ℝ) :
    arcsineProb (Set.Ioo a b) = ENNReal.ofReal ((arccos a - arccos b) / π) := by
  rcases le_or_gt b a with hab | hab
  · rw [Set.Ioo_eq_empty (by simpa using hab), measure_empty]
    have h : arccos a ≤ arccos b := arccos_le_arccos hab
    refine (ENNReal.ofReal_eq_zero.2 ?_).symm
    rw [div_nonpos_iff]
    exact Or.inr ⟨by linarith, pi_pos.le⟩
  · have hdiff : Set.Ioo a b = Set.Ioi a \ Set.Ici b := by
      ext y
      simp only [Set.mem_Ioo, Set.mem_sdiff, Set.mem_Ioi, Set.mem_Ici, not_le]
    have hmono : arccos b ≤ arccos a := arccos_le_arccos hab.le
    rw [hdiff, measure_sdiff (Set.Ici_subset_Ioi.2 hab) measurableSet_Ici.nullMeasurableSet
      (measure_ne_top _ _), arcsineProb_Ioi, arcsineProb_Ici,
      ← ENNReal.ofReal_sub _ (div_nonneg (arccos_nonneg b) pi_pos.le), sub_div]

open scoped Classical in
/-- The number of normalized Chebyshev nodes of order `n` lying in `s`. -/
noncomputable def nodeCountIn (n : ℕ) (s : Set ℝ) : ℕ :=
  (Finset.filter (fun j : ℕ => Real.cos ((j : ℝ) * π / (n : ℝ)) ∈ s) (Finset.Ioo 0 n)).card

/-- The empirical law of the `k + 1` normalized Chebyshev nodes `eq:Cheb-roots` of order
`k + 2`. -/
noncomputable def nodeMeasure (k : ℕ) : Measure ℝ :=
  ((k : ℝ≥0∞) + 1)⁻¹ • ∑ j ∈ Finset.Ioo 0 (k + 2),
    Measure.dirac (Real.cos ((j : ℝ) * π / ((k + 2 : ℕ) : ℝ)))

/-- The empirical law of the nodes is the node count divided by the node total `k + 1`. -/
theorem nodeMeasure_apply (k : ℕ) {s : Set ℝ} (hs : MeasurableSet s) :
    nodeMeasure k s = ((k : ℝ≥0∞) + 1)⁻¹ * (nodeCountIn (k + 2) s : ℝ≥0∞) := by
  classical
  rw [nodeMeasure, Measure.smul_apply, smul_eq_mul, Measure.finsetSum_apply, nodeCountIn]
  congr 1
  simp only [Measure.dirac_apply' _ hs, Set.indicator_apply, Pi.one_apply, Finset.sum_boole]

/-- Order `k + 2` has exactly `k + 1` nodes `eq:Cheb-roots`, which is the normalization. -/
instance isProbabilityMeasure_nodeMeasure (k : ℕ) : IsProbabilityMeasure (nodeMeasure k) := by
  classical
  constructor
  have hcard : nodeCountIn (k + 2) Set.univ = k + 1 := by
    rw [nodeCountIn]
    simp
  rw [nodeMeasure_apply k MeasurableSet.univ, hcard,
    show ((k + 1 : ℕ) : ℝ≥0∞) = (k : ℝ≥0∞) + 1 by push_cast; ring]
  exact ENNReal.inv_mul_cancel (by simp) (by simp)

/-- Monotonicity of the node counts in the level. -/
theorem nodeCountGe_le_nodeCountGt {a b : ℝ} (hab : a < b) (n : ℕ) :
    nodeCountGe n b ≤ nodeCountGt n a := by
  rw [nodeCountGe, nodeCountGt]
  refine Finset.card_le_card (fun j hj => ?_)
  rw [Finset.mem_filter] at hj ⊢
  exact ⟨hj.1, lt_of_lt_of_le hab hj.2⟩

/-- Counting the nodes in an interval: `#(a, b) = #(a, ∞) - #[b, ∞)`. -/
theorem nodeCountIn_Ioo {a b : ℝ} (hab : a < b) (n : ℕ) :
    nodeCountIn n (Set.Ioo a b) = nodeCountGt n a - nodeCountGe n b := by
  classical
  have hsub : Finset.filter (fun j : ℕ => b ≤ Real.cos ((j : ℝ) * π / (n : ℝ))) (Finset.Ioo 0 n)
      ⊆ Finset.filter (fun j : ℕ => a < Real.cos ((j : ℝ) * π / (n : ℝ))) (Finset.Ioo 0 n) := by
    intro j hj
    rw [Finset.mem_filter] at hj ⊢
    exact ⟨hj.1, lt_of_lt_of_le hab hj.2⟩
  rw [nodeCountIn, nodeCountGt, nodeCountGe, ← Finset.card_sdiff_of_subset hsub]
  congr 1
  ext j
  simp only [Finset.mem_sdiff, Finset.mem_filter, Set.mem_Ioo, not_and, not_le]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨⟨h1, h2⟩, fun _ => h3⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨h1, h2, h3 h1⟩

/-- The proportion of nodes in an open interval converges to its arcsine mass. -/
theorem tendsto_nodeCountIn_Ioo {a b : ℝ} (hab : a < b) :
    Tendsto (fun n : ℕ => (nodeCountIn n (Set.Ioo a b) : ℝ) / ((n : ℝ) - 1)) atTop
      (𝓝 ((arccos a - arccos b) / π)) := by
  have heq : ∀ n : ℕ, (nodeCountIn n (Set.Ioo a b) : ℝ)
      = (nodeCountGt n a : ℝ) - (nodeCountGe n b : ℝ) := fun n => by
    rw [nodeCountIn_Ioo hab, Nat.cast_sub (nodeCountGe_le_nodeCountGt hab n)]
  simp only [heq, sub_div]
  exact (tendsto_nodeCountGt a).sub (tendsto_nodeCountGe b)

/-- The mass the empirical law gives an open interval converges to its `eq:arcsine` mass. -/
theorem tendsto_nodeMeasure_Ioo {a b : ℝ} (hab : a < b) :
    Tendsto (fun k : ℕ => nodeMeasure k (Set.Ioo a b)) atTop
      (𝓝 (arcsineProb (Set.Ioo a b))) := by
  have hshift : Tendsto
      (fun k : ℕ => (nodeCountIn (k + 2) (Set.Ioo a b) : ℝ) / (((k + 2 : ℕ) : ℝ) - 1)) atTop
      (𝓝 ((arccos a - arccos b) / π)) :=
    (tendsto_nodeCountIn_Ioo hab).comp (Filter.tendsto_add_atTop_nat 2)
  have hcast : ∀ k : ℕ, nodeMeasure k (Set.Ioo a b)
      = ENNReal.ofReal ((nodeCountIn (k + 2) (Set.Ioo a b) : ℝ) / (((k + 2 : ℕ) : ℝ) - 1)) := by
    intro k
    have hpos : (0 : ℝ) < ((k + 2 : ℕ) : ℝ) - 1 := by
      push_cast
      linarith [Nat.cast_nonneg (α := ℝ) k]
    rw [nodeMeasure_apply k measurableSet_Ioo, ENNReal.ofReal_div_of_pos hpos,
      ENNReal.ofReal_natCast, ENNReal.div_eq_inv_mul]
    congr 2
    rw [show ((k + 2 : ℕ) : ℝ) - 1 = ((k + 1 : ℕ) : ℝ) by push_cast; ring, ENNReal.ofReal_natCast]
    push_cast
    ring
  rw [arcsineProb_Ioo]
  simp only [hcast]
  exact ENNReal.tendsto_ofReal hshift

/-- The empirical law of the nodes, as a probability measure. -/
noncomputable def nodeProb (k : ℕ) : ProbabilityMeasure ℝ := ⟨nodeMeasure k, inferInstance⟩

/-- The arcsine law, as a probability measure. -/
noncomputable def arcsineProbMeasure : ProbabilityMeasure ℝ := ⟨arcsineProb, inferInstance⟩

/-- `nodeProb` forgets to `nodeMeasure`. -/
@[simp] theorem nodeProb_toMeasure (k : ℕ) : (nodeProb k : Measure ℝ) = nodeMeasure k := rfl

/-- `arcsineProbMeasure` forgets to `arcsineProb`. -/
@[simp] theorem arcsineProbMeasure_toMeasure :
    (arcsineProbMeasure : Measure ℝ) = arcsineProb := rfl

/-- `eq:arcsine` as weak convergence: the empirical law of the Chebyshev nodes converges in
distribution to the arcsine law. -/
theorem tendsto_nodeProb : Tendsto nodeProb atTop (𝓝 arcsineProbMeasure) := by
  have hpi : IsPiSystem {s : Set ℝ | ∃ l u : ℝ, l < u ∧ Set.Ioo l u = s} :=
    isPiSystem_Ioo (fun x : ℝ => x) (fun x : ℝ => x)
  refine hpi.tendsto_probabilityMeasure_of_tendsto_of_mem ?_ ?_ ?_
  · rintro s ⟨l, u, -, rfl⟩
    exact measurableSet_Ioo
  · intro v hv x hx
    obtain ⟨l, u, hmem, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.1 (hv.mem_nhds hx)
    exact ⟨Set.Ioo l u, ⟨l, u, hmem.1.trans hmem.2, rfl⟩, Ioo_mem_nhds hmem.1 hmem.2, hsub⟩
  · rintro s ⟨l, u, hlu, rfl⟩
    rw [← ENNReal.tendsto_coe]
    simp only [ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure, nodeProb_toMeasure,
      arcsineProbMeasure_toMeasure]
    exact tendsto_nodeMeasure_Ioo hlu

/-- `bandMap` is continuous, so it is continuous for the topology of convergence in
distribution. -/
theorem continuous_bandMap (m h : ℝ) : Continuous (bandMap m h) := by
  unfold bandMap; fun_prop

open scoped Classical in
/-- The pushforward of the empirical node law by `x ↦ m + h x` is the empirical law of the
roots `eq:Cheb-roots`. -/
theorem map_nodeMeasure_apply (k : ℕ) (m h : ℝ) {s : Set ℝ} (hs : MeasurableSet s) :
    ((nodeMeasure k).map (bandMap m h)) s
      = ((k : ℝ≥0∞) + 1)⁻¹ *
        ((Finset.filter (fun j : ℕ =>
            m + h * Real.cos ((j : ℝ) * π / ((k + 2 : ℕ) : ℝ)) ∈ s)
          (Finset.Ioo 0 (k + 2))).card : ℝ≥0∞) := by
  classical
  have hcount : nodeCountIn (k + 2) (bandMap m h ⁻¹' s)
      = (Finset.filter (fun j : ℕ =>
          m + h * Real.cos ((j : ℝ) * π / ((k + 2 : ℕ) : ℝ)) ∈ s)
        (Finset.Ioo 0 (k + 2))).card := by
    rw [nodeCountIn]
    rfl
  rw [Measure.map_apply (measurable_bandMap m h) hs,
    nodeMeasure_apply k (measurable_bandMap m h hs), hcount]

/-- `eq:arcsine` in the paper's coordinates: the empirical law of the roots `eq:Cheb-roots`
converges in distribution to the image of the arcsine law under `x ↦ m + h x`, whose density
is `1/(π √(h² - (p - m)²))` on `[m - h, m + h]` by `integral_arcsineProb_affine`. -/
theorem tendsto_nodeProb_map (m h : ℝ) :
    Tendsto (fun k : ℕ => (nodeProb k).map (bandMap m h))
      atTop (𝓝 (arcsineProbMeasure.map (bandMap m h))) :=
  ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ tendsto_nodeProb
    (continuous_bandMap m h)

/-- `eq:arcsine` for the Möbius family of `eq:mh-eps`. -/
theorem tendsto_nodeProb_map_eps (α β ε : ℝ) :
    Tendsto (fun k : ℕ => (nodeProb k).map
        (bandMap (mEps α β ε) (hEps α β ε)))
      atTop (𝓝 (arcsineProbMeasure.map
        (bandMap (mEps α β ε) (hEps α β ε)))) :=
  tendsto_nodeProb_map _ _

end NewtonBoundary
