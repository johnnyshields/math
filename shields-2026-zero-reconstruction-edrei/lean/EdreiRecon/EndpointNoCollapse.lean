/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
-/
import EdreiRecon.AtomicExistence

/-!
# The endpoint atoms of the limit, and what absolute continuity is not needed for

Formalizes the residual clause of `shields-2026-zero-reconstruction-edrei.tex`, §5
(`cor:atomic-compactification`, `eq:atomic-measure`): that `μ_{f,k}^{cont}` is a probability
measure on the **open** interval `(0,1)`.

`Terminal` proves the weights `θ_0`, `θ_1` and their densities, `EndpointMultiplicity` and
`EndpointDual` prove the multiplicities those densities count, and `AtomicExistence` produces a
limit measure by compactness.  What none of them gives is that the limit's mass at an endpoint is
exactly the limit of the approximants' masses there.  Weak convergence does not give it: a family
uniform on `[0, 1/n]` has no atom at `0` at any `n` and converges to `δ_0`
(`not_noCollapseAt_uniform_shrinking`), so mass can appear at an endpoint in the limit out of
nothing.

One of the two inequalities is free, and it is the one that needs no hypothesis at all.  A
singleton is closed, so portmanteau gives `limsup_n μ_n{c} ≤ μ{c}` — the limit's atom is at
*least* the limit of the approximants'.  So `eq:atomic-measure`'s weights are lower bounds for
`μ_{f,k}` with nothing quoted, and the residual has mass at most `ω_k`
(`measure_Ioo_le_of_tendsto_atoms`).

The reverse inequality is where the content is, and it is **not** absolute continuity.  What it
needs is that no mass collapses onto the endpoint from inside, which is `NoCollapseAt` below: the
approximants' mass on a punctured neighborhood is uniformly small.  That is strictly weaker than
absolute continuity of the limit and does not mention the limit at all.  It is also *sharp* — it
is exactly what the shrinking-uniform family fails.

`noCollapseAt_zero_of_lintegral_inv_le` supplies it from a single number: a uniform bound on
`∫ p⁻¹ dμ_n` over the zeros away from the endpoint.  On `(0,δ)` the integrand exceeds `δ⁻¹`, so a
bound `C` on the integral bounds the shell by `Cδ`.  In the paper's coordinates that integral is
`(n-k)⁻¹ ∑_j ρ_{n,j}^{-1}` over the nonstructural zeros, a ratio of two coefficients of
`\widehat{\mathcal D}_{n,k}`, which `thm:rational-orders` makes nonvanishing at both endpoints.

So the residual clause reduces to a bound on **one** negative moment, in place of the
Delvaux--Duits decomposition.  That bound is not proved here and is not proved anywhere in the
tree; what is proved is that it suffices, and that absolute continuity is not what the clause
needs.

* `NoCollapseAt` — the criterion, a statement about the approximants alone.
* `le_measure_singleton_of_tendsto` — the free inequality.
* `measure_singleton_le_of_noCollapseAt` — the reverse, from the criterion.
* `tendsto_measure_singleton_of_noCollapseAt` — the two together: the atom is the limit of the
  atoms.
* `noCollapseAt_zero_of_lintegral_inv_le`, `noCollapseAt_one_of_lintegral_inv_le` — the negative
  moment as a sufficient condition, at each endpoint.
* `not_noCollapseAt_uniform_shrinking` — the criterion is load-bearing.
* `measure_Ioo_le_of_tendsto_atoms`, `measure_Ioo_eq_of_noCollapse` — the residual's mass, as a
  bound with nothing assumed and as an equality under the criterion.
* `exists_residual_probabilityMeasure` — `μ_{f,k}^{cont}` itself: a probability measure carried by
  the open interval, with `eq:atomic-measure` as an identity of measures.

Sorry-free.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace EdreiRecon

variable {μ : ProbabilityMeasure ℝ} {μs : ℕ → ProbabilityMeasure ℝ}

/-! ## The free inequality -/

/-- **An endpoint atom cannot shrink in the limit.**  A singleton is closed, so portmanteau
bounds the limit's mass at a point below by the limsup of the approximants'.  No hypothesis on
the family beyond weak convergence. -/
theorem le_measure_singleton_of_tendsto (hlim : Tendsto μs atTop (𝓝 μ)) (c : ℝ) :
    limsup (fun n => (μs n : Measure ℝ) {c}) atTop ≤ (μ : Measure ℝ) {c} :=
  ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hlim isClosed_singleton

/-- The same statement against a known limit of the atoms, which is the form
`Terminal.tendsto_theta_zero` delivers. -/
theorem le_measure_singleton_of_tendsto_atom (hlim : Tendsto μs atTop (𝓝 μ)) {c : ℝ} {t : ℝ≥0∞}
    (hatom : Tendsto (fun n => (μs n : Measure ℝ) {c}) atTop (𝓝 t)) :
    t ≤ (μ : Measure ℝ) {c} := by
  rw [← hatom.limsup_eq]
  exact le_measure_singleton_of_tendsto hlim c

/-! ## The criterion -/

/-- **No mass collapses onto `c`.**  The approximants' mass on a punctured neighborhood of `c`
is uniformly small: for every `ε > 0` there is one radius `δ` working at every index.

This is a statement about the family, not about its limit, and it is strictly weaker than
absolute continuity of the limit — it says nothing about the limit's regularity anywhere except
at the single point `c`. -/
def NoCollapseAt (μs : ℕ → ProbabilityMeasure ℝ) (c : ℝ) : Prop :=
  ∀ ε : ℝ≥0∞, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ n, (μs n : Measure ℝ) (Ioo (c - δ) c ∪ Ioo c (c + δ)) ≤ ε

/-- The punctured shell together with the point is the open ball. -/
private theorem union_singleton_eq_Ioo {c δ : ℝ} (hδ : 0 < δ) :
    Ioo (c - δ) c ∪ {c} ∪ Ioo c (c + δ) = Ioo (c - δ) (c + δ) := by
  ext x
  simp only [mem_union, mem_Ioo, mem_singleton_iff]
  constructor
  · rintro ((⟨h1, h2⟩ | rfl) | ⟨h1, h2⟩)
    · exact ⟨h1, h2.trans (by linarith)⟩
    · exact ⟨by linarith, by linarith⟩
    · exact ⟨by linarith, h2⟩
  · rintro ⟨h1, h2⟩
    rcases lt_trichotomy x c with h | h | h
    · exact Or.inl (Or.inl ⟨h1, h⟩)
    · exact Or.inl (Or.inr h)
    · exact Or.inr ⟨h, h2⟩

/-- **The reverse inequality, from the criterion.**  The limit's atom at `c` is at most the limit
of the approximants' atoms.  Portmanteau on the open ball `Ioo (c-δ) (c+δ)` bounds `μ{c}` by the
liminf there, the ball splits into the atom and the punctured shell, and the shell is uniformly
below `ε`. -/
theorem measure_singleton_le_of_noCollapseAt (hlim : Tendsto μs atTop (𝓝 μ)) {c : ℝ} {t : ℝ≥0∞}
    (hnc : NoCollapseAt μs c)
    (hatom : Tendsto (fun n => (μs n : Measure ℝ) {c}) atTop (𝓝 t)) :
    (μ : Measure ℝ) {c} ≤ t := by
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  obtain ⟨δ, hδ, hshell⟩ := hnc (ε : ℝ≥0∞) (by exact_mod_cast hε)
  -- the ball is open, so portmanteau bounds `μ {c}` by the liminf of its measures
  have hopen : IsOpen (Ioo (c - δ) (c + δ)) := isOpen_Ioo
  have hsub : ({c} : Set ℝ) ⊆ Ioo (c - δ) (c + δ) := by
    intro x hx
    rw [mem_singleton_iff] at hx
    subst hx
    exact ⟨by linarith, by linarith⟩
  have hball : (μ : Measure ℝ) (Ioo (c - δ) (c + δ))
      ≤ liminf (fun n => (μs n : Measure ℝ) (Ioo (c - δ) (c + δ))) atTop :=
    ProbabilityMeasure.le_liminf_measure_open_of_tendsto hlim hopen
  -- each approximant's ball is the atom plus the shell
  have hsplit : ∀ n, (μs n : Measure ℝ) (Ioo (c - δ) (c + δ))
      ≤ (μs n : Measure ℝ) {c} + (ε : ℝ≥0∞) := by
    intro n
    calc (μs n : Measure ℝ) (Ioo (c - δ) (c + δ))
        = (μs n : Measure ℝ) (Ioo (c - δ) c ∪ {c} ∪ Ioo c (c + δ)) := by
          rw [union_singleton_eq_Ioo hδ]
      _ ≤ (μs n : Measure ℝ) ({c} ∪ (Ioo (c - δ) c ∪ Ioo c (c + δ))) := by
          refine measure_mono ?_
          intro x hx
          rcases hx with (h | h) | h
          · exact Or.inr (Or.inl h)
          · exact Or.inl h
          · exact Or.inr (Or.inr h)
      _ ≤ (μs n : Measure ℝ) {c} + (μs n : Measure ℝ) (Ioo (c - δ) c ∪ Ioo c (c + δ)) :=
          measure_union_le _ _
      _ ≤ (μs n : Measure ℝ) {c} + (ε : ℝ≥0∞) := by gcongr; exact hshell n
  have hlimsum : Tendsto (fun n => (μs n : Measure ℝ) {c} + (ε : ℝ≥0∞)) atTop
      (𝓝 (t + (ε : ℝ≥0∞))) := by
    exact hatom.add tendsto_const_nhds
  calc (μ : Measure ℝ) {c} ≤ (μ : Measure ℝ) (Ioo (c - δ) (c + δ)) := measure_mono hsub
    _ ≤ liminf (fun n => (μs n : Measure ℝ) (Ioo (c - δ) (c + δ))) atTop := hball
    _ ≤ liminf (fun n => (μs n : Measure ℝ) {c} + (ε : ℝ≥0∞)) atTop :=
        liminf_le_liminf (Eventually.of_forall hsplit)
    _ = t + (ε : ℝ≥0∞) := hlimsum.liminf_eq

/-- **The atom is the limit of the atoms**, the two inequalities together. -/
theorem tendsto_measure_singleton_of_noCollapseAt (hlim : Tendsto μs atTop (𝓝 μ)) {c : ℝ}
    {t : ℝ≥0∞} (hnc : NoCollapseAt μs c)
    (hatom : Tendsto (fun n => (μs n : Measure ℝ) {c}) atTop (𝓝 t)) :
    (μ : Measure ℝ) {c} = t :=
  le_antisymm (measure_singleton_le_of_noCollapseAt hlim hnc hatom)
    (le_measure_singleton_of_tendsto_atom hlim hatom)

/-! ## A fractional negative moment supplies the criterion

The exponent is the whole content of this section.  The integer moment `∫ p⁻¹ dμ_n` is
**not** bounded for the paper's own families: `check_endpoint_no_collapse.py` measures it
growing like `n`, which is what an edge density blowing up at `p = 0` forces --- the
smallest of `m` zeros sits at `O(m^{-2})` against an inverse-square-root edge, so a single
term of `∑ ρ_j^{-1}` already outgrows the normalization.  What the same measurement finds
bounded is the **shell mass** `μ_n((0,δ))`, decaying like a power of `δ` with an exponent
below one, and that is all `NoCollapseAt` asks for.  So the criterion is supplied at an
exponent `s ∈ (0,1)`, and the `s = 1` case is a corollary rather than the statement. -/

/-- **A uniform bound on `∫ p^{-s}` gives the shell bound at `0` at the same exponent.**  On
`(0, δ)` the integrand `p^{-s}` exceeds `δ^{-s}`, so a bound `C` on the integral over `(0,∞)`
bounds the shell by `C δ^s`.  At `s = 1` this is the reciprocal first moment; the whole point
of carrying a general `s` is that at `s = 1` the hypothesis is false for the paper's families
and for `s` small it is not. -/
theorem measure_Ioo_le_of_lintegral_rpow_le {ν : Measure ℝ} {C : ℝ≥0∞} {s δ : ℝ}
    (hs : 0 < s) (hδ : 0 < δ)
    (hC : ∫⁻ p in Ioi (0 : ℝ), (ENNReal.ofReal (p ^ s))⁻¹ ∂ν ≤ C) :
    ν (Ioo (0 : ℝ) δ) ≤ C * ENNReal.ofReal (δ ^ s) := by
  have hδs : (0 : ℝ) < δ ^ s := Real.rpow_pos_of_pos hδ s
  have hpt : ∀ p ∈ Ioo (0 : ℝ) δ, (ENNReal.ofReal (δ ^ s))⁻¹ ≤ (ENNReal.ofReal (p ^ s))⁻¹ := by
    intro p hp
    exact ENNReal.inv_le_inv.mpr
      (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow hp.1.le hp.2.le hs.le))
  have hlow : (ENNReal.ofReal (δ ^ s))⁻¹ * ν (Ioo (0 : ℝ) δ)
      ≤ ∫⁻ p in Ioo (0 : ℝ) δ, (ENNReal.ofReal (p ^ s))⁻¹ ∂ν := by
    rw [← setLIntegral_const (Ioo (0 : ℝ) δ) ((ENNReal.ofReal (δ ^ s))⁻¹)]
    exact setLIntegral_mono' measurableSet_Ioo hpt
  have hkey : (ENNReal.ofReal (δ ^ s))⁻¹ * ν (Ioo (0 : ℝ) δ) ≤ C :=
    hlow.trans ((lintegral_mono_set (fun _ hx => hx.1)).trans hC)
  have hne : ENNReal.ofReal (δ ^ s) ≠ 0 := by simpa using hδs
  calc ν (Ioo (0 : ℝ) δ)
      = ENNReal.ofReal (δ ^ s) * ((ENNReal.ofReal (δ ^ s))⁻¹ * ν (Ioo (0 : ℝ) δ)) := by
        rw [← mul_assoc, ENNReal.mul_inv_cancel hne (by simp), one_mul]
    _ ≤ ENNReal.ofReal (δ ^ s) * C := by gcongr
    _ = C * ENNReal.ofReal (δ ^ s) := mul_comm _ _

/-- The mirror at `1`, with the integrand `(1-p)^{-s}`. -/
theorem measure_Ioo_one_le_of_lintegral_rpow_le {ν : Measure ℝ} {C : ℝ≥0∞} {s δ : ℝ}
    (hs : 0 < s) (hδ : 0 < δ)
    (hC : ∫⁻ p in Iio (1 : ℝ), (ENNReal.ofReal ((1 - p) ^ s))⁻¹ ∂ν ≤ C) :
    ν (Ioo (1 - δ) (1 : ℝ)) ≤ C * ENNReal.ofReal (δ ^ s) := by
  have hδs : (0 : ℝ) < δ ^ s := Real.rpow_pos_of_pos hδ s
  have hpt : ∀ p ∈ Ioo (1 - δ) (1 : ℝ),
      (ENNReal.ofReal (δ ^ s))⁻¹ ≤ (ENNReal.ofReal ((1 - p) ^ s))⁻¹ := by
    intro p hp
    refine ENNReal.inv_le_inv.mpr (ENNReal.ofReal_le_ofReal ?_)
    exact Real.rpow_le_rpow (by linarith [hp.2]) (by linarith [hp.1]) hs.le
  have hlow : (ENNReal.ofReal (δ ^ s))⁻¹ * ν (Ioo (1 - δ) (1 : ℝ))
      ≤ ∫⁻ p in Ioo (1 - δ) (1 : ℝ), (ENNReal.ofReal ((1 - p) ^ s))⁻¹ ∂ν := by
    rw [← setLIntegral_const (Ioo (1 - δ) (1 : ℝ)) ((ENNReal.ofReal (δ ^ s))⁻¹)]
    exact setLIntegral_mono' measurableSet_Ioo hpt
  have hkey : (ENNReal.ofReal (δ ^ s))⁻¹ * ν (Ioo (1 - δ) (1 : ℝ)) ≤ C :=
    hlow.trans ((lintegral_mono_set (fun _ hx => hx.2)).trans hC)
  have hne : ENNReal.ofReal (δ ^ s) ≠ 0 := by simpa using hδs
  calc ν (Ioo (1 - δ) (1 : ℝ))
      = ENNReal.ofReal (δ ^ s) * ((ENNReal.ofReal (δ ^ s))⁻¹ * ν (Ioo (1 - δ) (1 : ℝ))) := by
        rw [← mul_assoc, ENNReal.mul_inv_cancel hne (by simp), one_mul]
    _ ≤ ENNReal.ofReal (δ ^ s) * C := by gcongr
    _ = C * ENNReal.ofReal (δ ^ s) := mul_comm _ _

/-- A radius at which a power shell bound is below `ε`, produced without extracting an
`s`-th root: `δ_m = 2^{-m}` sends `δ_m^s` to `0` geometrically, at ratio `2^{-s} < 1`. -/
private theorem exists_radius_of_rpow {C ε : ℝ≥0∞} (hC : C ≠ ⊤) (hε : 0 < ε) {s : ℝ}
    (hs : 0 < s) : ∃ δ : ℝ, 0 < δ ∧ C * ENNReal.ofReal (δ ^ s) ≤ ε := by
  rcases eq_or_ne ε ⊤ with rfl | hεtop
  · exact ⟨1, one_pos, le_top⟩
  have hr : ((1 : ℝ) / 2) ^ s < 1 :=
    Real.rpow_lt_one (by norm_num) (by norm_num) hs
  have hrpos : (0 : ℝ) < ((1 : ℝ) / 2) ^ s := Real.rpow_pos_of_pos (by norm_num) s
  have htend : Filter.Tendsto (fun m : ℕ => C * ENNReal.ofReal ((((1 : ℝ) / 2) ^ s) ^ m))
      atTop (𝓝 0) := by
    have h0 : Filter.Tendsto (fun m : ℕ => (((1 : ℝ) / 2) ^ s) ^ m) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one hrpos.le hr
    have h1 : Filter.Tendsto (fun m : ℕ => ENNReal.ofReal ((((1 : ℝ) / 2) ^ s) ^ m))
        atTop (𝓝 0) := by
      have h := (ENNReal.continuous_ofReal.tendsto 0).comp h0
      simpa [Function.comp_def] using h
    simpa using ENNReal.Tendsto.const_mul h1 (Or.inr hC)
  obtain ⟨m, hm⟩ := ((htend.eventually (eventually_lt_nhds hε)).exists)
  refine ⟨((1 : ℝ) / 2) ^ m, by positivity, ?_⟩
  have hpow : (((1 : ℝ) / 2) ^ m) ^ s = (((1 : ℝ) / 2) ^ s) ^ m := by
    rw [← Real.rpow_natCast ((1 : ℝ) / 2) m, ← Real.rpow_natCast (((1 : ℝ) / 2) ^ s) m,
      ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num), mul_comm]
  rw [hpow]
  exact hm.le

/-- **The criterion at `0`, from a fractional negative moment.**  A family carried by `[0,∞)`
whose `s`-th negative moment away from the origin is bounded uniformly does not collapse onto
`0`, for **any** `s > 0`.  The exponent is where the hypothesis is either true or false for a
given family, and the conclusion does not see it. -/
theorem noCollapseAt_zero_of_lintegral_rpow_le {C : ℝ≥0∞} (hC : C ≠ ⊤) {s : ℝ} (hs : 0 < s)
    (hcar : ∀ n, (μs n : Measure ℝ) (Iio (0 : ℝ)) = 0)
    (hint : ∀ n, ∫⁻ p in Ioi (0 : ℝ), (ENNReal.ofReal (p ^ s))⁻¹ ∂(μs n : Measure ℝ) ≤ C) :
    NoCollapseAt μs 0 := by
  intro ε hε
  obtain ⟨δ, hδ, hδC⟩ := exists_radius_of_rpow hC hε hs
  refine ⟨δ, hδ, fun n => ?_⟩
  have h1 : (μs n : Measure ℝ) (Ioo (0 - δ) (0 : ℝ)) = 0 :=
    measure_mono_null (fun _ hx => hx.2) (hcar n)
  have h2 : (μs n : Measure ℝ) (Ioo (0 : ℝ) (0 + δ)) ≤ ε := by
    have h := measure_Ioo_le_of_lintegral_rpow_le (ν := (μs n : Measure ℝ)) hs hδ (hint n)
    simpa using h.trans hδC
  calc (μs n : Measure ℝ) (Ioo (0 - δ) 0 ∪ Ioo (0 : ℝ) (0 + δ))
      ≤ (μs n : Measure ℝ) (Ioo (0 - δ) 0) + (μs n : Measure ℝ) (Ioo (0 : ℝ) (0 + δ)) :=
        measure_union_le _ _
    _ ≤ ε := by rw [h1, zero_add]; exact h2

/-- **The criterion at `1`**, by reflecting the moment: the integrand is `(1-p)^{-s}`. -/
theorem noCollapseAt_one_of_lintegral_rpow_le {C : ℝ≥0∞} (hC : C ≠ ⊤) {s : ℝ} (hs : 0 < s)
    (hcar : ∀ n, (μs n : Measure ℝ) (Ioi (1 : ℝ)) = 0)
    (hint : ∀ n, ∫⁻ p in Iio (1 : ℝ),
      (ENNReal.ofReal ((1 - p) ^ s))⁻¹ ∂(μs n : Measure ℝ) ≤ C) :
    NoCollapseAt μs 1 := by
  intro ε hε
  obtain ⟨δ, hδ, hδC⟩ := exists_radius_of_rpow hC hε hs
  refine ⟨δ, hδ, fun n => ?_⟩
  have h2 : (μs n : Measure ℝ) (Ioo (1 : ℝ) (1 + δ)) = 0 :=
    measure_mono_null (fun _ hx => hx.1) (hcar n)
  have h1 : (μs n : Measure ℝ) (Ioo (1 - δ) (1 : ℝ)) ≤ ε :=
    (measure_Ioo_one_le_of_lintegral_rpow_le (ν := (μs n : Measure ℝ)) hs hδ (hint n)).trans hδC
  calc (μs n : Measure ℝ) (Ioo (1 - δ) 1 ∪ Ioo (1 : ℝ) (1 + δ))
      ≤ (μs n : Measure ℝ) (Ioo (1 - δ) 1) + (μs n : Measure ℝ) (Ioo (1 : ℝ) (1 + δ)) :=
        measure_union_le _ _
    _ ≤ ε := by rw [h2, add_zero]; exact h1

/-- The reciprocal first moment, `s = 1`, as a corollary.  Recorded because it is the
statement one reaches for first, and measured to be **false** for the paper's families --- the
general exponent is not generality for its own sake. -/
theorem noCollapseAt_zero_of_lintegral_inv_le {C : ℝ≥0∞} (hC : C ≠ ⊤)
    (hcar : ∀ n, (μs n : Measure ℝ) (Iio (0 : ℝ)) = 0)
    (hint : ∀ n, ∫⁻ p in Ioi (0 : ℝ), (ENNReal.ofReal (p ^ (1 : ℝ)))⁻¹ ∂(μs n : Measure ℝ)
      ≤ C) :
    NoCollapseAt μs 0 :=
  noCollapseAt_zero_of_lintegral_rpow_le hC one_pos hcar hint

/-! ## The criterion is load-bearing -/

/-- **The criterion fails exactly where mass appears out of nothing.**  A family putting all its
mass on the open interval `(0, 1/(n+1))` fails `NoCollapseAt` at `0`, whatever else is true of it.
That is the family whose atom at `0` is `0` at every index and whose weak limit is `δ_0`, so it is
where the free inequality of `le_measure_singleton_of_tendsto` is strict — the criterion is not a
technical convenience, it is the hypothesis that rules this out. -/
theorem not_noCollapseAt_uniform_shrinking
    (μs : ℕ → ProbabilityMeasure ℝ)
    (hmass : ∀ n, (μs n : Measure ℝ) (Ioo (0 : ℝ) (1 / (n + 1))) = 1) :
    ¬ NoCollapseAt μs 0 := by
  intro hnc
  obtain ⟨δ, hδ, hshell⟩ := hnc (1 / 2) (by norm_num)
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / δ)
  have hlt : 1 / ((n : ℝ) + 1) < δ := by
    have hn0 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    rw [div_lt_iff₀ hn0]
    have h1 : 1 / δ < (n : ℝ) + 1 := by linarith
    rw [div_lt_iff₀ hδ] at h1
    linarith
  have hsub : Ioo (0 : ℝ) (1 / ((n : ℝ) + 1)) ⊆ Ioo (0 - δ) 0 ∪ Ioo (0 : ℝ) (0 + δ) := by
    intro x hx
    exact Or.inr ⟨hx.1, by simpa using hx.2.trans hlt⟩
  have h1 : (1 : ℝ≥0∞) ≤ 1 / 2 := by
    calc (1 : ℝ≥0∞) = (μs n : Measure ℝ) (Ioo (0 : ℝ) (1 / ((n : ℝ) + 1))) := (hmass n).symm
      _ ≤ (μs n : Measure ℝ) (Ioo (0 - δ) 0 ∪ Ioo (0 : ℝ) (0 + δ)) := measure_mono hsub
      _ ≤ 1 / 2 := hshell n
  exact absurd h1 (not_le.mpr (ENNReal.half_lt_self one_ne_zero (by norm_num)))

/-- **The criterion is satisfiable.**  A family carried by `[c, 1]` with `c > 0` does not collapse
onto `0`: the punctured shell of radius `c` is null at every index, so one radius works for every
`ε`.  Nothing here is asymptotic, which is the point — `NoCollapseAt` is a uniform statement about
the family and a family staying away from the endpoint satisfies it outright. -/
theorem noCollapseAt_zero_of_carried_Ici {c : ℝ} (hc : 0 < c)
    (hcar : ∀ n, (μs n : Measure ℝ) (Iio c) = 0) :
    NoCollapseAt μs 0 := by
  intro ε hε
  refine ⟨c, hc, fun n => ?_⟩
  have hsub : Ioo (0 - c) (0 : ℝ) ∪ Ioo (0 : ℝ) (0 + c) ⊆ Iio c := by
    rintro x (hx | hx)
    · exact lt_trans hx.2 hc
    · simpa using hx.2
  rw [measure_mono_null hsub (hcar n)]
  exact bot_le

/-! ## The residual -/

/-- **The residual's mass, with nothing quoted.**  The free inequality alone bounds the mass the
limit gives the open interval by `1 - t_0 - t_1`, so `eq:atomic-measure`'s `ω_k` is an upper
bound for the residual with no input from Delvaux--Duits. -/
theorem measure_Ioo_le_of_tendsto_atoms (hlim : Tendsto μs atTop (𝓝 μ))
    (hcar : (μ : Measure ℝ) (Icc (0 : ℝ) 1)ᶜ = 0) {t₀ t₁ : ℝ≥0∞}
    (h₀ : Tendsto (fun n => (μs n : Measure ℝ) {(0 : ℝ)}) atTop (𝓝 t₀))
    (h₁ : Tendsto (fun n => (μs n : Measure ℝ) {(1 : ℝ)}) atTop (𝓝 t₁)) :
    (μ : Measure ℝ) (Ioo (0 : ℝ) 1) + t₀ + t₁ ≤ 1 := by
  have hdec : (μ : Measure ℝ) (Ioo (0 : ℝ) 1) + (μ : Measure ℝ) {(0 : ℝ)}
      + (μ : Measure ℝ) {(1 : ℝ)} = 1 := by
    have hunion : Icc (0 : ℝ) 1 = Ioo (0 : ℝ) 1 ∪ {(0 : ℝ)} ∪ {(1 : ℝ)} := by
      ext x
      simp only [mem_Icc, mem_union, mem_Ioo, mem_singleton_iff]
      constructor
      · rintro ⟨h1, h2⟩
        rcases eq_or_lt_of_le h1 with rfl | h1'
        · exact Or.inl (Or.inr rfl)
        rcases eq_or_lt_of_le h2 with rfl | h2'
        · exact Or.inr rfl
        · exact Or.inl (Or.inl ⟨h1', h2'⟩)
      · rintro ((⟨h1, h2⟩ | rfl) | rfl)
        · exact ⟨h1.le, h2.le⟩
        · exact ⟨le_refl _, zero_le_one⟩
        · exact ⟨zero_le_one, le_refl _⟩
    have htot : (μ : Measure ℝ) (Icc (0 : ℝ) 1) = 1 := by
      have := measure_add_measure_compl (μ := (μ : Measure ℝ)) (s := Icc (0 : ℝ) 1)
        measurableSet_Icc
      rw [hcar, add_zero] at this
      rw [this]
      exact measure_univ
    have hd1 : Disjoint (Ioo (0 : ℝ) 1) ({(0 : ℝ)} : Set ℝ) := by
      simp [Set.disjoint_singleton_right]
    have hd2 : Disjoint (Ioo (0 : ℝ) 1 ∪ {(0 : ℝ)}) ({(1 : ℝ)} : Set ℝ) := by
      rw [Set.disjoint_singleton_right]
      simp
    rw [← htot, hunion,
      measure_union hd2 (measurableSet_singleton _),
      measure_union hd1 (measurableSet_singleton _)]
  calc (μ : Measure ℝ) (Ioo (0 : ℝ) 1) + t₀ + t₁
      ≤ (μ : Measure ℝ) (Ioo (0 : ℝ) 1) + (μ : Measure ℝ) {(0 : ℝ)}
          + (μ : Measure ℝ) {(1 : ℝ)} := by
        gcongr
        · exact le_measure_singleton_of_tendsto_atom hlim h₀
        · exact le_measure_singleton_of_tendsto_atom hlim h₁
    _ = 1 := hdec

/-- **The residual's mass exactly**, under the criterion at both endpoints.  This is
`eq:atomic-measure`'s `ω_k = 1 - θ_0 - θ_1` as an identity rather than a bound. -/
theorem measure_Ioo_eq_of_noCollapse (hlim : Tendsto μs atTop (𝓝 μ))
    (hcar : (μ : Measure ℝ) (Icc (0 : ℝ) 1)ᶜ = 0) {t₀ t₁ : ℝ≥0∞}
    (hnc₀ : NoCollapseAt μs 0) (hnc₁ : NoCollapseAt μs 1)
    (h₀ : Tendsto (fun n => (μs n : Measure ℝ) {(0 : ℝ)}) atTop (𝓝 t₀))
    (h₁ : Tendsto (fun n => (μs n : Measure ℝ) {(1 : ℝ)}) atTop (𝓝 t₁)) :
    (μ : Measure ℝ) (Ioo (0 : ℝ) 1) + t₀ + t₁ = 1 := by
  have e₀ : (μ : Measure ℝ) {(0 : ℝ)} = t₀ :=
    tendsto_measure_singleton_of_noCollapseAt hlim hnc₀ h₀
  have e₁ : (μ : Measure ℝ) {(1 : ℝ)} = t₁ :=
    tendsto_measure_singleton_of_noCollapseAt hlim hnc₁ h₁
  have hunion : Icc (0 : ℝ) 1 = Ioo (0 : ℝ) 1 ∪ {(0 : ℝ)} ∪ {(1 : ℝ)} := by
    ext x
    simp only [mem_Icc, mem_union, mem_Ioo, mem_singleton_iff]
    constructor
    · rintro ⟨h1, h2⟩
      rcases eq_or_lt_of_le h1 with rfl | h1'
      · exact Or.inl (Or.inr rfl)
      rcases eq_or_lt_of_le h2 with rfl | h2'
      · exact Or.inr rfl
      · exact Or.inl (Or.inl ⟨h1', h2'⟩)
    · rintro ((⟨h1, h2⟩ | rfl) | rfl)
      · exact ⟨h1.le, h2.le⟩
      · exact ⟨le_refl _, zero_le_one⟩
      · exact ⟨zero_le_one, le_refl _⟩
  have htot : (μ : Measure ℝ) (Icc (0 : ℝ) 1) = 1 := by
    have := measure_add_measure_compl (μ := (μ : Measure ℝ)) (s := Icc (0 : ℝ) 1)
      measurableSet_Icc
    rw [hcar, add_zero] at this
    rw [this]
    exact measure_univ
  have hd1 : Disjoint (Ioo (0 : ℝ) 1) ({(0 : ℝ)} : Set ℝ) := by
    simp [Set.disjoint_singleton_right]
  have hd2 : Disjoint (Ioo (0 : ℝ) 1 ∪ {(0 : ℝ)}) ({(1 : ℝ)} : Set ℝ) := by
    rw [Set.disjoint_singleton_right]
    simp
  rw [← htot, hunion, measure_union hd2 (measurableSet_singleton _),
    measure_union hd1 (measurableSet_singleton _), e₀, e₁]

/-- `ν (s ∩ {c})` is `ν {c}` or `0` according to whether `c` lies in `s`. -/
private theorem measure_inter_singleton (ν : Measure ℝ) {s : Set ℝ} (c : ℝ) :
    ν (s ∩ {c}) = ν {c} * Set.indicator s (1 : ℝ → ℝ≥0∞) c := by
  by_cases hc : c ∈ s
  · rw [Set.inter_eq_self_of_subset_right (Set.singleton_subset_iff.mpr hc),
      Set.indicator_of_mem hc, Pi.one_apply, mul_one]
  · rw [Set.indicator_of_notMem hc, mul_zero, Set.inter_singleton_eq_empty.mpr hc, measure_empty]

/-- The three-way split of `[0,1]`, used twice below. -/
private theorem Icc_eq_union : Icc (0 : ℝ) 1 = Ioo (0 : ℝ) 1 ∪ {(0 : ℝ)} ∪ {(1 : ℝ)} := by
  ext x
  simp only [mem_Icc, mem_union, mem_Ioo, mem_singleton_iff]
  constructor
  · rintro ⟨h1, h2⟩
    rcases eq_or_lt_of_le h1 with rfl | h1'
    · exact Or.inl (Or.inr rfl)
    rcases eq_or_lt_of_le h2 with rfl | h2'
    · exact Or.inr rfl
    · exact Or.inl (Or.inl ⟨h1', h2'⟩)
  · rintro ((⟨h1, h2⟩ | rfl) | rfl)
    · exact ⟨h1.le, h2.le⟩
    · exact ⟨le_refl _, zero_le_one⟩
    · exact ⟨zero_le_one, le_refl _⟩

/-- **`μ_{f,k}^{cont}` itself.**  With the residual carrying positive mass `ω`, the normalized
restriction to the open interval is a probability measure carried by `(0,1)`, and
`eq:atomic-measure` holds as an identity of measures.  Nothing about the residual's regularity
enters, and nothing is quoted. -/
theorem exists_residual_probabilityMeasure {ω : ℝ≥0∞} (hω : ω ≠ 0) (hωtop : ω ≠ ⊤)
    (hcar : (μ : Measure ℝ) (Icc (0 : ℝ) 1)ᶜ = 0)
    (hmass : (μ : Measure ℝ) (Ioo (0 : ℝ) 1) = ω) :
    ∃ ν : Measure ℝ, IsProbabilityMeasure ν ∧ ν (Ioo (0 : ℝ) 1)ᶜ = 0 ∧
      (μ : Measure ℝ) = (μ : Measure ℝ) {(0 : ℝ)} • Measure.dirac 0
        + ω • ν + (μ : Measure ℝ) {(1 : ℝ)} • Measure.dirac 1 := by
  classical
  refine ⟨ω⁻¹ • (μ : Measure ℝ).restrict (Ioo (0 : ℝ) 1), ?_, ?_, ?_⟩
  · constructor
    rw [Measure.smul_apply, Measure.restrict_apply MeasurableSet.univ, univ_inter, hmass,
      smul_eq_mul, ENNReal.inv_mul_cancel hω hωtop]
  · rw [Measure.smul_apply, Measure.restrict_apply measurableSet_Ioo.compl,
      Set.compl_inter_self, measure_empty, smul_eq_mul, mul_zero]
  · rw [smul_smul, ENNReal.mul_inv_cancel hω hωtop, one_smul]
    ext s hs
    have hsplit : s = (s ∩ Ioo (0 : ℝ) 1 ∪ s ∩ {(0 : ℝ)} ∪ s ∩ {(1 : ℝ)})
        ∪ (s ∩ (Icc (0 : ℝ) 1)ᶜ) := by
      rw [← Set.inter_union_distrib_left, ← Set.inter_union_distrib_left,
        ← Set.inter_union_distrib_left, ← Icc_eq_union, Set.union_compl_self, Set.inter_univ]
    have hnull : (μ : Measure ℝ) (s ∩ (Icc (0 : ℝ) 1)ᶜ) = 0 :=
      measure_mono_null inter_subset_right hcar
    have hd12 : Disjoint (s ∩ Ioo (0 : ℝ) 1) (s ∩ {(0 : ℝ)}) :=
      Disjoint.mono inter_subset_right inter_subset_right (by simp [Set.disjoint_singleton_right])
    have hd3 : Disjoint (s ∩ Ioo (0 : ℝ) 1 ∪ s ∩ {(0 : ℝ)}) (s ∩ {(1 : ℝ)}) := by
      refine Disjoint.mono (le_refl _) inter_subset_right ?_
      rw [Set.disjoint_singleton_right]
      simp
    have hd4 : Disjoint (s ∩ Ioo (0 : ℝ) 1 ∪ s ∩ {(0 : ℝ)} ∪ s ∩ {(1 : ℝ)})
        (s ∩ (Icc (0 : ℝ) 1)ᶜ) := by
      refine Disjoint.mono (le_refl _) inter_subset_right ?_
      rw [Set.disjoint_compl_right_iff_subset]
      rintro x ((⟨_, hx⟩ | ⟨_, hx⟩) | ⟨_, hx⟩)
      · exact ⟨hx.1.le, hx.2.le⟩
      · rw [mem_singleton_iff] at hx; exact ⟨hx.ge, by rw [hx]; norm_num⟩
      · rw [mem_singleton_iff] at hx; exact ⟨by rw [hx]; norm_num, hx.le⟩
    have hlhs : (μ : Measure ℝ) s = (μ : Measure ℝ) (s ∩ Ioo (0 : ℝ) 1)
        + (μ : Measure ℝ) (s ∩ {(0 : ℝ)}) + (μ : Measure ℝ) (s ∩ {(1 : ℝ)}) := by
      conv_lhs => rw [hsplit]
      rw [measure_union hd4 (hs.inter measurableSet_Icc.compl),
        measure_union hd3 (hs.inter (measurableSet_singleton _)),
        measure_union hd12 (hs.inter (measurableSet_singleton _)), hnull, add_zero]
    rw [hlhs, measure_inter_singleton (μ : Measure ℝ) (0 : ℝ),
      measure_inter_singleton (μ : Measure ℝ) (1 : ℝ)]
    simp only [Measure.coe_add, Pi.add_apply, Measure.smul_apply, Measure.restrict_apply hs,
      Measure.dirac_apply' _ hs, smul_eq_mul]
    ring

end EdreiRecon
