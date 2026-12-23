import EdreiRecon.RankKPowerSums

/-!
# Passing a limit from the rational symbols to a nonrational one

Formalizes `shields-2026-zero-reconstruction-edrei.tex`, the transfer step that reaches the
nonrational part of `cor:functor-limit`'s domain from the rational part.

`cor:atomic-compactification` already supplies the limiting exterior transform at every rational
symbol, so `eq:Tk-mu` is settled there.  A nonrational symbol is a limit of rational ones —
`(1 + z/N)^N → e^z` is the model case — and the route to it approximates the normalized power
sums of the rank-`k` zeros by those of the truncations.  What the route consumes is not the
approximation but its *uniformity in the degree*: for each `N` the inner limit in `n` exists by
the rational case, and the two limits may be exchanged exactly when the error is controlled by a
bound depending on `N` alone.

That exchange is the Moore–Osgood theorem, in the form

    |p n - q N n| ≤ ε N  for all `N` and `n`,   ε N → 0,   q N → a N  for each `N`
    ⟹  a converges, p converges, and to the same limit.

Mathlib carries `Filter.Tendsto.curry`, which extracts iterated limits *from* a limit along a
product filter, but not this converse, in which uniformity is what licenses the exchange.  So it
is proved here, over `ℝ` and along `atTop`, which is the only generality the application needs.

* `exists_tendsto_of_uniform_approx` — the exchange itself.
* `exists_tendsto_empirical_of_uniform_approx` — the exchange composed with
  `exists_tendsto_empirical_of_tendsto_powerSum`: uniform approximation of the
  normalized power sums by families that each converge gives `eq:weak-exterior`, the empirical
  zero measures converging weakly to a probability measure on `[0,1]`.
* `uniform_approx_nonvacuous` — a witness with `ε N ≠ 0` at every `N`, so the hypothesis is not
  the constant family in disguise.

What is **not** proved here is the uniform bound itself, which is what the truncation route
still owes.  It is a statement about the *parameters* `(γ, α_i, β_j)` of `eq:tau-Edrei` rather
than about the coefficient sequence `d`: measured against a symbol in the class, the derivatives
of the power sums in the coefficients grow geometrically in the coefficient index, and along a
perturbation that stays inside the class their contributions cancel by seven orders of magnitude,
so no coefficientwise norm carries a constant independent of the degree.  In the parameters the
same derivatives are `O(n)` with the ratio settling.  `cor:topological-embedding` is what puts
the parameters and the symbol in bijection, and `InfiniteParamWeakLimit` is where that side of
the correspondence is formalized.

Sorry-free.
-/

open MeasureTheory Filter Topology

namespace EdreiRecon

/-! ## The exchange of limits -/

/-- **Moore–Osgood**, in the form the truncation route consumes.  A sequence `p` approximated
uniformly in `n` by sequences `q N` that each converge, with the approximation error `ε N`
tending to `0`, converges — and the inner limits `a N` converge to the same value.

The hypothesis `happrox` forces `0 ≤ ε N`, so no positivity is assumed separately. -/
theorem exists_tendsto_of_uniform_approx {p : ℕ → ℝ} {q : ℕ → ℕ → ℝ} {a ε : ℕ → ℝ}
    (happrox : ∀ N n, |p n - q N n| ≤ ε N)
    (hε : Tendsto ε atTop (𝓝 0))
    (hq : ∀ N, Tendsto (q N) atTop (𝓝 (a N))) :
    ∃ L : ℝ, Tendsto a atTop (𝓝 L) ∧ Tendsto p atTop (𝓝 L) := by
  have hε0 : ∀ N, 0 ≤ ε N := fun N => le_trans (abs_nonneg _) (happrox N 0)
  -- The inner limits are within `ε N + ε M` of each other, by passing to the limit in `n`.
  have hdist : ∀ N M, |a N - a M| ≤ ε N + ε M := by
    intro N M
    have hlim : Tendsto (fun n => |q N n - q M n|) atTop (𝓝 |a N - a M|) :=
      ((hq N).sub (hq M)).abs
    refine le_of_tendsto hlim (Eventually.of_forall fun n => ?_)
    calc |q N n - q M n| = |(q N n - p n) + (p n - q M n)| := by ring_nf
      _ ≤ |q N n - p n| + |p n - q M n| := abs_add_le _ _
      _ ≤ ε N + ε M := by
          refine add_le_add ?_ (happrox M n)
          rw [abs_sub_comm]; exact happrox N n
  -- Hence `a` is Cauchy, and `ℝ` is complete.
  have hcauchy : CauchySeq a := by
    refine Metric.cauchySeq_iff'.2 fun δ hδ => ?_
    obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.1 hε (δ / 2) (by linarith)
    refine ⟨N₀, fun n hn => ?_⟩
    have h1 : ε n < δ / 2 := by
      have := hN₀ n hn
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (hε0 n)] at this
    have h2 : ε N₀ < δ / 2 := by
      have := hN₀ N₀ le_rfl
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (hε0 N₀)] at this
    calc dist (a n) (a N₀) = |a n - a N₀| := Real.dist_eq _ _
      _ ≤ ε n + ε N₀ := hdist n N₀
      _ < δ := by linarith
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hcauchy
  refine ⟨L, hL, Metric.tendsto_atTop.2 fun δ hδ => ?_⟩
  -- Pick one `N` whose error and whose distance to `L` are each under a third of `δ`.
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.1 hε (δ / 3) (by linarith)
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.1 hL (δ / 3) (by linarith)
  set N := max N₁ N₂ with hN
  have hεN : ε N < δ / 3 := by
    have := hN₁ N (le_max_left _ _)
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (hε0 N)] at this
  have haN : |a N - L| < δ / 3 := by
    have := hN₂ N (le_max_right _ _)
    rwa [Real.dist_eq] at this
  obtain ⟨n₀, hn₀⟩ := Metric.tendsto_atTop.1 (hq N) (δ / 3) (by linarith)
  refine ⟨n₀, fun n hn => ?_⟩
  have hqn : |q N n - a N| < δ / 3 := by
    have := hn₀ n hn
    rwa [Real.dist_eq] at this
  calc dist (p n) L = |p n - L| := Real.dist_eq _ _
    _ = |(p n - q N n) + (q N n - a N) + (a N - L)| := by ring_nf
    _ ≤ |(p n - q N n) + (q N n - a N)| + |a N - L| := abs_add_le _ _
    _ ≤ |p n - q N n| + |q N n - a N| + |a N - L| := by
        gcongr; exact abs_add_le _ _
    _ < δ := by
        have := happrox N n
        linarith

/-! ## `eq:weak-exterior` from a uniform approximation -/

/-- The transfer step in the form `thm:riesz` uses it.  If the normalized power sums of the
rank-`k` zeros are approximated, uniformly in the degree, by families that each converge — which
is what `cor:atomic-compactification` supplies at every rational symbol — then the empirical
zero measures converge weakly to a probability measure carried by `[0,1]`.

The moments of the limit are not named: they are the limits produced by
`exists_tendsto_of_uniform_approx`, one per `ℓ`. -/
theorem exists_tendsto_empirical_of_uniform_approx {M : ℕ → ℕ} {ρ : ∀ n, Fin (M n) → ℝ}
    {μs : ℕ → ProbabilityMeasure ℝ} {q : ℕ → ℕ → ℕ → ℝ} {a ε : ℕ → ℕ → ℝ}
    (hemp : ∀ n, (μs n : Measure ℝ) = empirical (ρ n))
    (hroot : ∀ n j, ρ n j ∈ Set.Icc (0 : ℝ) 1)
    (happrox : ∀ ℓ N n, |(M n : ℝ)⁻¹ * ∑ j, ρ n j ^ ℓ - q ℓ N n| ≤ ε ℓ N)
    (hε : ∀ ℓ, Tendsto (ε ℓ) atTop (𝓝 0))
    (hq : ∀ ℓ N, Tendsto (q ℓ N) atTop (𝓝 (a ℓ N))) :
    ∃ μ : ProbabilityMeasure ℝ,
      (μ : Measure ℝ) (Set.Icc 0 1)ᶜ = 0 ∧ Tendsto μs atTop (𝓝 μ) := by
  refine exists_tendsto_empirical_of_tendsto_powerSum hemp hroot fun ℓ => ?_
  obtain ⟨L, _, hp⟩ :=
    exists_tendsto_of_uniform_approx (happrox ℓ) (hε ℓ) (hq ℓ)
  exact ⟨L, hp⟩

/-! ## Non-vacuity -/

/-- A family meeting every hypothesis of `exists_tendsto_of_uniform_approx` with `ε N ≠ 0` at
every `N`, so the exchange is not being applied to an approximation that is already exact. -/
theorem uniform_approx_nonvacuous :
    ∃ (p : ℕ → ℝ) (q : ℕ → ℕ → ℝ) (a ε : ℕ → ℝ),
      (∀ N n, |p n - q N n| ≤ ε N) ∧ Tendsto ε atTop (𝓝 (0 : ℝ)) ∧
      (∀ N, Tendsto (q N) atTop (𝓝 (a N))) ∧ (∀ N, ε N ≠ 0) := by
  refine ⟨fun n => 1 - ((2 : ℝ)⁻¹) ^ n, fun N n => 1 - ((2 : ℝ)⁻¹) ^ n + ((2 : ℝ)⁻¹) ^ N,
    fun N => 1 + ((2 : ℝ)⁻¹) ^ N, fun N => ((2 : ℝ)⁻¹) ^ N, fun N n => ?_, ?_, fun N => ?_,
    fun N => ?_⟩
  · have : (1 : ℝ) - (2 : ℝ)⁻¹ ^ n - (1 - (2 : ℝ)⁻¹ ^ n + (2 : ℝ)⁻¹ ^ N) = -((2 : ℝ)⁻¹ ^ N) := by
      ring
    rw [this, abs_neg, abs_of_nonneg (by positivity)]
  · exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  · have h : Tendsto (fun n => ((2 : ℝ)⁻¹) ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    simpa using (tendsto_const_nhds.sub h).add (tendsto_const_nhds (x := ((2 : ℝ)⁻¹) ^ N))
  · positivity

end EdreiRecon
