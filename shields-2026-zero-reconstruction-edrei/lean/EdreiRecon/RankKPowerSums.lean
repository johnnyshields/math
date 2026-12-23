import EdreiRecon.WeakLimit

/-!
# Power sums that are affine up to a vanishing correction

Formalizes `shields-2026-zero-reconstruction-edrei.tex`, the weak convergence `eq:weak-exterior`
of `thm:riesz` at rank `k > 1`, reduced to a single asymptotic statement about the power sums of
the rank-`k` zeros.

`WeakLimit.exists_tendsto_empirical_of_exact_powers` reads `eq:exact-powers` as an **exact**
affine law, `∑_j ρ_{n,j}^ℓ = (n+1) m_ℓ + γ_ℓ`, which is what `lem:reversed` delivers at rank one
and what `thm:power-sums` consumes.  At rank `k > 1` the reversed rank-`k` polynomial is a
`k × k` determinant of the rank-one series (`DualJacobiTrudi.candMinor_eq_staircaseMinor`), and
the affine law acquires a correction: the power sums are

    ∑_j ρ_{n,j}^ℓ = (n + 1) m_ℓ^{(k)} + γ_ℓ^{(k)} + ε_ℓ(n),

with `ε_ℓ(n)` no longer zero.  Everything `eq:weak-exterior` needs of the correction is that it
is `o(n)`; the determinant expansion supplies far more, an `ε_ℓ(n)` decaying geometrically.  So
this file weakens the hypothesis of `exists_tendsto_empirical_of_exact_powers` in exactly that
direction and no further:

* `tendsto_normalized_powerSum_of_affine_add_error` — the normalized power sums converge to
  `m_ℓ` as soon as `ε_ℓ(n)/M n → 0`.
* `exists_tendsto_empirical_of_affine_add_error` — with the zeros in `[0,1]`, the empirical
  measures then converge weakly to a probability measure on `[0,1]` whose `ℓ`-th moment is
  `m_ℓ`.  This is `eq:weak-exterior` with the rank-`k` power-sum asymptotics as its only input.
* `tendsto_inv_mul_of_geometric` and `exists_tendsto_empirical_of_affine_add_geometric` — the
  geometric form, `|ε_ℓ(n)| ≤ C_ℓ θ^n` with `θ < 1`, which is the shape a branch-product
  expansion of the `k × k` determinant produces: the subdominant branch cluster contributes at
  the ratio of two branch moduli.
* `exists_tendsto_empirical_of_exact_powers'` — `eq:exact-powers` recovered as the case
  `ε = 0`, so the generalization is genuine and nothing above is a restatement.
* `affine_add_geometric_nonvacuous` — a family meeting every hypothesis with `ε_ℓ(n) ≠ 0` at
  every `ℓ` and every `n`, so the bundle is not the exact law in disguise.

What is **not** proved here, and what `thm:riesz` still quotes at rank `k > 1`, is the estimate
itself: that the rank-`k` power sums obey the displayed law with `ε_ℓ(n)/n → 0`.  The rank-one
case is `ReversedPolynomial.exact_power_sums`, with `ε = 0`.  The algebra carrying rank one to
rank `k` is proved — `DualJacobiTrudi.candMinor_eq_staircaseMinor` is the `k × k` determinant of
the rank-one series and `DualJacobiTrudi.det_pencil_eq_staircaseMinor` its pencil form — but the
step from the determinant to the asymptotics of its log-coefficients is an asymptotic
separation of the branch clusters, not an algebraic identity, and it is that step which is
absent.  `EdreiRecon.PotentialTheory.missing_of_tendsto_powerSum` is what consumes the
conclusion below, so the hypothesis `hpow` here is the whole of the remaining gap.

Sorry-free.
-/

open MeasureTheory Filter Topology Set

namespace EdreiRecon

/-! ## The correction, and what it costs -/

/-- The normalized power sums converge to `m_ℓ` when the exact affine law of `eq:exact-powers`
holds up to a correction `ε` that is `o(M n)`.  With `ε = 0` this is
`WeakLimit.tendsto_normalized_powerSum_of_exact_powers`. -/
theorem tendsto_normalized_powerSum_of_affine_add_error {M : ℕ → ℕ} {ρ : ∀ n, Fin (M n) → ℝ}
    {mom γ : ℝ} {ε : ℕ → ℝ} {ℓ : ℕ}
    (hM : Tendsto M atTop atTop) (hM0 : ∀ n, M n ≠ 0)
    (hpow : ∀ n, ∑ j, ρ n j ^ ℓ = ((M n : ℝ) + 1) * mom + γ + ε n)
    (herr : Tendsto (fun n => (M n : ℝ)⁻¹ * ε n) atTop (𝓝 0)) :
    Tendsto (fun n => (M n : ℝ)⁻¹ * ∑ j, ρ n j ^ ℓ) atTop (𝓝 mom) := by
  have hinv : Tendsto (fun n => (M n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hM)
  have hrw : ∀ n, (M n : ℝ)⁻¹ * ∑ j, ρ n j ^ ℓ
      = mom + ((M n : ℝ)⁻¹ * (mom + γ) + (M n : ℝ)⁻¹ * ε n) := by
    intro n
    have hn : (M n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hM0 n)
    rw [hpow n]
    field_simp
    ring
  simp_rw [hrw]
  simpa using tendsto_const_nhds.add ((hinv.mul_const (mom + γ)).add herr)

/-- A correction bounded by a geometric sequence is `o(M n)` for any family with at least one
root at every stage.  This is the shape the `k × k` determinant of `eq:candD` produces: the
subdominant branch cluster contributes at a fixed ratio of branch moduli, so the whole
correction decays at that rate. -/
theorem tendsto_inv_mul_of_geometric {M : ℕ → ℕ} {ε : ℕ → ℝ} {C θ : ℝ}
    (hM0 : ∀ n, M n ≠ 0) (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) (herr : ∀ n, |ε n| ≤ C * θ ^ n) :
    Tendsto (fun n => (M n : ℝ)⁻¹ * ε n) atTop (𝓝 0) := by
  have hbound : ∀ n, ‖(M n : ℝ)⁻¹ * ε n‖ ≤ C * θ ^ n := by
    intro n
    have h1 : (1 : ℝ) ≤ (M n : ℝ) := by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr (hM0 n)
    have hpos : (0 : ℝ) < (M n : ℝ) := lt_of_lt_of_le zero_lt_one h1
    have hinv : (M n : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h1
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos)]
    exact le_trans (mul_le_of_le_one_left (abs_nonneg _) hinv) (herr n)
  refine squeeze_zero_norm hbound ?_
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hθ0 hθ1).const_mul C

/-! ## `eq:weak-exterior` from the corrected power sums -/

/-- **`eq:weak-exterior` at rank `k`, from the power-sum asymptotics.**  If the power sums of the
zeros obey the affine law of `eq:exact-powers` up to a correction that is `o(M n)`, and every
zero lies in `[0,1]`, then the empirical zero measures converge weakly to a probability measure
on `[0,1]` with `∫ p^ℓ dμ = m_ℓ` for every `ℓ ≥ 1`.

At rank one the correction is zero and this is `thm:power-sums`
(`WeakLimit.exists_tendsto_empirical_of_exact_powers`).  At rank `k > 1` the hypothesis `hpow`
together with `herr` is what `thm:riesz` quotes; `PotentialTheory.missing_of_tendsto_powerSum`
turns the conclusion into the two fields of `Potential.Missing`. -/
theorem exists_tendsto_empirical_of_affine_add_error {M : ℕ → ℕ} {ρ : ∀ n, Fin (M n) → ℝ}
    {mom γ : ℕ → ℝ} {ε : ℕ → ℕ → ℝ} {μs : ℕ → ProbabilityMeasure ℝ}
    (hM : Tendsto M atTop atTop) (hM0 : ∀ n, M n ≠ 0)
    (hemp : ∀ n, (μs n : Measure ℝ) = empirical (ρ n))
    (hroot : ∀ n j, ρ n j ∈ Set.Icc (0 : ℝ) 1)
    (hpow : ∀ ℓ, 1 ≤ ℓ → ∀ n, ∑ j, ρ n j ^ ℓ = ((M n : ℝ) + 1) * mom ℓ + γ ℓ + ε ℓ n)
    (herr : ∀ ℓ, 1 ≤ ℓ → Tendsto (fun n => (M n : ℝ)⁻¹ * ε ℓ n) atTop (𝓝 0)) :
    ∃ μ : ProbabilityMeasure ℝ, (μ : Measure ℝ) (Set.Icc 0 1)ᶜ = 0 ∧
      Tendsto μs atTop (𝓝 μ) ∧ ∀ ℓ, 1 ≤ ℓ → ∫ p, p ^ ℓ ∂(μ : Measure ℝ) = mom ℓ := by
  have hcompl : ∀ n, (μs n : Measure ℝ) (Set.Icc 0 1)ᶜ = 0 := fun n => by
    rw [hemp n]; exact empirical_compl_eq_zero measurableSet_Icc (hroot n)
  have hzero : Tendsto (fun n => (M n : ℝ)⁻¹ * ∑ _j : Fin (M n), ρ n _j ^ 0) atTop (𝓝 1) := by
    have hconst : ∀ n, (M n : ℝ)⁻¹ * ∑ _j : Fin (M n), ρ n _j ^ 0 = 1 := fun n => by
      have hn : (M n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hM0 n)
      simp [inv_mul_cancel₀ hn]
    simpa only [hconst] using tendsto_const_nhds
  obtain ⟨μ, hμ, hlim⟩ := exists_tendsto_empirical_of_tendsto_powerSum hemp hroot fun ℓ => by
    rcases Nat.eq_zero_or_pos ℓ with rfl | hℓ
    · exact ⟨1, hzero⟩
    · exact ⟨mom ℓ,
        tendsto_normalized_powerSum_of_affine_add_error hM hM0 (hpow ℓ hℓ) (herr ℓ hℓ)⟩
  refine ⟨μ, hμ, hlim, fun ℓ hℓ => ?_⟩
  have hmom : Tendsto (fun n => ∫ p, p ^ ℓ ∂(μs n : Measure ℝ)) atTop
      (𝓝 (∫ p, p ^ ℓ ∂(μ : Measure ℝ))) :=
    tendsto_integral_of_tendsto zero_le_one hcompl hμ hlim (by fun_prop)
  have hlaw : Tendsto (fun n => ∫ p, p ^ ℓ ∂(μs n : Measure ℝ)) atTop (𝓝 (mom ℓ)) := by
    simp_rw [hemp, integral_pow_empirical]
    exact tendsto_normalized_powerSum_of_affine_add_error hM hM0 (hpow ℓ hℓ) (herr ℓ hℓ)
  exact tendsto_nhds_unique hmom hlaw

/-- The geometric form of the previous theorem: the correction is bounded by `C_ℓ θ^n` with a
single `θ < 1` shared by every `ℓ`.  This is what a branch-product expansion of the reversed
rank-`k` polynomial delivers, `θ` being a ratio of branch moduli. -/
theorem exists_tendsto_empirical_of_affine_add_geometric {M : ℕ → ℕ} {ρ : ∀ n, Fin (M n) → ℝ}
    {mom γ C : ℕ → ℝ} {ε : ℕ → ℕ → ℝ} {θ : ℝ} {μs : ℕ → ProbabilityMeasure ℝ}
    (hM : Tendsto M atTop atTop) (hM0 : ∀ n, M n ≠ 0)
    (hemp : ∀ n, (μs n : Measure ℝ) = empirical (ρ n))
    (hroot : ∀ n j, ρ n j ∈ Set.Icc (0 : ℝ) 1)
    (hθ0 : 0 ≤ θ) (hθ1 : θ < 1)
    (hpow : ∀ ℓ, 1 ≤ ℓ → ∀ n, ∑ j, ρ n j ^ ℓ = ((M n : ℝ) + 1) * mom ℓ + γ ℓ + ε ℓ n)
    (herr : ∀ ℓ, 1 ≤ ℓ → ∀ n, |ε ℓ n| ≤ C ℓ * θ ^ n) :
    ∃ μ : ProbabilityMeasure ℝ, (μ : Measure ℝ) (Set.Icc 0 1)ᶜ = 0 ∧
      Tendsto μs atTop (𝓝 μ) ∧ ∀ ℓ, 1 ≤ ℓ → ∫ p, p ^ ℓ ∂(μ : Measure ℝ) = mom ℓ :=
  exists_tendsto_empirical_of_affine_add_error hM hM0 hemp hroot hpow fun ℓ hℓ =>
    tendsto_inv_mul_of_geometric hM0 hθ0 hθ1 (herr ℓ hℓ)

/-- `eq:exact-powers` is the case `ε = 0`, so `thm:power-sums` factors through the corrected
statement and the weakening is genuine. -/
theorem exists_tendsto_empirical_of_exact_powers' {M : ℕ → ℕ} {ρ : ∀ n, Fin (M n) → ℝ}
    {mom γ : ℕ → ℝ} {μs : ℕ → ProbabilityMeasure ℝ}
    (hM : Tendsto M atTop atTop) (hM0 : ∀ n, M n ≠ 0)
    (hemp : ∀ n, (μs n : Measure ℝ) = empirical (ρ n))
    (hroot : ∀ n j, ρ n j ∈ Set.Icc (0 : ℝ) 1)
    (hpow : ∀ ℓ, 1 ≤ ℓ → ∀ n, ∑ j, ρ n j ^ ℓ = ((M n : ℝ) + 1) * mom ℓ + γ ℓ) :
    ∃ μ : ProbabilityMeasure ℝ, (μ : Measure ℝ) (Set.Icc 0 1)ᶜ = 0 ∧
      Tendsto μs atTop (𝓝 μ) ∧ ∀ ℓ, 1 ≤ ℓ → ∫ p, p ^ ℓ ∂(μ : Measure ℝ) = mom ℓ :=
  exists_tendsto_empirical_of_affine_add_error (ε := fun _ _ => 0) hM hM0 hemp hroot
    (fun ℓ hℓ n => by rw [hpow ℓ hℓ n, add_zero]) fun _ _ => by simp

/-! ## Non-vacuity -/

/-- The hypothesis bundle of `exists_tendsto_empirical_of_affine_add_geometric` is satisfiable
with a correction that vanishes at no `ℓ` and no `n`, so it is not the exact law of
`eq:exact-powers` in disguise: `n + 1` zeros, all but one at `1/2` and the remaining one at
`2^{-n}`, give `m_ℓ = 2^{-ℓ}`, `γ_ℓ = -2^{1-ℓ}` and `ε_ℓ(n) = 2^{-nℓ}`. -/
theorem affine_add_geometric_nonvacuous :
    ∃ (M : ℕ → ℕ) (ρ : ∀ n, Fin (M n) → ℝ) (mom γ : ℕ → ℝ) (ε : ℕ → ℕ → ℝ)
      (μs : ℕ → ProbabilityMeasure ℝ),
      Tendsto M atTop atTop ∧ (∀ n, M n ≠ 0) ∧
      (∀ n, (μs n : Measure ℝ) = empirical (ρ n)) ∧
      (∀ n j, ρ n j ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ ℓ, 1 ≤ ℓ → ∀ n, ∑ j, ρ n j ^ ℓ = ((M n : ℝ) + 1) * mom ℓ + γ ℓ + ε ℓ n) ∧
      (∀ ℓ, 1 ≤ ℓ → ∀ n, |ε ℓ n| ≤ 1 * (2 : ℝ)⁻¹ ^ n) ∧
      (∀ ℓ n, ε ℓ n ≠ 0) := by
  classical
  set ρ : ∀ n : ℕ, Fin (n + 1) → ℝ :=
    fun n j => if (j : ℕ) = 0 then (2 : ℝ)⁻¹ ^ n else (2 : ℝ)⁻¹ with hρ
  have hhalf : (0 : ℝ) < (2 : ℝ)⁻¹ := by norm_num
  have hpow_mem : ∀ n : ℕ, (2 : ℝ)⁻¹ ^ n ∈ Set.Icc (0 : ℝ) 1 :=
    fun n => ⟨le_of_lt (pow_pos hhalf n), pow_le_one₀ (le_of_lt hhalf) (by norm_num)⟩
  have hprob : ∀ n : ℕ, IsProbabilityMeasure (empirical (ρ n)) :=
    fun n => isProbabilityMeasure_empirical (Nat.succ_ne_zero n) _
  -- The power sum splits off the single moving zero from the `n` zeros at `1/2`.
  have hsum : ∀ (ℓ n : ℕ), ∑ j, ρ n j ^ ℓ
      = ((2 : ℝ)⁻¹ ^ ℓ) ^ n + (n : ℝ) * (2 : ℝ)⁻¹ ^ ℓ := by
    intro ℓ n
    rw [Fin.sum_univ_succ]
    have h0 : ρ n 0 = (2 : ℝ)⁻¹ ^ n := by simp [hρ]
    have hs : ∀ i : Fin n, ρ n i.succ = (2 : ℝ)⁻¹ := by
      intro i
      simp [hρ]
    simp only [h0, hs, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← pow_mul, ← pow_mul, Nat.mul_comm]
  refine ⟨fun n => n + 1, ρ, fun ℓ => (2 : ℝ)⁻¹ ^ ℓ, fun ℓ => -(2 * (2 : ℝ)⁻¹ ^ ℓ),
    fun ℓ n => ((2 : ℝ)⁻¹ ^ ℓ) ^ n, fun n => ⟨_, hprob n⟩, tendsto_add_atTop_nat 1,
    fun n => Nat.succ_ne_zero n, fun _ => rfl, ?_, ?_, ?_, ?_⟩
  · intro n j
    rcases eq_or_ne j 0 with hj | hj
    · have hval : ρ n j = (2 : ℝ)⁻¹ ^ n := by simp [hρ, hj]
      rw [hval]
      exact hpow_mem n
    · have hval : ρ n j = (2 : ℝ)⁻¹ := by simp [hρ, hj]
      rw [hval]
      constructor <;> norm_num
  · intro ℓ _ n
    rw [hsum ℓ n]
    push_cast
    ring
  · intro ℓ hℓ n
    have hbase : (2 : ℝ)⁻¹ ^ ℓ ≤ (2 : ℝ)⁻¹ ^ 1 :=
      pow_le_pow_of_le_one (le_of_lt hhalf) (by norm_num) hℓ
    rw [abs_of_pos (pow_pos (pow_pos hhalf ℓ) n), one_mul]
    calc ((2 : ℝ)⁻¹ ^ ℓ) ^ n ≤ ((2 : ℝ)⁻¹ ^ 1) ^ n :=
          pow_le_pow_left₀ (le_of_lt (pow_pos hhalf ℓ)) hbase n
      _ = (2 : ℝ)⁻¹ ^ n := by rw [pow_one]
  · intro ℓ n
    exact ne_of_gt (pow_pos (pow_pos hhalf ℓ) n)

end EdreiRecon
