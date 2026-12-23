import EdreiRecon.RankKPowerSums

/-!
# The affine law recovered from its second difference

`RankKPowerSums.exists_tendsto_empirical_of_affine_add_geometric` reaches `eq:weak-exterior` of
`thm:riesz` from the rank-`k` power-sum law

    ∑_j ρ_{n,j}^ℓ = (M n + 1) m_ℓ^{(k)} + γ_ℓ^{(k)} + ε_ℓ(n),   |ε_ℓ(n)| ≤ C_ℓ θ^n,

and that law names two constants.  A proof of it has to produce both: `m_ℓ^{(k)}` is a
coefficient of the branch product `𝔛_k`, and `γ_ℓ^{(k)}` is whatever the expansion of the
`k × k` determinant of `eq:candD` leaves behind.

The weak limit needs neither.  The second difference in `n` annihilates every affine function,
so the entire law follows from a bound with no constant in it,

    |p_ℓ(n + 2) - 2 p_ℓ(n + 1) + p_ℓ(n)| ≤ C_ℓ θ^n,

a statement about the determinant sequence alone.  Summing twice returns `m_ℓ^{(k)}` and
`γ_ℓ^{(k)}` as limits of the first differences and of the affinely corrected sequence, with the
geometric tail intact and the constant inflated by `(1 - θ)^{-2}`.

* `exists_affine_of_geometric_secondDiff` — the implication, quantitatively.
* `exists_tendsto_empirical_of_geometric_secondDiff` — `eq:weak-exterior` from it, for a family
  whose root count is affine in the degree, which is what `eq:Pnk` gives with `M n = n - k`.
* `geometric_secondDiff_nonvacuous` — a sequence meeting the hypothesis whose second difference
  vanishes at no `n`, so the reduction is not the affine law in disguise.

Mathlib supplies both halves of the summation through `cauchySeq_of_le_geometric` and
`dist_le_of_le_geometric_of_tendsto`, which is why each half is four lines; what it does not
supply, and what is not proved here, is the hypothesis.  That remains the whole of the gap at
rank `k > 1`, now in the form of a decay estimate for a second difference of staircase
determinants rather than an asymptotic expansion with named constants.

Sorry-free.
-/

open MeasureTheory Filter Topology

namespace EdreiRecon

/-! ## Two summations -/

/-- A sequence whose second difference is bounded by `C θ^n` with `θ < 1` is affine up to a
geometrically small error, with the constant inflated by `(1 - θ)^{-2}`.  Neither the slope nor
the intercept appears in the hypothesis: both are produced, as the limit of the first
differences and the limit of what remains after the slope is removed. -/
theorem exists_affine_of_geometric_secondDiff {s : ℕ → ℝ} {C θ : ℝ} (hθ : θ < 1)
    (hdiff : ∀ n, |s (n + 2) - 2 * s (n + 1) + s n| ≤ C * θ ^ n) :
    ∃ A B : ℝ, ∀ n, |s n - (A * (n : ℝ) + B)| ≤ C / (1 - θ) ^ 2 * θ ^ n := by
  -- The first differences are Cauchy, at the rate of the second differences.
  set d : ℕ → ℝ := fun n => s (n + 1) - s n with hd
  have hu : ∀ n, dist (d n) (d (n + 1)) ≤ C * θ ^ n := by
    intro n
    have hrw : d n - d (n + 1) = -(s (n + 2) - 2 * s (n + 1) + s n) := by
      simp only [hd]; ring
    rw [Real.dist_eq, hrw, abs_neg]
    exact hdiff n
  obtain ⟨A, hA⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric θ C hθ hu)
  have hdA : ∀ n, |d n - A| ≤ C * θ ^ n / (1 - θ) := fun n => by
    simpa [Real.dist_eq] using dist_le_of_le_geometric_of_tendsto θ C hθ hu hA n
  -- Removing the slope leaves a sequence whose steps carry that same rate, so it is Cauchy too.
  set F : ℕ → ℝ := fun n => s n - s 0 - A * (n : ℝ) with hF
  have hFstep : ∀ n, dist (F n) (F (n + 1)) ≤ C / (1 - θ) * θ ^ n := by
    intro n
    have hrw : F n - F (n + 1) = -(d n - A) := by
      simp only [hF, hd]; push_cast; ring
    rw [Real.dist_eq, hrw, abs_neg]
    calc |d n - A| ≤ C * θ ^ n / (1 - θ) := hdA n
      _ = C / (1 - θ) * θ ^ n := by ring
  obtain ⟨B, hB⟩ :=
    cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric θ (C / (1 - θ)) hθ hFstep)
  refine ⟨A, s 0 + B, fun n => ?_⟩
  have hdist := dist_le_of_le_geometric_of_tendsto θ (C / (1 - θ)) hθ hFstep hB n
  rw [Real.dist_eq] at hdist
  have hrw : s n - (A * (n : ℝ) + (s 0 + B)) = F n - B := by simp only [hF]; ring
  rw [hrw]
  calc |F n - B| ≤ C / (1 - θ) * θ ^ n / (1 - θ) := hdist
    _ = C / (1 - θ) ^ 2 * θ ^ n := by rw [sq, ← div_div]; ring

/-! ## `eq:weak-exterior` from the second difference -/

/-- **`eq:weak-exterior` from a second-difference bound.**  If the power sums of the zeros have
geometrically decaying second differences in the degree, and the number of zeros is affine in
the degree as `eq:Pnk` makes it, then the empirical zero measures converge weakly to a
probability measure carried by `[0,1]`.

Against `exists_tendsto_empirical_of_affine_add_geometric` this trades the two unknown constants
of the law for the single hypothesis that annihilates them. -/
theorem exists_tendsto_empirical_of_geometric_secondDiff {M : ℕ → ℕ} {ρ : ∀ n, Fin (M n) → ℝ}
    {C : ℕ → ℝ} {θ c : ℝ} {μs : ℕ → ProbabilityMeasure ℝ}
    (hM : Tendsto M atTop atTop) (hM0 : ∀ n, M n ≠ 0)
    (hMlin : ∀ n, (M n : ℝ) + 1 = (n : ℝ) + c)
    (hemp : ∀ n, (μs n : Measure ℝ) = empirical (ρ n))
    (hroot : ∀ n j, ρ n j ∈ Set.Icc (0 : ℝ) 1)
    (hθ0 : 0 ≤ θ) (hθ1 : θ < 1)
    (hdiff : ∀ ℓ, 1 ≤ ℓ → ∀ n,
      |(∑ j, ρ (n + 2) j ^ ℓ) - 2 * (∑ j, ρ (n + 1) j ^ ℓ) + ∑ j, ρ n j ^ ℓ| ≤ C ℓ * θ ^ n) :
    ∃ μ : ProbabilityMeasure ℝ,
      (μ : Measure ℝ) (Set.Icc 0 1)ᶜ = 0 ∧ Tendsto μs atTop (𝓝 μ) := by
  refine exists_tendsto_empirical_of_tendsto_powerSum hemp hroot fun ℓ => ?_
  rcases Nat.eq_zero_or_pos ℓ with rfl | hℓ
  · refine ⟨1, ?_⟩
    have hconst : ∀ n, (M n : ℝ)⁻¹ * ∑ _j : Fin (M n), ρ n _j ^ 0 = 1 := fun n => by
      have hn : (M n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hM0 n)
      simp [inv_mul_cancel₀ hn]
    simpa only [hconst] using tendsto_const_nhds
  · obtain ⟨A, B, hAB⟩ :=
      exists_affine_of_geometric_secondDiff (s := fun n => ∑ j, ρ n j ^ ℓ) hθ1 (hdiff ℓ hℓ)
    refine ⟨A, tendsto_normalized_powerSum_of_affine_add_error (mom := A) (γ := B - c * A)
      (ε := fun n => (∑ j, ρ n j ^ ℓ) - (A * (n : ℝ) + B)) hM hM0 (fun n => ?_) ?_⟩
    · rw [hMlin n]; ring
    · exact tendsto_inv_mul_of_geometric hM0 hθ0 hθ1 fun n => hAB n

/-! ## Non-vacuity -/

/-- The hypothesis is satisfiable with a second difference vanishing at no `n`, so the reduction
is not the exact affine law of `eq:exact-powers` under another name: `s n = n + 2^{-n}` has
second difference `2^{-n}/4`. -/
theorem geometric_secondDiff_nonvacuous :
    ∃ (s : ℕ → ℝ) (C θ : ℝ), θ < 1 ∧
      (∀ n, |s (n + 2) - 2 * s (n + 1) + s n| ≤ C * θ ^ n) ∧
      (∀ n, s (n + 2) - 2 * s (n + 1) + s n ≠ 0) := by
  have hval : ∀ n : ℕ, ((n : ℝ) + 2 + (2 : ℝ)⁻¹ ^ (n + 2))
      - 2 * ((n : ℝ) + 1 + (2 : ℝ)⁻¹ ^ (n + 1)) + ((n : ℝ) + (2 : ℝ)⁻¹ ^ n)
      = 4⁻¹ * (2 : ℝ)⁻¹ ^ n := by
    intro n
    rw [pow_succ, pow_succ]
    ring
  have hpos : ∀ n : ℕ, (0 : ℝ) < 4⁻¹ * (2 : ℝ)⁻¹ ^ n := fun n => by positivity
  refine ⟨fun n => (n : ℝ) + (2 : ℝ)⁻¹ ^ n, 4⁻¹, 2⁻¹, by norm_num, fun n => ?_, fun n => ?_⟩
  · dsimp only
    push_cast
    rw [hval n, abs_of_pos (hpos n)]
  · dsimp only
    push_cast
    rw [hval n]
    exact ne_of_gt (hpos n)

end EdreiRecon
