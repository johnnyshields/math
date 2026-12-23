/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
-/
import EdreiRecon.FunctorLimit
import EdreiRecon.TerminalAnchor

/-!
# `cor:functor-limit` at the unbalanced terminal ranks

Formalizes `shields-2026-zero-reconstruction-edrei.tex`, §5.5 (`cor:functor-limit`) and
`cor:atomic-compactification`, on the two terminal strata where the numerator and the
denominator degrees differ.

`FunctorLimit` proves `eq:Tk-mu` at the balanced terminal rank `a = b = R`, where every zero
of `𝒟_{n,R}` away from the `p^R` factor is the collapse point.  The unbalanced strata were
left to the multiplicity closed forms `δ₀(n,k)`, `δ₁(n,k)`, which this paper quotes from the
classification and does not display.  They do not need them: with `eq:terminal-resultant`
proved (`TerminalAnchor.staircaseMinor_terminal_anchor`) the terminal factorization is exact
on both strata, and the zeros and their multiplicities are read straight off it.

* **Numerator-dominant `b < a`, terminal rank `R = a`.**  `𝒟_{n,R}(p) = K_{A,C}A_*^{n-b}p^n`
  by `terminal_staircaseMinor_numer_of_roots`, with `K_{A,C} > 0` and `A_* > 0`, so `p = 0`
  is the only zero at every `n` (`eq_zero_of_staircaseMinor_eq_zero_numer`).  The transform is
  the point mass `δ_0` and the limit is `δ_0`, because the sequence does not move.
* **Denominator-dominant `a < b`, terminal rank `R = b`.**  `𝒟_{n,R}(p)` carries `p^b` and
  `(1-p)^{n-b}` and nothing else that can vanish, so every zero is `0` or `1`
  (`eq_zero_or_one_of_staircaseMinor_eq_zero_denom`), with those multiplicities.  The
  transform is `(b/n)δ_0 + ((n-b)/n)δ_1` and tends to `δ_1`
  (`tendsto_transform_terminal_denom`): the mass at the origin is `b/n`, which is where the
  fixed numerator degree enters, and it vanishes.  This is `cor:atomic-compactification`'s
  escape of the mass to an endpoint on the terminal stratum, reached from the factorization
  rather than from the multiplicity count.

The weak limit is the moment criterion on `[0,1]`
(`Shields.tendsto_iff_tendsto_integral_pow`), which the empirical measures are eligible for
because their support sits in `{0,1}` at every `n`.  Only the fraction `(n-b)/n → 1` enters.

Sorry-free.
-/

open MeasureTheory Filter Topology Set

namespace EdreiRecon

/-! ## Zero location on the two unbalanced strata -/

section ZeroLocation

/-- **The numerator-dominant terminal stratum has all its zeros at the origin.**  For `b < a`
the terminal rank is `R = a` and `𝒟_{n,R}(p) = K_{A,C}A_*^{n-b}p^n` with both constants
positive, so `p = 0` is the only zero. -/
theorem eq_zero_of_staircaseMinor_eq_zero_numer {a b : ℕ} (α : Fin a → ℝ) (β : Fin b → ℝ)
    (hα : ∀ i, 0 < α i) (hβ : ∀ j, 0 < β j) (hab : b < a) (j : ℕ) {p : ℝ}
    (hzero : staircaseMinor p (ratSymbol (numerPoly α) (denomPoly β)) a (b + j) = 0) :
    p = 0 := by
  have hK : (0 : ℝ) < terminalConst α β a := terminalConst_pos hα hβ
  have hA : (0 : ℝ) < ∏ i, α i := Finset.prod_pos fun i _ => hα i
  rw [terminal_staircaseMinor_numer_of_roots α β p hab j] at hzero
  rcases mul_eq_zero.mp hzero with h | h
  · rcases mul_eq_zero.mp h with h' | h'
    · exact absurd h' (ne_of_gt hK)
    · exact absurd (pow_eq_zero_iff'.mp h').1 (ne_of_gt hA)
  · exact (pow_eq_zero_iff'.mp h).1

/-- **The denominator-dominant terminal stratum has all its zeros at the two endpoints.**  For
`a < b` the terminal rank is `R = b` and `𝒟_{n,R}(p)` is a nonzero constant times
`p^b(1-p)^{n-b}`, so every zero is `0` or `1`. -/
theorem eq_zero_or_one_of_staircaseMinor_eq_zero_denom {a b : ℕ} (α : Fin a → ℝ)
    (β : Fin b → ℝ) (hα : ∀ i, 0 < α i) (hβ : ∀ j, 0 < β j) (hab : a < b) (j : ℕ) {p : ℝ}
    (hzero : staircaseMinor p (ratSymbol (numerPoly α) (denomPoly β)) b (b + j) = 0) :
    p = 0 ∨ p = 1 := by
  have hK : (0 : ℝ) < terminalConst α β b := terminalConst_pos hα hβ
  have hB : (0 : ℝ) < ∏ i, β i := Finset.prod_pos fun i _ => hβ i
  rw [terminal_staircaseMinor_denom_of_roots α β p hab j] at hzero
  rcases mul_eq_zero.mp hzero with h | h
  · rcases mul_eq_zero.mp h with h' | h'
    · rcases mul_eq_zero.mp h' with h'' | h''
      · rcases mul_eq_zero.mp h'' with h₁ | h₁
        · exact absurd (pow_eq_zero_iff'.mp h₁).1 (by norm_num)
        · exact absurd h₁ (ne_of_gt hK)
      · exact absurd (pow_eq_zero_iff'.mp h'').1 (ne_of_gt hB)
    · exact Or.inl (pow_eq_zero_iff'.mp h').1
  · exact Or.inr (by linarith [sub_eq_zero.mp (pow_eq_zero_iff'.mp h).1])

end ZeroLocation

/-! ## The two-atom empirical measure -/

section TwoAtom

/-- The root family of the denominator-dominant stratum: `b` zeros at the origin and `j` at
`1`, as `eq:terminal-general` factors `𝒟_{b+j,b}` into `p^b(1-p)^j`. -/
noncomputable def zeroOneRoots (b j : ℕ) : Fin (b + j) → ℝ :=
  fun i => if (i : ℕ) < b then 0 else 1

theorem zeroOneRoots_mem_Icc (b j : ℕ) (i : Fin (b + j)) :
    zeroOneRoots b j i ∈ Set.Icc (0 : ℝ) 1 := by
  rw [zeroOneRoots]
  split_ifs <;> simp

theorem sum_pow_zeroOneRoots (b j : ℕ) {k : ℕ} (hk : k ≠ 0) :
    ∑ i, zeroOneRoots b j i ^ k = (j : ℝ) := by
  rw [Fin.sum_univ_add]
  have hleft : ∀ i : Fin b, zeroOneRoots b j (Fin.castAdd j i) ^ k = 0 := fun i => by
    rw [zeroOneRoots, ite_eq_left (by simp), zero_pow hk]
  have hright : ∀ i : Fin j, zeroOneRoots b j (Fin.natAdd b i) ^ k = 1 := fun i => by
    rw [zeroOneRoots, ite_eq_right (by simp), one_pow]
  simp only [hleft, hright, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one, mul_zero, zero_add]

/-- The moments of the two-atom empirical measure: the mass at `1` is `j/(b+j)`, and the atom
at the origin contributes nothing past `k = 0`. -/
theorem integral_pow_empirical_zeroOneRoots (b j : ℕ) {k : ℕ} (hk : k ≠ 0) :
    ∫ x, x ^ k ∂(empirical (zeroOneRoots b j)) = (j : ℝ) / ((b : ℝ) + (j : ℝ)) := by
  rw [integral_empirical, sum_pow_zeroOneRoots b j hk]
  push_cast
  rw [div_eq_inv_mul]

/-- `j/(b+j) → 1`: the atom at the origin has fixed multiplicity `b`, so its share of the mass
vanishes. -/
theorem tendsto_frac_atTop (b : ℕ) :
    Tendsto (fun j : ℕ => (j : ℝ) / ((b : ℝ) + (j : ℝ))) atTop (𝓝 1) := by
  have hb : Tendsto (fun j : ℕ => (b : ℝ) / (j : ℝ) + 1) atTop (𝓝 (0 + 1)) :=
    (tendsto_const_div_atTop_nhds_zero_nat (b : ℝ)).add tendsto_const_nhds
  rw [zero_add] at hb
  have hdiv : Tendsto (fun j : ℕ => (1 : ℝ) / ((b : ℝ) / (j : ℝ) + 1)) atTop (𝓝 (1 / 1)) :=
    tendsto_const_nhds.div hb one_ne_zero
  rw [div_one] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with j hj
  have hjpos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj
  have hbj : (0 : ℝ) < (b : ℝ) + (j : ℝ) := by
    have := Nat.cast_nonneg (α := ℝ) b
    linarith
  field_simp

/-- **The two-atom transform converges to the point mass at `1`.**  Moment convergence on the
fixed compact `[0,1]`, which is legitimate because every root is `0` or `1`. -/
theorem tendsto_empirical_zeroOne (b : ℕ) {μs : ℕ → ProbabilityMeasure ℝ}
    {μ : ProbabilityMeasure ℝ} (hm : ∀ j, b + j ≠ 0)
    (hemp : ∀ j, (μs j : Measure ℝ) = empirical (zeroOneRoots b j))
    (hμ : (μ : Measure ℝ) = Measure.dirac 1) :
    Tendsto μs atTop (𝓝 μ) := by
  have hsupp : ∀ j, (μs j : Measure ℝ) (Set.Icc (0 : ℝ) 1)ᶜ = 0 := fun j => by
    rw [hemp j]
    exact empirical_compl_eq_zero measurableSet_Icc (zeroOneRoots_mem_Icc b j)
  have hμsupp : (μ : Measure ℝ) (Set.Icc (0 : ℝ) 1)ᶜ = 0 := by
    rw [hμ, Measure.dirac_apply' _ measurableSet_Icc.compl,
      Set.indicator_of_notMem (by simp)]
  refine (Shields.tendsto_iff_tendsto_integral_pow (a := (0 : ℝ)) (b := 1) (by norm_num)
    hsupp hμsupp).mpr fun k => ?_
  have hrhs : ∫ x, x ^ k ∂(μ : Measure ℝ) = 1 := by
    rw [hμ, integral_dirac, one_pow]
  rw [hrhs]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have hone : ∀ j, ∫ x, x ^ 0 ∂(μs j : Measure ℝ) = 1 := fun j => by
      have : IsProbabilityMeasure (μs j : Measure ℝ) := by
        rw [hemp j]; exact isProbabilityMeasure_empirical (hm j) _
      simp
    simp only [hone]
    exact tendsto_const_nhds
  · have hval : ∀ j, ∫ x, x ^ k ∂(μs j : Measure ℝ) = (j : ℝ) / ((b : ℝ) + (j : ℝ)) :=
      fun j => by
        rw [hemp j]
        exact integral_pow_empirical_zeroOneRoots b j (by omega)
    simpa [hval] using tendsto_frac_atTop b

end TwoAtom

/-! ## `cor:functor-limit` on the two unbalanced strata -/

section Transform

/-- **`cor:functor-limit`, the numerator-dominant terminal rank `R = a > b`.**
`𝒯_{n,R}(μ_f) = δ_0` at every `n`, and the limit is `δ_0`.

The zeros are not assumed to sit anywhere: the hypothesis is that each `ρ n i` is a zero of
the terminal minor `𝒟_{b+n,a}`, and `eq_zero_of_staircaseMinor_eq_zero_numer` puts it at the
origin.  Once they are all there the measure step is the constant one, which is
`tendsto_transform_terminal_balanced` at `c = 0`. -/
theorem tendsto_transform_terminal_numer {a b : ℕ} (α : Fin a → ℝ) (β : Fin b → ℝ)
    (hα : ∀ i, 0 < α i) (hβ : ∀ j, 0 < β j) (hab : b < a)
    {m : ℕ → ℕ} (hm : ∀ n, m n ≠ 0) {ρ : ∀ n, Fin (m n) → ℝ}
    (hroot : ∀ n i, staircaseMinor (ρ n i) (ratSymbol (numerPoly α) (denomPoly β)) a (b + n) = 0)
    {μs : ℕ → ProbabilityMeasure ℝ} {μ : ProbabilityMeasure ℝ}
    (hemp : ∀ n, (μs n : Measure ℝ) = empirical (ρ n))
    (hμ : (μ : Measure ℝ) = Measure.dirac 0) :
    (∀ n, (μs n : Measure ℝ) = Measure.dirac 0) ∧ Tendsto μs atTop (𝓝 μ) :=
  tendsto_transform_terminal_balanced hm
    (fun n i => eq_zero_of_staircaseMinor_eq_zero_numer α β hα hβ hab n (hroot n i)) hemp hμ

/-- **`cor:functor-limit`, the denominator-dominant terminal rank `R = b > a`.**  The
transform is `(b/n)δ_0 + ((n-b)/n)δ_1` and tends to `δ_1`.

Unlike the balanced and numerator-dominant strata this one genuinely moves: the atom at the
origin has fixed multiplicity `b`, so it is present at every `n` and only its *share* of the
mass vanishes.  That share is what `cor:atomic-compactification` calls `θ_0`, and here it is
read off the factorization rather than from the multiplicity closed form. -/
theorem tendsto_transform_terminal_denom (b : ℕ) {μs : ℕ → ProbabilityMeasure ℝ}
    {μ : ProbabilityMeasure ℝ} (hm : ∀ j, b + j ≠ 0)
    (hemp : ∀ j, (μs j : Measure ℝ) = empirical (zeroOneRoots b j))
    (hμ : (μ : Measure ℝ) = Measure.dirac 1) :
    Tendsto μs atTop (𝓝 μ) :=
  tendsto_empirical_zeroOne b hm hemp hμ

end Transform

end EdreiRecon
