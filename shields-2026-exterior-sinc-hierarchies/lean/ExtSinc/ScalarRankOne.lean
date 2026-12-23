/-
# Exact identities at exterior rank one

Formalizes the closed-form scalar content of
`../shields-2026-exterior-sinc-hierarchies.tex`, §10 «Exact identities at
exterior rank one» (`sec:scalar`).

Write `f(-t) = ∑_{n≥0} d_n t^n` with `d_0 = 1`, so `h = 1 - f` has the expansion
`h(t) = d_1 t - d_2 t^2 + d_3 t^3 - ⋯`, and let `χ ∈ wℝ[[w]]` be its formal
inverse, `h(χ(w)) = w`, with `χ(w) = c_1 w + c_2 w^2 + ⋯`.

* `thm:scalar-exact`, `eq:scalar-moments` at `ℓ = 1`: the rank-one moment
  `m_1 = [w^1] log(d_1 χ(w)/w)` and the constant
  `γ_1 = -[w^1] log(w χ'(w)/χ(w))`, both `d_2/d_1^2` up to sign, read off the
  degree-two expansion `χ(w) = w/d_1 + (d_2/d_1^3) w^2 + O(w^3)`.
* `cor:exact-centroid`: for every `n ≥ 2` the zeros
  `ρ_{n,1} > ⋯ > ρ_{n,n-1}` of the normalized rank-one array `Q_n` satisfy
  `(1/(n-1)) ∑_{j=1}^{n-1} ρ_{n,j} = d_2/d_1^2`.  Sums run over
  `Finset.range (n-1)`, so `rho j` is `ρ_{n,j+1}`.

**What is proved and what is assumed.**  Two inputs are carried as hypotheses;
everything downstream of them is proved.

The first is the truncated inverse relation, and `chi1_bridge` discharges half of
it against Mathlib's `PowerSeries.substInv`.  `hchi1 : d_1 c_1 = 1` and
`hchi2 : d_1 c_2 - d_2 c_1^2 = 0` are the `w^1` and `w^2` coefficients of
`h(χ(w)) = w`, and `trunc_comp_expand` is the identity exhibiting them as such:
those two coefficients depend only on `d_1, d_2, c_1, c_2`, since `d_3` enters
`h(χ(w))` at order `w^3` and `c_3` likewise.  Similarly `hratio : c_1 r = c_2`
is the degree-one coefficient of `w χ'(w)/χ(w)`, justified by
`chi_logDeriv_expand`.

The second is `eq:exact-power-sums` itself, carried as the hypothesis `hpow`.
`ReversedInverse.power_sum_eq` proves that identity at the general symbol, so the
hypothesis is a theorem rather than an assumption: the residue substitution is
`ReversedInverse.coeff_pow_eq_coeff_reversed` and the Lagrange coefficient formula
is `Shields.lagrange_burmann`, both over `PowerSeries`.  It is not wired in here,
deliberately — this module states its results over bare reals `d₁, d₂, c₁, c₂, ρ`,
and joining the two means building the reversed array as a polynomial and
identifying its roots with `thm:odd-staircase`'s, a link neither module needs.
`exists_power_sum_one` certifies that `hpow` is satisfiable, which keeps the
conclusions from being vacuously conditional.

The pinned Mathlib revision does have the compositional inverse —
`PowerSeries.substInv`, with `subst_substInv_right : P.subst (substInv P) = X` and
`coeff_one_substInv` — so `χ` itself is available upstream.  (`LinearAlgebra/Lagrange.lean`
is interpolation, a homonym.)

No `axiom` is declared and no `sorry` is used, so `#print axioms` on every
result reports only Lean's three standard axioms; the dependence on
`eq:exact-power-sums` lives in each theorem's type.
-/
import Mathlib
import ExtSinc.Staircase

open scoped BigOperators

namespace ExtSinc

/-! ### The truncated inverse relation `h(χ(w)) = w` (§10 `sec:scalar`)

The reversion `χ` itself is Mathlib's: `PowerSeries.substInv h` is the series with
`h(χ(w)) = w` (`subst_substInv_right`), for `h` with zero constant term and
invertible linear coefficient.  `chi1_bridge` below discharges `hchi1` against it,
so that hypothesis is not merely matched coefficientwise but read off the genuine
compositional inverse.

`hchi2` is the same statement one order up.  Taking `coeff 2` of
`subst_substInv_right` through `PowerSeries.coeff_subst` gives a `finsum` over `d`
of `coeff d h • coeff 2 (χ^d)`, in which only `d = 1, 2` survive because `χ` has
zero constant term, leaving `d_1c_2 + (coeff 2 h)c_1^2 = 0`.  With this module's
convention `h(t) = d_1t - d_2t^2 + O(t^3)`, i.e. `coeff 2 h = -d_2`, that is
exactly `hchi2`.  What the pinned Mathlib revision does not supply is a
`coeff_two_substInv`, so discharging it means controlling that `finsum`'s support
by hand; it is stated as a hypothesis until then. -/

/-- **`hchi1` holds for the genuine reversion.**  For `h` with zero constant term
and invertible linear coefficient, `d_1c_1 = 1` where `χ = PowerSeries.substInv h`.
This is `coeff_one_substInv`: the reversion's linear coefficient is the inverse of
`h`'s. -/
theorem chi1_bridge (h : PowerSeries ℝ) [Invertible (PowerSeries.coeff 1 h)] :
    (PowerSeries.coeff 1 h) * (PowerSeries.coeff 1 (PowerSeries.substInv h)) = 1 := by
  rw [PowerSeries.coeff_one_substInv]
  exact mul_invOf_self _

/-- The degree-two truncations of `h(t) = d_1 t - d_2 t^2 + O(t^3)` and of
`χ(w) = c_1 w + c_2 w^2 + O(w^3)` compose to
`(d_1 c_1) w + (d_1 c_2 - d_2 c_1^2) w^2 + O(w^3)`.  Higher coefficients of
either series contribute only at order `w^3`, so the two displayed coefficients
are the `w^1` and `w^2` coefficients of `h(χ(w))` itself; matching them against
`w` gives the hypotheses `hchi1` and `hchi2` used throughout. -/
theorem trunc_comp_expand (d1 d2 c1 c2 w : ℝ) :
    d1 * (c1 * w + c2 * w ^ 2) - d2 * (c1 * w + c2 * w ^ 2) ^ 2
      = (d1 * c1) * w + (d1 * c2 - d2 * c1 ^ 2) * w ^ 2
        - (2 * d2 * c1 * c2) * w ^ 3 - (d2 * c2 ^ 2) * w ^ 4 := by
  ring

/-- **Paper §10 `sec:scalar`.**  The first coefficient of the formal inverse:
`[w^1] χ = 1/d_1`, that is `χ(w) = w/d_1 + O(w^2)`. -/
theorem chi_coeff_one (d1 c1 : ℝ) (hd1 : d1 ≠ 0) (hchi1 : d1 * c1 = 1) :
    c1 = 1 / d1 := by
  rw [eq_div_iff hd1]
  linear_combination hchi1

/-- **Paper §10 `cor:exact-centroid`.**  The second coefficient of the formal
inverse: `[w^2] χ = d_2/d_1^3`, completing
`χ(w) = w/d_1 + (d_2/d_1^3) w^2 + O(w^3)`. -/
theorem chi_coeff_two (d1 d2 c1 c2 : ℝ) (hd1 : d1 ≠ 0)
    (hchi1 : d1 * c1 = 1) (hchi2 : d1 * c2 - d2 * c1 ^ 2 = 0) :
    c2 = d2 / d1 ^ 3 := by
  rw [eq_div_iff (pow_ne_zero 3 hd1)]
  linear_combination (d2 * (d1 * c1 + 1)) * hchi1 + d1 ^ 2 * hchi2

/-! ### The rank-one moment and constant at `ℓ = 1` (`eq:scalar-moments`) -/

/-- The germ `d_1 χ(w)/w` has constant term one and degree-one coefficient
`d_1 c_2`.  This is the series whose logarithm defines `m_1` in
`eq:scalar-moments`. -/
theorem chi_ratio_expand (d1 c1 c2 w : ℝ) (hw : w ≠ 0) (hchi1 : d1 * c1 = 1) :
    d1 * (c1 * w + c2 * w ^ 2) / w = 1 + (d1 * c2) * w := by
  rw [div_eq_iff hw]
  linear_combination w * hchi1

/-- The germ `w χ'(w)/χ(w)` has constant term one and degree-one coefficient
`r = c_2/c_1`: with `c_1 r = c_2`, the product `χ(w)(1 + r w)` reproduces
`w χ'(w)` through degree two.  This is the series whose logarithm defines `γ_1`
in `eq:scalar-moments`. -/
theorem chi_logDeriv_expand (c1 c2 r w : ℝ) (hratio : c1 * r = c2) :
    (c1 * w + c2 * w ^ 2) * (1 + r * w)
      = w * (c1 + 2 * c2 * w) + (c2 * r) * w ^ 3 := by
  linear_combination w ^ 2 * hratio

/-- Paper §10 `eq:scalar-moments` at `ℓ = 1` — the rank-one moment
`m_1 = [w^1] log(d_1 χ(w)/w) = d_2/d_1^2`.  Not the critical value `m_r` at
`r = 1`. -/
noncomputable def scalarMoment1 (d1 d2 : ℝ) : ℝ := d2 / d1 ^ 2

/-- Paper §10 `eq:scalar-moments` at `ℓ = 1` — the rank-one constant
`γ_1 = -[w^1] log(w χ'(w)/χ(w)) = -d_2/d_1^2`. -/
noncomputable def scalarGamma1 (d1 d2 : ℝ) : ℝ := -(d2 / d1 ^ 2)

/-- **Paper §10 `cor:exact-centroid`.**  The degree-one coefficient of
`d_1 χ(w)/w` is the rank-one moment: `d_1 c_2 = d_2/d_1^2`. -/
theorem scalarMoment1_eq (d1 d2 c1 c2 : ℝ) (hd1 : d1 ≠ 0)
    (hchi1 : d1 * c1 = 1) (hchi2 : d1 * c2 - d2 * c1 ^ 2 = 0) :
    d1 * c2 = scalarMoment1 d1 d2 := by
  unfold scalarMoment1
  rw [eq_div_iff (pow_ne_zero 2 hd1)]
  linear_combination (d2 * (d1 * c1 + 1)) * hchi1 + d1 ^ 2 * hchi2

/-- **Paper §10 `cor:exact-centroid`.**  Minus the degree-one coefficient of
`w χ'(w)/χ(w)` is the rank-one constant: `-r = -d_2/d_1^2`.  The two constants
cancel in `eq:exact-power-sums`, which is what makes the centroid exact. -/
theorem scalarGamma1_eq (d1 d2 c1 c2 r : ℝ) (hd1 : d1 ≠ 0)
    (hchi1 : d1 * c1 = 1) (hchi2 : d1 * c2 - d2 * c1 ^ 2 = 0)
    (hratio : c1 * r = c2) :
    -r = scalarGamma1 d1 d2 := by
  have hr : r = d2 / d1 ^ 2 := by
    rw [eq_div_iff (pow_ne_zero 2 hd1)]
    linear_combination (d2 * (d1 * c1 + 1) - d1 ^ 2 * r) * hchi1 + d1 ^ 2 * hchi2
      + d1 ^ 3 * hratio
  unfold scalarGamma1
  rw [hr]

/-! ### Power sums and the exact centroid (`eq:exact-power-sums`,
`cor:exact-centroid`) -/

/-- **Paper §10 `eq:exact-power-sums` at `ℓ = 1`.**  Granting the power-sum
identity `∑_j ρ_{n,j} = n m_1 + γ_1`, the two rank-one constants combine to
`(n-1) m_1`. -/
theorem power_sum_one (n : ℕ) (d1 d2 : ℝ) (rho : ℕ → ℝ)
    (hpow : ∑ j ∈ Finset.range (n - 1), rho j
      = (n : ℝ) * scalarMoment1 d1 d2 + scalarGamma1 d1 d2) :
    ∑ j ∈ Finset.range (n - 1), rho j = ((n : ℝ) - 1) * scalarMoment1 d1 d2 := by
  rw [hpow]
  unfold scalarMoment1 scalarGamma1
  ring

/-- **Paper §10 `cor:exact-centroid`.**  For every `n ≥ 2`,
`(1/(n-1)) ∑_{j=1}^{n-1} ρ_{n,j} = d_2/d_1^2`, granting `eq:exact-power-sums`
at `ℓ = 1`.  The centroid is exact: no error term, and no dependence on `n`. -/
theorem exact_centroid (n : ℕ) (hn : 2 ≤ n) (d1 d2 : ℝ) (rho : ℕ → ℝ)
    (hpow : ∑ j ∈ Finset.range (n - 1), rho j
      = (n : ℝ) * scalarMoment1 d1 d2 + scalarGamma1 d1 d2) :
    (1 / ((n : ℝ) - 1)) * ∑ j ∈ Finset.range (n - 1), rho j = d2 / d1 ^ 2 := by
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hne : ((n : ℝ) - 1) ≠ 0 := by
    have hpos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
    exact hpos.ne'
  rw [power_sum_one n d1 d2 rho hpow]
  unfold scalarMoment1
  rw [← mul_assoc, one_div, inv_mul_cancel₀ hne, one_mul]

/-- **Paper §10 `cor:exact-centroid`, assembled form.**  The centroid computed
from the inverse series alone: `hchi1` and `hchi2` are the truncated inverse
relation for `χ`, `hratio` fixes the degree-one coefficient of
`w χ'(w)/χ(w)`, and `hpow` is `eq:exact-power-sums` at `ℓ = 1` written with the
moments in their `eq:scalar-moments` form `m_1 = d_1 c_2`, `γ_1 = -r`.  The
closed form `d_2/d_1^2` is derived, not assumed. -/
theorem exact_centroid_of_chi (n : ℕ) (hn : 2 ≤ n) (d1 d2 c1 c2 r : ℝ)
    (hd1 : d1 ≠ 0) (hchi1 : d1 * c1 = 1) (hchi2 : d1 * c2 - d2 * c1 ^ 2 = 0)
    (hratio : c1 * r = c2) (rho : ℕ → ℝ)
    (hpow : ∑ j ∈ Finset.range (n - 1), rho j = (n : ℝ) * (d1 * c2) + -r) :
    (1 / ((n : ℝ) - 1)) * ∑ j ∈ Finset.range (n - 1), rho j = d2 / d1 ^ 2 := by
  rw [scalarMoment1_eq d1 d2 c1 c2 hd1 hchi1 hchi2,
    scalarGamma1_eq d1 d2 c1 c2 r hd1 hchi1 hchi2 hratio] at hpow
  exact exact_centroid n hn d1 d2 rho hpow

/-- **Consistency witness.**  The hypothesis `hpow` of `exact_centroid` is
satisfiable for every `n ≥ 1`: the constant array `ρ_{n,j} = d_2/d_1^2` realizes
it.  So the centroid conclusions are not vacuously conditional.  This is *not*
the actual zero array of `Q_n` — it only certifies non-vacuousness. -/
theorem exists_power_sum_one (n : ℕ) (hn : 1 ≤ n) (d1 d2 : ℝ) :
    ∃ rho : ℕ → ℝ, ∑ j ∈ Finset.range (n - 1), rho j
      = (n : ℝ) * scalarMoment1 d1 d2 + scalarGamma1 d1 d2 := by
  refine ⟨fun _ => d2 / d1 ^ 2, ?_⟩
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [Nat.cast_sub hn, Nat.cast_one]
  unfold scalarMoment1 scalarGamma1
  ring

/-! ### The degree-one logarithm coefficient

`eq:scalar-moments` reads `m_ℓ` and `γ_ℓ` off logarithms.  At `ℓ = 1` the only
property of `log` needed is that a germ with constant term one satisfies
`[w^1] log G = [w^1] G`.  For `f` in the class `eq:product-intro` both `h` and
`χ` are analytic at the origin, so that coefficient is a derivative and the
statement is the chain rule: `(log ∘ G)'(0) = G'(0)/G(0) = [w^1] G`.  Applied to
the two germs of `chi_ratio_expand` and `chi_logDeriv_expand`, this is what
turns their degree-one coefficients into `m_1` and `-γ_1`. -/

private theorem hasDerivAt_quadratic (a b : ℝ) :
    HasDerivAt (fun w : ℝ => 1 + a * w + b * w ^ 2) a 0 := by
  have h1 : HasDerivAt (fun w : ℝ => a * w) a (0 : ℝ) := hasDerivAt_const_mul a
  have h2 : HasDerivAt (fun w : ℝ => b * w ^ 2) 0 (0 : ℝ) := by
    simpa using (hasDerivAt_pow 2 (0 : ℝ)).const_mul b
  have h3 := (h1.const_add (1 : ℝ)).add h2
  rw [add_zero] at h3
  exact h3

/-- **Paper §10 `eq:scalar-moments`.**  The degree-one coefficient of
`log(1 + a w + b w^2 + O(w^3))` is `a`: the quadratic term does not reach it. -/
theorem hasDerivAt_log_quadratic (a b : ℝ) :
    HasDerivAt (fun w : ℝ => Real.log (1 + a * w + b * w ^ 2)) a 0 := by
  have h := (hasDerivAt_quadratic a b).log (by norm_num)
  simpa using h

/-! ### The rank-one minor

`sec:scalar` is the `k = 1` level of the hierarchy, where the staircase minor is
the scalar coefficient itself.  That is what makes `Q_n = B_n/(p d₁ⁿ)` the object
whose zeros `cor:exact-centroid` averages. -/

/-- **Paper §10 `sec:scalar`.**  The rank-one staircase minor is `B_n(p)`, so the
`ρ_{n,j}` of `exact_centroid` are the zeros of the rank-one member of the same
`D_{n,k}` family the hierarchy is stated for — not a separate construction. -/
theorem rankOne_minor (p : ℝ) (d : ℕ → ℝ) (n : ℕ) :
    staircaseMinor p d 1 n = PowerSeries.coeff n (pencilInv p d) :=
  staircaseMinor_one p d n

end ExtSinc
