/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
-/
import ExtSinc.CriticalGap

/-!
# The critical points are quadratic

Formalizes `../shields-2026-exterior-sinc-hierarchies.tex`, §4 «Critical geometry and modulus
ranks» (`sec:geometry`): the sign assertion of `eq:critical-second-sign`, and
`cor:quadratic-rigidity`.

The paper reads the sign off the termwise derivative

    f''(τ)/f(τ) = L'(τ) = -∑_ν (x_ν - τ)⁻² < 0,

which needs an infinite series differentiated term by term.  That is avoided here.  The
**difference quotient of `L` is exact**:

    slope L τ t' = -∑_ν ((x_ν - τ)(x_ν - t'))⁻¹,

with no limit taken — the identity `(x-τ)⁻¹ - (x-t')⁻¹ = (τ-t')/((x-τ)(x-t'))` is algebra, and
the two sums are separately summable.  Across a gap every term of that sum is positive, so
dropping all but the one at `x_j` gives

    slope L τ t' ≤ -((x_j - τ)(x_j - t'))⁻¹,

and the right side is continuous at `t' = τ` with value `-(x_j - τ)⁻² < 0`.  Comparing the two
limits gives `L'(τ) ≤ -(x_j - τ)⁻² < 0` — the paper's sign, with the sharper information that
the single `j`-th term already forces it, and no termwise differentiation anywhere.

## Main results

* `slope_logDerivReal` — the exact difference quotient.
* `deriv_logDerivReal_le` — `L'(τ) ≤ -(x_j - τ)⁻²`, hence `L'(τ) < 0`.
* `second_deriv_div_lt_zero` — **`eq:critical-second-sign`**: `f''(τ)/f(τ) < 0` at a critical
  point of a gap.
* `quadratic_rigidity` — **`cor:quadratic-rigidity`**: for finite `p ≠ 0`, a multiple zero of
  `1 - p + pf` has multiplicity exactly two.

Sorry-free.
-/

open Complex Filter Metric Set Topology

namespace ExtSinc

variable {γ : ℝ} {x : ℕ → ℝ}

/-! ### Second derivatives on the axis -/

/-- The real derivative is the real part of the complex one, as functions. -/
theorem deriv_lpReal_eq_re (h : IsLPData γ x) :
    deriv (lpReal γ x) = fun t : ℝ => (deriv (lpSymbol γ x) (t : ℂ)).re :=
  funext fun t => (hasDerivAt_lpReal h t).deriv

/-- The real restriction is twice differentiable. -/
theorem hasDerivAt_deriv_lpReal (h : IsLPData γ x) (t : ℝ) :
    HasDerivAt (deriv (lpReal γ x)) ((deriv (deriv (lpSymbol γ x)) (t : ℂ)).re) t := by
  rw [deriv_lpReal_eq_re h]
  exact ((differentiable_lpSymbol h).deriv (t : ℂ)).hasDerivAt.real_of_complex

/-! ### `L` is differentiable off the zero set

On the open set where `f ≠ 0`, `L` is the quotient `f'/f`, and the quotient rule applies.  The
set is open because `f` is continuous, and it is exactly the complement of the `x_ν`. -/

/-- Off the zero set, `L` agrees with the quotient `f'/f` — which is where the quotient rule can
be applied to it. -/
theorem logDerivReal_eventuallyEq (h : IsLPData γ x) {τ : ℝ} (hτ : ∀ n, x n ≠ τ) :
    logDerivReal γ x =ᶠ[𝓝 τ] fun t => deriv (lpReal γ x) t / lpReal γ x t := by
  have hopen : IsOpen {t : ℝ | lpReal γ x t ≠ 0} :=
    isOpen_ne_fun (continuous_lpReal h) continuous_const
  have hmem : τ ∈ {t : ℝ | lpReal γ x t ≠ 0} := lpReal_ne_zero h hτ
  refine Filter.eventuallyEq_of_mem (hopen.mem_nhds hmem) fun t ht => ?_
  have ht' : ∀ n, x n ≠ t := fun n hn => ht ((lpReal_eq_zero_iff h t).mpr ⟨n, hn⟩)
  rw [deriv_lpReal_eq h ht', mul_div_assoc, div_self (lpReal_ne_zero h ht'), mul_one]

/-- `L` is differentiable off the zero set, with `L' = f''/f - (f'/f)²`. -/
theorem hasDerivAt_logDerivReal (h : IsLPData γ x) {τ : ℝ} (hτ : ∀ n, x n ≠ τ) :
    HasDerivAt (logDerivReal γ x)
      (((deriv (deriv (lpSymbol γ x)) (τ : ℂ)).re * lpReal γ x τ
          - deriv (lpReal γ x) τ * deriv (lpReal γ x) τ) / lpReal γ x τ ^ 2) τ := by
  have hdr : deriv (lpReal γ x) τ = (deriv (lpSymbol γ x) (τ : ℂ)).re :=
    (hasDerivAt_lpReal h τ).deriv
  have hq := (hasDerivAt_deriv_lpReal h τ).div (hasDerivAt_lpReal h τ) (lpReal_ne_zero h hτ)
  rw [← hdr] at hq
  exact hq.congr_of_eventuallyEq (logDerivReal_eventuallyEq h hτ)

/-! ### The exact difference quotient

The identity `(x-τ)⁻¹ - (x-t')⁻¹ = (τ-t')/((x-τ)(x-t'))` is algebra; the two families are
separately summable, so the difference is, and factoring out `(τ - t')` gives summability of the
product family.  No limit is taken here. -/

/-- The product family is summable off `τ`. -/
theorem summable_inv_mul_sub (h : IsLPData γ x) {τ t' : ℝ}
    (hτ : ∀ n, x n ≠ τ) (ht' : ∀ n, x n ≠ t') (hne : τ ≠ t') :
    Summable fun n => ((x n - τ) * (x n - t'))⁻¹ := by
  have hsub := (summable_inv_sub_real h τ).sub (summable_inv_sub_real h t')
  have hfac : ∀ n, ((x n - τ) * (x n - t'))⁻¹
      = (τ - t')⁻¹ * ((x n - τ)⁻¹ - (x n - t')⁻¹) := by
    intro n
    have h1 : x n - τ ≠ 0 := sub_ne_zero.mpr (hτ n)
    have h2 : x n - t' ≠ 0 := sub_ne_zero.mpr (ht' n)
    have h3 : τ - t' ≠ 0 := sub_ne_zero.mpr hne
    field_simp
    ring
  exact (hsub.mul_left (τ - t')⁻¹).congr fun n => (hfac n).symm

/-- **The exact difference quotient of `L`.**  No limit, no differentiation: it is the algebraic
identity `(x-τ)⁻¹ - (x-t')⁻¹ = (τ-t')/((x-τ)(x-t'))` summed. -/
theorem slope_logDerivReal (h : IsLPData γ x) {τ t' : ℝ}
    (hτ : ∀ n, x n ≠ τ) (ht' : ∀ n, x n ≠ t') (hne : τ ≠ t') :
    slope (logDerivReal γ x) τ t' = -∑' n, ((x n - τ) * (x n - t'))⁻¹ := by
  have h3 : τ - t' ≠ 0 := sub_ne_zero.mpr hne
  have hne' : t' - τ ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
  have hdiff : ∑' n, ((x n - τ)⁻¹ - (x n - t')⁻¹)
      = (τ - t') * ∑' n, ((x n - τ) * (x n - t'))⁻¹ := by
    rw [← tsum_mul_left]
    refine tsum_congr fun n => ?_
    have h1 : x n - τ ≠ 0 := sub_ne_zero.mpr (hτ n)
    have h2 : x n - t' ≠ 0 := sub_ne_zero.mpr (ht' n)
    field_simp
    ring
  have hsplit : ∑' n, (x n - τ)⁻¹ - ∑' n, (x n - t')⁻¹
      = ∑' n, ((x n - τ)⁻¹ - (x n - t')⁻¹) :=
    ((summable_inv_sub_real h τ).tsum_sub (summable_inv_sub_real h t')).symm
  rw [slope_def_field, logDerivReal, logDerivReal, div_eq_iff hne']
  rw [show (-γ - ∑' n, (x n - t')⁻¹) - (-γ - ∑' n, (x n - τ)⁻¹)
      = ∑' n, (x n - τ)⁻¹ - ∑' n, (x n - t')⁻¹ by ring, hsplit, hdiff]
  ring

/-! ### The sign -/

/-- **Paper §4 `eq:critical-second-sign`, the sign.**  At a point of a gap the derivative of `L`
is at most `-(x_j - τ)⁻²`, hence strictly negative.

The bound comes from dropping every term but the `j`-th in the exact difference quotient — each
is positive across the gap — and comparing the two limits.  The `j`-th term alone already
forces the sign, which is why no estimate on the tail is needed. -/
theorem deriv_logDerivReal_le (h : IsLPOrdered γ x) {j : ℕ} {τ : ℝ}
    (hτ : τ ∈ Ioo (x j) (x (j + 1))) {L' : ℝ}
    (hL : HasDerivAt (logDerivReal γ x) L' τ) :
    L' ≤ -((x j - τ) * (x j - τ))⁻¹ := by
  have hτne : ∀ n, x n ≠ τ := h.not_mem_of_mem_gap hτ
  have hxjτ : x j - τ < 0 := by linarith [hτ.1]
  -- the slope tends to `L'`
  have hslope : Tendsto (slope (logDerivReal γ x) τ) (𝓝[≠] τ) (𝓝 L') :=
    hasDerivAt_iff_tendsto_slope.mp hL
  -- the comparison function tends to the bound
  have hcomp : Tendsto (fun t' : ℝ => -((x j - τ) * (x j - t'))⁻¹) (𝓝[≠] τ)
      (𝓝 (-((x j - τ) * (x j - τ))⁻¹)) := by
    refine Tendsto.mono_left ?_ nhdsWithin_le_nhds
    have hcont : Continuous fun t' : ℝ => (x j - τ) * (x j - t') := by fun_prop
    exact ((hcont.tendsto τ).inv₀ (mul_pos_of_neg_of_neg hxjτ hxjτ).ne').neg
  -- and the slope is below it on the gap
  refine le_of_tendsto_of_tendsto hslope hcomp ?_
  filter_upwards [nhdsWithin_le_nhds (Ioo_mem_nhds hτ.1 hτ.2), self_mem_nhdsWithin] with
    t' ht'mem ht'ne
  have ht'ne' : τ ≠ t' := Ne.symm ht'ne
  have ht'x : ∀ n, x n ≠ t' := h.not_mem_of_mem_gap ht'mem
  rw [slope_logDerivReal h.toIsLPData hτne ht'x ht'ne', neg_le_neg_iff]
  refine (summable_inv_mul_sub h.toIsLPData hτne ht'x ht'ne').le_tsum j fun n _ =>
    (inv_pos.mpr (prod_sub_pos_of_mem_gap h hτ ht'mem n)).le

/-- `L'(τ) < 0` at a critical point of a gap. -/
theorem deriv_logDerivReal_neg (h : IsLPOrdered γ x) {j : ℕ} {τ : ℝ}
    (hτ : τ ∈ Ioo (x j) (x (j + 1))) {L' : ℝ}
    (hL : HasDerivAt (logDerivReal γ x) L' τ) : L' < 0 := by
  have hxjτ : x j - τ < 0 := by linarith [hτ.1]
  have hpos : 0 < (x j - τ) * (x j - τ) := mul_pos_of_neg_of_neg hxjτ hxjτ
  exact lt_of_le_of_lt (deriv_logDerivReal_le h hτ hL) (neg_neg_iff_pos.mpr (inv_pos.mpr hpos))

/-! ### The curvature sign and quadratic rigidity -/

/-- **Paper §4 `eq:critical-second-sign`, the sign.**  At the critical point of a gap,
`f''(τ)/f(τ) < 0` — so `τ` is a negative minimum for odd `j` and a positive maximum for even
`j`, which is what the paper's sign pattern records. -/
theorem second_deriv_div_lt_zero (h : IsLPOrdered γ x) {j : ℕ} {τ : ℝ}
    (hτ : τ ∈ Ioo (x j) (x (j + 1))) (hcrit : deriv (lpReal γ x) τ = 0) :
    deriv (deriv (lpReal γ x)) τ / lpReal γ x τ < 0 := by
  have hτne : ∀ n, x n ≠ τ := h.not_mem_of_mem_gap hτ
  have hfne : lpReal γ x τ ≠ 0 := lpReal_ne_zero h.toIsLPData hτne
  have hL := hasDerivAt_logDerivReal h.toIsLPData hτne
  have hneg := deriv_logDerivReal_neg h hτ hL
  have hd2 : deriv (deriv (lpReal γ x)) τ = (deriv (deriv (lpSymbol γ x)) (τ : ℂ)).re :=
    (hasDerivAt_deriv_lpReal h.toIsLPData τ).deriv
  rw [hd2]
  have hrw : ((deriv (deriv (lpSymbol γ x)) (τ : ℂ)).re * lpReal γ x τ
        - deriv (lpReal γ x) τ * deriv (lpReal γ x) τ) / lpReal γ x τ ^ 2
      = (deriv (deriv (lpSymbol γ x)) (τ : ℂ)).re / lpReal γ x τ := by
    rw [hcrit]
    field_simp
    ring
  rwa [hrw] at hneg

/-- **Paper §4 `eq:critical-second-sign`.**  In particular `f''(τ) ≠ 0`: the critical point is
quadratic. -/
theorem second_deriv_ne_zero (h : IsLPOrdered γ x) {j : ℕ} {τ : ℝ}
    (hτ : τ ∈ Ioo (x j) (x (j + 1))) (hcrit : deriv (lpReal γ x) τ = 0) :
    deriv (deriv (lpReal γ x)) τ ≠ 0 := by
  intro h0
  have := second_deriv_div_lt_zero h hτ hcrit
  rw [h0, zero_div] at this
  exact lt_irrefl 0 this

/-- Paper §1 `eq:GF-intro` — the pencil `1 - p + pf` on the real axis. -/
noncomputable def pencilReal (p γ : ℝ) (x : ℕ → ℝ) (t : ℝ) : ℝ := 1 - p + p * lpReal γ x t

theorem deriv_pencilReal (h : IsLPData γ x) (p t : ℝ) :
    deriv (pencilReal p γ x) t = p * deriv (lpReal γ x) t := by
  have h1 : HasDerivAt (lpReal γ x) (deriv (lpReal γ x) t) t := by
    rw [(hasDerivAt_lpReal h t).deriv]
    exact hasDerivAt_lpReal h t
  exact ((h1.const_mul p).const_add (1 - p)).deriv

theorem deriv_pencilReal_eq (h : IsLPData γ x) (p : ℝ) :
    deriv (pencilReal p γ x) = fun t => p * deriv (lpReal γ x) t :=
  funext (deriv_pencilReal h p)

theorem second_deriv_pencilReal (h : IsLPData γ x) (p τ : ℝ) :
    deriv (deriv (pencilReal p γ x)) τ = p * deriv (deriv (lpReal γ x)) τ := by
  rw [deriv_pencilReal_eq h p]
  have h2 : HasDerivAt (deriv (lpReal γ x)) (deriv (deriv (lpReal γ x)) τ) τ := by
    rw [(hasDerivAt_deriv_lpReal h τ).deriv]
    exact hasDerivAt_deriv_lpReal h τ
  exact (h2.const_mul p).deriv

/-- **Paper §4 `cor:quadratic-rigidity`.**  For finite `p ≠ 0`, a multiple zero of `1 - p + pf`
lying in a gap has multiplicity exactly two: the second derivative does not vanish there.

`lem:critical-rigidity` is what puts every critical point in a gap — `im_eq_zero_of_deriv_eq_zero`
makes it real and `deriv_ne_zero_of_lt_head` excludes the ray below `x_1` — so the gap
hypothesis is where the multiple zero has to be, not an extra restriction on it.

The zero hypothesis `_hzero` is **not consumed**: the conclusion holds at every critical point of
a gap, whether or not the pencil vanishes there.  It is kept so that the statement is the
paper's corollary rather than a strictly stronger neighbor of it. -/
theorem quadratic_rigidity (h : IsLPOrdered γ x) {p : ℝ} (hp : p ≠ 0) {j : ℕ} {τ : ℝ}
    (hτ : τ ∈ Ioo (x j) (x (j + 1)))
    (_hzero : pencilReal p γ x τ = 0) (hcrit : deriv (pencilReal p γ x) τ = 0) :
    deriv (deriv (pencilReal p γ x)) τ ≠ 0 := by
  have hd1 : deriv (lpReal γ x) τ = 0 := by
    rw [deriv_pencilReal h.toIsLPData p] at hcrit
    exact (mul_eq_zero.mp hcrit).resolve_left hp
  rw [second_deriv_pencilReal h.toIsLPData p]
  exact mul_ne_zero hp (second_deriv_ne_zero h hτ hd1)

/-! ### Non-vacuity

The critical point of the first gap of `x_ν = 2^ν` inhabits the hypotheses, so the curvature
sign is asserted of something. -/

theorem exists_second_deriv_neg :
    ∃ τ : ℝ, τ ∈ Ioo ((2 : ℝ) ^ 0) ((2 : ℝ) ^ 1) ∧
      deriv (deriv (lpReal 0 (fun n => (2 : ℝ) ^ n))) τ
        / lpReal 0 (fun n => (2 : ℝ) ^ n) τ < 0 := by
  obtain ⟨τ, ⟨hmem, hcrit⟩, -⟩ := exists_critical_gap_two_pow 0
  exact ⟨τ, hmem, second_deriv_div_lt_zero (isLPOrdered_two_pow le_rfl) hmem hcrit⟩

/-! ### Axiom footprint -/

/-- info: 'ExtSinc.slope_logDerivReal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms slope_logDerivReal

/-- info: 'ExtSinc.deriv_logDerivReal_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms deriv_logDerivReal_le

/-- info: 'ExtSinc.second_deriv_div_lt_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms second_deriv_div_lt_zero

/-- info: 'ExtSinc.quadratic_rigidity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms quadratic_rigidity

/-- info: 'ExtSinc.exists_second_deriv_neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms exists_second_deriv_neg

end ExtSinc
