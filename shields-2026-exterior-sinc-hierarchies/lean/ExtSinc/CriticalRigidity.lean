/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
-/
import ExtSinc.CircularRigidity

/-!
# Reality of the critical points

Formalizes `../shields-2026-exterior-sinc-hierarchies.tex`, §4 «Critical geometry and modulus
ranks» (`sec:geometry`): the first assertion of `lem:critical-rigidity`, that every critical
point of the `eq:product-intro` symbol is real, together with the identity it is read off.

The paper's proof is one line: away from the zeros,

    f'(z)/f(z) = -γ - ∑_ν (x_ν - z)⁻¹,

the constant `-γ` is real, so for `z = u + iv`

    Im(f'/f) = -v ∑_ν |x_ν - z|⁻²,

which is nonzero off the real axis; hence so is `f'`.  Both displays are proved here, the first
as `logDeriv_lpSymbol` and the second as `im_logDeriv_lpSymbol`.

## Main results

* `logDeriv_lpSymbol` — the logarithmic derivative, `-γ - ∑ (x_ν - z)⁻¹`.
* `im_logDeriv_lpSymbol` — its imaginary part, `-Im(z) ∑ |x_ν - z|⁻²`.
* `im_eq_zero_of_deriv_eq_zero` — **`lem:critical-rigidity`, first assertion**: `f'(z) = 0`
  forces `z` real.

The zero set needs no separate treatment and gets none: a zero of `f` is one of the `x_ν`, which
is real already, so the two cases of the proof agree on the conclusion.

## What is not here

`lem:critical-rigidity`'s remaining assertions — that each gap `(x_j, x_{j+1})` carries exactly
one critical point and none lies below `x_1`, and the sign
`f''(τ_j)/f(τ_j) = -∑ (x_ν - τ_j)⁻² < 0` of `eq:critical-second-sign` — are not proved.  Both run
through the *derivative* of the sum above along the real axis, together with its blow-up at the
ends of a gap, and neither the termwise differentiation nor the endpoint limits are formalized.
`cor:quadratic-rigidity` consumes the sign assertion, so it is not here either.  The paper's
§4 results that are proved live in `CircularRigidity`.

Sorry-free.
-/

open Complex Filter Metric Set Topology

namespace ExtSinc

variable {γ : ℝ} {x : ℕ → ℝ}

/-! ### Summability of the squared reciprocals

`|x_ν - z|⁻²` is summable for the same reason `(x_ν - z)⁻¹` is: `‖x_ν‖ → ∞`, so eventually
`|x_ν - z| ≥ |x_ν|/2 ≥ 1/2`, and the square is then dominated by a multiple of `‖x_ν‖⁻¹`. -/

/-- The terms of the imaginary-part identity are summable. -/
theorem summable_inv_normSq_sub (h : IsLPData γ x) (z : ℂ) :
    Summable fun n => (Complex.normSq ((x n : ℂ) - z))⁻¹ := by
  have hxne := h.ne_zero
  have hsum := h.summable_inv_norm
  refine Summable.of_norm_bounded_eventually_nat (g := fun n => 4 * ‖(x n : ℂ)‖⁻¹)
    (hsum.mul_left 4) ?_
  filter_upwards [(Shields.tendsto_norm_atTop_of_summable_inv_norm hxne hsum).eventually_ge_atTop
    (max (2 * ‖z‖) 2)] with n hn
  have hz0 : (0 : ℝ) ≤ ‖z‖ := norm_nonneg z
  have h2z : 2 * ‖z‖ ≤ ‖(x n : ℂ)‖ := le_trans (le_max_left _ _) hn
  have h2 : (2 : ℝ) ≤ ‖(x n : ℂ)‖ := le_trans (le_max_right _ _) hn
  have hhalf : ‖(x n : ℂ)‖ / 2 ≤ ‖(x n : ℂ) - z‖ := by
    have := norm_sub_norm_le ((x n : ℂ)) z
    linarith
  have hone : (1 : ℝ) ≤ ‖(x n : ℂ) - z‖ := by linarith
  have hpos : (0 : ℝ) < ‖(x n : ℂ) - z‖ := by linarith
  have hxpos : (0 : ℝ) < ‖(x n : ℂ)‖ := by linarith
  rw [Real.norm_of_nonneg (inv_nonneg.mpr (Complex.normSq_nonneg _)),
    Complex.normSq_eq_norm_sq]
  -- `‖w‖⁻² ≤ 4‖xₙ‖⁻¹`, since `‖w‖ ≥ ‖xₙ‖/2` and `‖w‖ ≥ 1`
  have hquarter : ‖(x n : ℂ)‖ / 4 ≤ ‖(x n : ℂ) - z‖ ^ 2 := by nlinarith [hhalf, hone, hpos]
  have hqpos : (0 : ℝ) < ‖(x n : ℂ)‖ / 4 := by linarith
  calc (‖(x n : ℂ) - z‖ ^ 2)⁻¹ ≤ (‖(x n : ℂ)‖ / 4)⁻¹ := by
        simpa [one_div] using one_div_le_one_div_of_le hqpos hquarter
    _ = 4 * ‖(x n : ℂ)‖⁻¹ := by
        rw [inv_div, div_eq_mul_inv]

/-! ### The logarithmic derivative -/

/-- The exponential prefactor contributes the constant `-γ`. -/
theorem logDeriv_expFactor (γ : ℝ) (z : ℂ) :
    logDeriv (fun w : ℂ => Complex.exp (-(γ : ℂ) * w)) z = -(γ : ℂ) := by
  have hd : HasDerivAt (fun w : ℂ => Complex.exp (-(γ : ℂ) * w))
      (Complex.exp (-(γ : ℂ) * z) * -(γ : ℂ)) z := by
    simpa using ((hasDerivAt_id z).const_mul (-(γ : ℂ))).cexp
  rw [logDeriv_apply, hd.deriv]
  field_simp

/-- **Paper §4, proof of `lem:critical-rigidity`.**  Away from the zeros,

    f'(z)/f(z) = -γ - ∑_ν (x_ν - z)⁻¹. -/
theorem logDeriv_lpSymbol (h : IsLPData γ x) {z : ℂ} (hz : ∀ n, ((x n : ℂ)) ≠ z) :
    logDeriv (lpSymbol γ x) z = -(γ : ℂ) - ∑' n, ((x n : ℂ) - z)⁻¹ := by
  have hexp : Complex.exp (-(γ : ℂ) * z) ≠ 0 := Complex.exp_ne_zero _
  have hprod : Shields.canonicalProduct (fun n => (x n : ℂ)) z ≠ 0 :=
    Shields.canonicalProduct_ne_zero h.ne_zero h.summable_inv_norm hz
  have hmul := logDeriv_fun_mul (f := fun w : ℂ => Complex.exp (-(γ : ℂ) * w))
    (g := Shields.canonicalProduct (fun n => (x n : ℂ))) z hexp hprod
    (by fun_prop)
    ((Shields.differentiable_canonicalProduct h.summable_inv_norm) z)
  rw [show (lpSymbol γ x) = (fun w : ℂ =>
      Complex.exp (-(γ : ℂ) * w) * Shields.canonicalProduct (fun n => (x n : ℂ)) w) from rfl,
    hmul,
    logDeriv_expFactor,
    Shields.logDeriv_canonicalProduct h.ne_zero h.summable_inv_norm hz]
  ring

/-- **Paper §4 `lem:critical-rigidity`, the imaginary part.**  For `z = u + iv`,

    Im(f'/f) = -v ∑_ν |x_ν - z|⁻²,

which is where reality of the critical points comes from: the constant `-γ` is real, and the
`x_ν` are real, so every term of the sum contributes `v/|x_ν - z|²`. -/
theorem im_logDeriv_lpSymbol (h : IsLPData γ x) {z : ℂ} (hz : ∀ n, ((x n : ℂ)) ≠ z) :
    (logDeriv (lpSymbol γ x) z).im
      = -(z.im * ∑' n, (Complex.normSq ((x n : ℂ) - z))⁻¹) := by
  have hsub : ∀ n, ((x n : ℂ)) - z ≠ 0 := fun n => sub_ne_zero.mpr (hz n)
  have hterm : ∀ n, (((x n : ℂ) - z)⁻¹).im = z.im * (Complex.normSq ((x n : ℂ) - z))⁻¹ := by
    intro n
    rw [Complex.inv_im]
    simp only [Complex.sub_im, Complex.ofReal_im, zero_sub, neg_neg]
    rw [div_eq_mul_inv]
  rw [logDeriv_lpSymbol h hz, Complex.sub_im,
    Complex.im_tsum (Shields.summable_inv_sub h.ne_zero h.summable_inv_norm z)]
  have hcongr : ∑' n, (((x n : ℂ) - z)⁻¹).im
      = z.im * ∑' n, (Complex.normSq ((x n : ℂ) - z))⁻¹ := by
    rw [← tsum_mul_left]
    exact tsum_congr hterm
  rw [hcongr]
  simp

/-! ### Reality -/

/-- The sum of squared reciprocals is strictly positive. -/
theorem tsum_inv_normSq_pos (h : IsLPData γ x) {z : ℂ} (hz : ∀ n, ((x n : ℂ)) ≠ z) :
    0 < ∑' n, (Complex.normSq ((x n : ℂ) - z))⁻¹ := by
  have hsub : ((x 0 : ℂ)) - z ≠ 0 := sub_ne_zero.mpr (hz 0)
  refine lt_of_lt_of_le (inv_pos.mpr (Complex.normSq_pos.mpr hsub)) ?_
  exact (summable_inv_normSq_sub h z).le_tsum 0 fun j _ =>
    inv_nonneg.mpr (Complex.normSq_nonneg _)

/-- **Paper §4 `lem:critical-rigidity`, first assertion.**  Every critical point of `f` is real.

Off the zero set this is `im_logDeriv_lpSymbol` together with strict positivity of the sum; on
the zero set there is nothing to prove, a zero of `f` being one of the real `x_ν`. -/
theorem im_eq_zero_of_deriv_eq_zero (h : IsLPData γ x) {z : ℂ}
    (hd : deriv (lpSymbol γ x) z = 0) : z.im = 0 := by
  by_cases hzero : ∃ n, ((x n : ℂ)) = z
  · obtain ⟨n, hn⟩ := hzero
    rw [← hn]
    simp
  · have hzero : ∀ n, ((x n : ℂ)) ≠ z := fun n hn => hzero ⟨n, hn⟩
    have hne : lpSymbol γ x z ≠ 0 := by
      simp only [lpSymbol, ne_eq, mul_eq_zero, not_or]
      exact ⟨Complex.exp_ne_zero _,
        Shields.canonicalProduct_ne_zero h.ne_zero h.summable_inv_norm hzero⟩
    have hlog : logDeriv (lpSymbol γ x) z = 0 := by
      rw [logDeriv_apply, hd, zero_div]
    have him := im_logDeriv_lpSymbol h hzero
    rw [hlog] at him
    have hS := tsum_inv_normSq_pos h hzero
    have : z.im * ∑' n, (Complex.normSq ((x n : ℂ) - z))⁻¹ = 0 := by
      simpa using him.symm
    rcases mul_eq_zero.mp this with h0 | h0
    · exact h0
    · exact absurd h0 hS.ne'

/-! ### Non-vacuity

The identity is not vacuous: at the symbol `x_ν = 2^ν` of `CircularRigidity` and any point off
the reals, the hypotheses hold and the conclusion has content. -/

theorem exists_im_logDeriv :
    ∃ γ : ℝ, ∃ x : ℕ → ℝ, IsLPData γ x ∧
      ∀ z : ℂ, (∀ n, ((x n : ℂ)) ≠ z) →
        (logDeriv (lpSymbol γ x) z).im
          = -(z.im * ∑' n, (Complex.normSq ((x n : ℂ) - z))⁻¹) :=
  ⟨0, fun n => (2 : ℝ) ^ n, isLPData_two_pow le_rfl,
    fun _ hz => im_logDeriv_lpSymbol (isLPData_two_pow le_rfl) hz⟩

/-! ### Axiom footprint -/

/-- info: 'ExtSinc.logDeriv_lpSymbol' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms logDeriv_lpSymbol

/-- info: 'ExtSinc.im_logDeriv_lpSymbol' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms im_logDeriv_lpSymbol

/-- info: 'ExtSinc.im_eq_zero_of_deriv_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms im_eq_zero_of_deriv_eq_zero

/-- info: 'ExtSinc.exists_im_logDeriv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms exists_im_logDeriv

end ExtSinc
