/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
-/
import ExtSinc.CriticalRigidity

/-!
# The symbol on the real axis

Formalizes the standing setup `../shields-2026-exterior-sinc-hierarchies.tex`, §4
«Critical geometry and modulus ranks» (`sec:geometry`) runs on: the `eq:product-intro` symbol
restricted to `ℝ`.

Everything in §4 past the circular rigidity is real-variable — the critical points, the gaps
`(x_j, x_{j+1})` they sit in, the sign of the curvature — so the complex symbol has to be seen
as a real function first.  It is one: the data `γ` and `x_ν` are real, so conjugation commutes
with the product and `f(\bar z) = \overline{f(z)}`, which on the real axis says `f` is real.

## Main results

* `conj_lpSymbol` — `f(conj z) = conj (f z)`, the reality of the coefficients.
* `lpReal` — the real restriction, and `ofReal_lpReal` identifying it with `f`.
* `hasDerivAt_lpReal` — it is differentiable, with the complex derivative.
* `lpReal_eq_zero_iff` — its zeros are exactly the `x_ν`.
* `IsLPOrdered` — the standing hypotheses **with the ordering** `0 < x₁ < x₂ < ⋯` that
  `eq:product-intro` asserts and the gap statements need.  `IsLPData` alone does not carry it,
  and none of §4's counting statements are true without it.

Sorry-free.
-/

open Complex Filter Metric Set Topology

namespace ExtSinc

variable {γ : ℝ} {x : ℕ → ℝ}

/-! ### The ordered hypothesis class

`eq:product-intro` asserts `0 < x₁ < x₂ < ⋯`.  `IsLPData` carries only positivity and
summability, which is all the circular rigidity needs; the gap statements of
`lem:critical-rigidity` need the ordering as well, and it is genuinely extra — without it the
`x_ν` need not even be distinct. -/

/-- The standing hypotheses of `eq:product-intro`, with the ordering of the zeros. -/
structure IsLPOrdered (γ : ℝ) (x : ℕ → ℝ) : Prop extends IsLPData γ x where
  mono : StrictMono x

namespace IsLPOrdered

theorem injective (h : IsLPOrdered γ x) : Function.Injective x := h.mono.injective

/-- The gap `(x_j, x_{j+1})` contains no zero of the symbol. -/
theorem not_mem_of_mem_gap (h : IsLPOrdered γ x) {j : ℕ} {t : ℝ}
    (ht : t ∈ Ioo (x j) (x (j + 1))) (n : ℕ) : x n ≠ t := by
  intro hn
  rcases Nat.lt_or_ge j n with hgt | hle
  · have hx : x (j + 1) ≤ x n := h.mono.monotone hgt
    rw [hn] at hx
    exact absurd ht.2 (not_lt.mpr hx)
  · have hx : x n ≤ x j := h.mono.monotone hle
    rw [hn] at hx
    exact absurd ht.1 (not_lt.mpr hx)

end IsLPOrdered

/-! ### Reality

Conjugation is a continuous ring homomorphism, so it passes through the product; the factors
`1 - z/x_ν` have real `x_ν`, so it lands on `1 - \bar z/x_ν`. -/

/-- Conjugation passes through the canonical product of a real family. -/
theorem conj_canonicalProduct (h : IsLPData γ x) (z : ℂ) :
    (starRingEnd ℂ) (Shields.canonicalProduct (fun n => (x n : ℂ)) z)
      = Shields.canonicalProduct (fun n => (x n : ℂ)) ((starRingEnd ℂ) z) := by
  rw [Shields.canonicalProduct, Shields.canonicalProduct,
    (Shields.multipliable_canonical h.summable_inv_norm z).map_tprod (starRingEnd ℂ)
      Complex.continuous_conj]
  exact tprod_congr fun n => by
    rw [map_sub, map_one, map_div₀, Complex.conj_ofReal]

/-- **The symbol has real coefficients**: `f(\bar z) = \overline{f(z)}`. -/
theorem conj_lpSymbol (h : IsLPData γ x) (z : ℂ) :
    (starRingEnd ℂ) (lpSymbol γ x z) = lpSymbol γ x ((starRingEnd ℂ) z) := by
  rw [lpSymbol, lpSymbol, map_mul, ← Complex.exp_conj, conj_canonicalProduct h]
  congr 2
  rw [map_mul, map_neg, Complex.conj_ofReal]

/-- On the real axis the symbol is real. -/
theorem im_lpSymbol_ofReal (h : IsLPData γ x) (t : ℝ) : (lpSymbol γ x (t : ℂ)).im = 0 := by
  have hc := conj_lpSymbol h (t : ℂ)
  rw [Complex.conj_ofReal] at hc
  have := congrArg Complex.im hc
  rw [Complex.conj_im] at this
  linarith

/-- Paper §4 `sec:geometry` — the symbol as a function of a real variable. -/
noncomputable def lpReal (γ : ℝ) (x : ℕ → ℝ) (t : ℝ) : ℝ := (lpSymbol γ x (t : ℂ)).re

/-- The real restriction *is* the symbol. -/
theorem ofReal_lpReal (h : IsLPData γ x) (t : ℝ) : ((lpReal γ x t : ℝ) : ℂ) = lpSymbol γ x t := by
  rw [lpReal]
  refine Complex.ext ?_ ?_
  · simp
  · simp [im_lpSymbol_ofReal h t]

/-! ### Differentiability -/

/-- The symbol is entire. -/
theorem differentiable_lpSymbol (h : IsLPData γ x) : Differentiable ℂ (lpSymbol γ x) := by
  refine Differentiable.mul (by fun_prop) ?_
  exact Shields.differentiable_canonicalProduct h.summable_inv_norm

/-- The real restriction is differentiable, with the complex derivative. -/
theorem hasDerivAt_lpReal (h : IsLPData γ x) (t : ℝ) :
    HasDerivAt (lpReal γ x) ((deriv (lpSymbol γ x) (t : ℂ)).re) t :=
  ((differentiable_lpSymbol h (t : ℂ)).hasDerivAt).real_of_complex

theorem continuous_lpReal (h : IsLPData γ x) : Continuous (lpReal γ x) := by
  refine continuous_iff_continuousAt.mpr fun t => (hasDerivAt_lpReal h t).continuousAt

/-! ### The zero set on the axis -/

/-- The real restriction vanishes exactly at the `x_ν`. -/
theorem lpReal_eq_zero_iff (h : IsLPData γ x) (t : ℝ) :
    lpReal γ x t = 0 ↔ ∃ n, x n = t := by
  constructor
  · intro h0
    have hz : lpSymbol γ x (t : ℂ) = 0 := by rw [← ofReal_lpReal h t, h0, Complex.ofReal_zero]
    have hprod : Shields.canonicalProduct (fun n => (x n : ℂ)) (t : ℂ) = 0 := by
      rcases mul_eq_zero.mp hz with hc | hc
      · exact absurd hc (Complex.exp_ne_zero _)
      · exact hc
    obtain ⟨n, hn⟩ :=
      (Shields.canonicalProduct_eq_zero_iff h.ne_zero h.summable_inv_norm (t : ℂ)).mp hprod
    exact ⟨n, by exact_mod_cast hn⟩
  · rintro ⟨n, hn⟩
    have hz : lpSymbol γ x (t : ℂ) = 0 := by
      rw [lpSymbol,
        Shields.canonicalProduct_eq_zero _ (h.ne_zero n) (by exact_mod_cast hn), mul_zero]
    rw [lpReal, hz, Complex.zero_re]

/-- Off the `x_ν` the real restriction is nonzero. -/
theorem lpReal_ne_zero (h : IsLPData γ x) {t : ℝ} (ht : ∀ n, x n ≠ t) : lpReal γ x t ≠ 0 :=
  fun h0 => by
    obtain ⟨n, hn⟩ := (lpReal_eq_zero_iff h t).mp h0
    exact ht n hn

/-! ### Non-vacuity -/

theorem isLPOrdered_two_pow {γ : ℝ} (hγ : 0 ≤ γ) : IsLPOrdered γ (fun n => (2 : ℝ) ^ n) where
  toIsLPData := isLPData_two_pow hγ
  mono := fun _ _ hab => by
    exact pow_lt_pow_right₀ (by norm_num) hab

/-! ### Axiom footprint -/

/-- info: 'ExtSinc.conj_lpSymbol' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms conj_lpSymbol

/-- info: 'ExtSinc.ofReal_lpReal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ofReal_lpReal

/-- info: 'ExtSinc.hasDerivAt_lpReal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms hasDerivAt_lpReal

/-- info: 'ExtSinc.lpReal_eq_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms lpReal_eq_zero_iff

/-- info: 'ExtSinc.isLPOrdered_two_pow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms isLPOrdered_two_pow

end ExtSinc
