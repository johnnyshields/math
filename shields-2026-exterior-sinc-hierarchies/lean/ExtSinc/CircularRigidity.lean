/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
-/
import Shields.Analysis.Complex.CanonicalProduct

/-!
# Circular rigidity of the Laguerre--Pólya symbol

Formalizes `../shields-2026-exterior-sinc-hierarchies.tex`, §4 «Critical geometry and modulus
ranks» (`sec:geometry`): `lem:circular-rigidity`, `eq:equal-level-equal-radius`, and
`cor:radial-min`.

The symbol is the type-I Laguerre--Pólya function of `eq:product-intro`,

    f(t) = e^{-γt} ∏_ν (1 - t/x_ν),   γ ≥ 0,  0 < x₁ < x₂ < ⋯,  ∑ 1/x_ν < ∞,

built here on `Shields.canonicalProduct`.

## The parametrization

The paper states the rigidity as strict monotonicity of `θ ↦ |f(Re^{iθ})|` on `[0,π]`.  What is
proved here is the equivalent statement one order more directly: **on a circle, `‖f‖` is a
strictly decreasing function of the real part.**  The two are the same fact, since `Re(Re^{iθ})
= R cos θ` and `cos` is strictly decreasing on `[0,π]`, and the real-part form avoids `arg`
entirely — no branch cut, no case at `θ = 0` or `θ = π`, and no trigonometry in any proof.

It is also where the mechanism is visible.  Every factor's squared modulus is

    ‖1 - z/x‖² = 1 - 2 Re(z)/x + ‖z‖²/x²,

which on a fixed circle depends on `z` **only** through `Re z`, decreasingly, because `x > 0`;
and `‖e^{-γz}‖ = e^{-γ Re z}` does too.  The paper's own display
`(1-R/x)² + 2(R/x)(1-cos θ)` is this identity with `Re z = R cos θ` substituted, which
`normSq_one_sub_div_ofReal_polar` records.

## Main results

* `norm_lpSymbol_lt_of_re_lt` — **`lem:circular-rigidity`**: on `‖z‖ = ‖z'‖`, `Re z' < Re z`
  gives `‖f z‖ < ‖f z'‖`.
* `norm_lpSymbol_strictAntiOn_re` — the same, as strict antitonicity along the circle.
* `eq_or_eq_conj_of_norm_eq` — **`eq:equal-level-equal-radius`**: equal moduli of `f` at equal
  `|z|` force `z' = z` or `z' = conj z`.
* `norm_lpSymbol_radial_min` — **`cor:radial-min`**: the minimum of `‖f‖` on `‖z‖ = R` is
  attained, uniquely, at `z = R`.

No case distinction at a zero radius is required, and none is made: when `R = x_ν` the value at
the real point is `0`, and `0` is *below* every other value on the circle, which is what the
statement asserts.  Every other point of the circle has `Re z < R`, hence lies off the positive
reals, hence off the zero set.

Sorry-free.
-/

open Complex Filter Metric Set Topology

namespace ExtSinc

/-! ### The symbol -/

/-- Paper §1 `eq:product-intro` — the type-I Laguerre--Pólya symbol
`f(t) = e^{-γt} ∏(1 - t/x_ν)`, the zeros being the positive reals `x_ν`. -/
noncomputable def lpSymbol (γ : ℝ) (x : ℕ → ℝ) (z : ℂ) : ℂ :=
  Complex.exp (-(γ : ℂ) * z) * Shields.canonicalProduct (fun n => (x n : ℂ)) z

variable {γ : ℝ} {x : ℕ → ℝ}

/-- The standing hypotheses of `eq:product-intro`, packaged: the zeros are positive and their
reciprocals are summable. -/
structure IsLPData (γ : ℝ) (x : ℕ → ℝ) : Prop where
  gamma_nonneg : 0 ≤ γ
  pos : ∀ n, 0 < x n
  summable : Summable fun n => (x n)⁻¹

namespace IsLPData

theorem ne_zero (h : IsLPData γ x) (n : ℕ) : ((x n : ℂ)) ≠ 0 := by
  simpa using (h.pos n).ne'

theorem summable_inv_norm (h : IsLPData γ x) : Summable fun n => ‖(x n : ℂ)‖⁻¹ := by
  refine h.summable.congr fun n => ?_
  rw [Complex.norm_real, Real.norm_of_nonneg (h.pos n).le]

end IsLPData

/-! ### The factor identity

`‖1 - z/x‖²` on a circle is an affine, strictly decreasing function of `Re z`.  This is the
whole of `lem:circular-rigidity`; everything below is bookkeeping around it. -/

/-- **The factor's squared modulus.**  For real `x ≠ 0`,
`‖1 - z/x‖² = 1 - 2 Re(z)/x + ‖z‖²/x²`. -/
theorem normSq_one_sub_div_ofReal {x : ℝ} (hx : x ≠ 0) (z : ℂ) :
    Complex.normSq (1 - z / (x : ℂ)) = 1 - 2 * z.re / x + Complex.normSq z / x ^ 2 := by
  have hxc : ((x : ℂ)) ≠ 0 := by exact_mod_cast hx
  rw [Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im,
    Complex.div_re, Complex.div_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.normSq_apply]
  field_simp
  ring

/-- The paper's own display: with `z = Re^{iθ}`, the squared factor is
`(1 - R/x)² + 2(R/x)(1 - cos θ)`.  Recorded to show that the real-part form used throughout is
that identity, not a different one. -/
theorem normSq_one_sub_div_ofReal_polar {x R θ : ℝ} (hx : x ≠ 0) :
    Complex.normSq (1 - ((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) / (x : ℂ))
      = (1 - R / x) ^ 2 + 2 * (R / x) * (1 - Real.cos θ) := by
  have hone : Complex.normSq (Complex.exp ((θ : ℂ) * Complex.I)) = 1 := by
    rw [Complex.normSq_apply, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    nlinarith [Real.sin_sq_add_cos_sq θ]
  have hz : ((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)).re = R * Real.cos θ := by
    rw [Complex.mul_re, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
      Complex.ofReal_re, Complex.ofReal_im]
    ring
  have hnorm : Complex.normSq ((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) = R ^ 2 := by
    rw [Complex.normSq_mul, Complex.normSq_ofReal, hone]
    ring
  rw [normSq_one_sub_div_ofReal hx, hz, hnorm]
  field_simp
  ring

/-- Equal moduli give equal `normSq`. -/
theorem normSq_eq_of_norm_eq {z z' : ℂ} (hnorm : ‖z‖ = ‖z'‖) :
    Complex.normSq z = Complex.normSq z' := by
  rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, hnorm]

/-- **Strict decrease of a factor in the real part**, on a fixed circle. -/
theorem norm_one_sub_div_lt {xn : ℝ} (hxn : 0 < xn) {z z' : ℂ}
    (hnorm : ‖z‖ = ‖z'‖) (hre : z'.re < z.re) :
    ‖1 - z / (xn : ℂ)‖ < ‖1 - z' / (xn : ℂ)‖ := by
  have hinv : (0 : ℝ) < xn⁻¹ := inv_pos.mpr hxn
  have h1 : ‖1 - z / (xn : ℂ)‖ ^ 2 < ‖1 - z' / (xn : ℂ)‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
      normSq_one_sub_div_ofReal hxn.ne' z, normSq_one_sub_div_ofReal hxn.ne' z',
      normSq_eq_of_norm_eq hnorm]
    have hmul : 2 * z'.re * xn⁻¹ < 2 * z.re * xn⁻¹ :=
      mul_lt_mul_of_pos_right (by linarith) hinv
    simp only [div_eq_mul_inv]
    linarith
  nlinarith [norm_nonneg (1 - z / (xn : ℂ)), norm_nonneg (1 - z' / (xn : ℂ)), h1]

/-- Non-strict decrease, which is what the summable comparison needs off the strict index. -/
theorem norm_one_sub_div_le {xn : ℝ} (hxn : 0 < xn) {z z' : ℂ}
    (hnorm : ‖z‖ = ‖z'‖) (hre : z'.re ≤ z.re) :
    ‖1 - z / (xn : ℂ)‖ ≤ ‖1 - z' / (xn : ℂ)‖ := by
  have hinv : (0 : ℝ) < xn⁻¹ := inv_pos.mpr hxn
  have h1 : ‖1 - z / (xn : ℂ)‖ ^ 2 ≤ ‖1 - z' / (xn : ℂ)‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
      normSq_one_sub_div_ofReal hxn.ne' z, normSq_one_sub_div_ofReal hxn.ne' z',
      normSq_eq_of_norm_eq hnorm]
    have hmul : 2 * z'.re * xn⁻¹ ≤ 2 * z.re * xn⁻¹ :=
      mul_le_mul_of_nonneg_right (by linarith) hinv.le
    simp only [div_eq_mul_inv]
    linarith
  nlinarith [norm_nonneg (1 - z / (xn : ℂ)), norm_nonneg (1 - z' / (xn : ℂ)), h1]

/-! ### The zero set meets the circle only at the positive real point -/

/-- On `‖z‖ = R`, the symbol vanishes only where `Re z = R`, i.e. only at `z = R`.  So a point
of the circle with `Re z < R` is off the zero set, which is what removes the need for a case
distinction at a zero radius. -/
theorem canonicalProduct_ne_zero_of_re_lt (h : IsLPData γ x) {z : ℂ} (hz : z.re < ‖z‖) (n : ℕ) :
    ((x n : ℂ)) ≠ z := by
  intro hn
  have hre : z.re = ‖z‖ := by
    rw [← hn]
    simp [Complex.norm_real, Real.norm_of_nonneg (h.pos n).le]
  exact absurd hre (ne_of_lt hz)

/-! ### The comparison

The product comparison runs through `∑ log`, not through a product inequality: `ℝ` under
multiplication is not an `IsOrderedMonoid`.  Strictness comes from `tsum_lt_tsum` at the index
`0`, every other index contributing the non-strict bound. -/

/-- **Paper §4 `lem:circular-rigidity`.**  On a circle the symbol's modulus strictly decreases
in the real part:

    ‖z‖ = ‖z'‖  and  Re z' < Re z   ⟹   ‖f(z)‖ < ‖f(z')‖.

With `z = Re^{iθ₁}`, `z' = Re^{iθ₂}` and `0 ≤ θ₁ < θ₂ ≤ π` this is the paper's statement, `cos`
being strictly decreasing there. -/
theorem norm_lpSymbol_lt_of_re_lt (h : IsLPData γ x) {z z' : ℂ}
    (hnorm : ‖z‖ = ‖z'‖) (hre : z'.re < z.re) :
    ‖lpSymbol γ x z‖ < ‖lpSymbol γ x z'‖ := by
  have hxne := h.ne_zero
  have hsum := h.summable_inv_norm
  -- `z'` is off the zero set: its real part is below the radius
  have hz'lt : z'.re < ‖z'‖ := by
    have : z.re ≤ ‖z‖ := Complex.re_le_norm z
    rw [← hnorm]
    linarith
  have hz'ne : ∀ n, ((x n : ℂ)) ≠ z' := canonicalProduct_ne_zero_of_re_lt h hz'lt
  -- the exponential factor
  have hexp : ∀ w : ℂ, ‖Complex.exp (-(γ : ℂ) * w)‖ = Real.exp (-(γ * w.re)) := by
    intro w
    rw [Complex.norm_exp]
    congr 1
    simp [Complex.mul_re]
  have hexplt : Real.exp (-(γ * z.re)) ≤ Real.exp (-(γ * z'.re)) := by
    refine Real.exp_le_exp.mpr ?_
    nlinarith [h.gamma_nonneg]
  -- the product factor, split on whether `z` is a zero
  rcases Classical.em (∃ n, ((x n : ℂ)) = z) with ⟨n, hn⟩ | hznone
  · -- `f(z) = 0`, and `f(z') ≠ 0`
    have hz0 : Shields.canonicalProduct (fun n => (x n : ℂ)) z = 0 :=
      Shields.canonicalProduct_eq_zero _ (hxne n) hn
    have hz'0 : Shields.canonicalProduct (fun n => (x n : ℂ)) z' ≠ 0 :=
      Shields.canonicalProduct_ne_zero hxne hsum hz'ne
    rw [lpSymbol, lpSymbol, hz0, mul_zero, norm_zero]
    exact norm_pos_iff.mpr (by
      simp only [ne_eq, mul_eq_zero, not_or]
      exact ⟨Complex.exp_ne_zero _, hz'0⟩)
  · have hzlt : ∀ n, ((x n : ℂ)) ≠ z := fun n hn => hznone ⟨n, hn⟩
    have hfacz : ∀ n, (1 : ℂ) - z / (x n : ℂ) ≠ 0 := fun n hcon => by
      rw [sub_eq_zero, eq_comm, div_eq_one_iff_eq (hxne n)] at hcon
      exact hzlt n hcon.symm
    have hprod : ‖Shields.canonicalProduct (fun n => (x n : ℂ)) z‖
        < ‖Shields.canonicalProduct (fun n => (x n : ℂ)) z'‖ := by
      rw [Shields.norm_canonicalProduct_eq_exp_tsum hxne hsum hzlt,
        Shields.norm_canonicalProduct_eq_exp_tsum hxne hsum hz'ne, Real.exp_lt_exp]
      refine Summable.tsum_lt_tsum (i := 0) (fun n => ?_) ?_
        (Shields.summable_log_norm_factor hsum z)
        (Shields.summable_log_norm_factor hsum z')
      · exact Real.log_le_log (norm_pos_iff.mpr (hfacz n))
          (norm_one_sub_div_le (h.pos n) hnorm hre.le)
      · exact Real.log_lt_log (norm_pos_iff.mpr (hfacz 0))
          (norm_one_sub_div_lt (h.pos 0) hnorm hre)
    rw [lpSymbol, lpSymbol, norm_mul, norm_mul, hexp, hexp]
    exact mul_lt_mul' hexplt hprod (norm_nonneg _) (Real.exp_pos _)

/-- **Paper §4 `lem:circular-rigidity`, antitone form.**  Along a circle of radius `R`, the
modulus of the symbol is strictly antitone in the real part. -/
theorem norm_lpSymbol_strictAntiOn_re (h : IsLPData γ x) (R : ℝ) :
    ∀ z ∈ sphere (0 : ℂ) R, ∀ z' ∈ sphere (0 : ℂ) R,
      z'.re < z.re → ‖lpSymbol γ x z‖ < ‖lpSymbol γ x z'‖ := by
  intro z hz z' hz' hre
  rw [mem_sphere_iff_norm, sub_zero] at hz hz'
  exact norm_lpSymbol_lt_of_re_lt h (by rw [hz, hz']) hre

/-! ### The two consequences -/

/-- **Paper §4 `eq:equal-level-equal-radius`.**  Equal moduli of `f` at equal `|z|` force the
two points to agree or to be conjugate.  This is the paper's statement: the hypothesis is on the
moduli, with no side condition on the value. -/
theorem eq_or_eq_conj_of_norm_eq (h : IsLPData γ x) {z z' : ℂ}
    (hnorm : ‖z‖ = ‖z'‖) (hval : ‖lpSymbol γ x z‖ = ‖lpSymbol γ x z'‖) :
    z' = z ∨ z' = (starRingEnd ℂ) z := by
  -- the real parts agree, by strict antitonicity in both directions
  have hre : z.re = z'.re := by
    rcases lt_trichotomy z'.re z.re with hlt | heq | hgt
    · exact absurd hval (ne_of_lt (norm_lpSymbol_lt_of_re_lt h hnorm hlt))
    · exact heq.symm
    · exact absurd hval.symm (ne_of_lt (norm_lpSymbol_lt_of_re_lt h hnorm.symm hgt))
  -- equal modulus and equal real part leave the imaginary parts equal up to sign
  have hns := normSq_eq_of_norm_eq hnorm
  simp only [Complex.normSq_apply] at hns
  have him : z.im ^ 2 = z'.im ^ 2 := by
    linear_combination hns - (z.re + z'.re) * hre
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp him with hi | hi
  · exact Or.inl (Complex.ext hre.symm hi.symm)
  · refine Or.inr (Complex.ext ?_ ?_)
    · simpa using hre.symm
    · simp only [Complex.conj_im]
      linarith

/-- **Paper §4 `cor:radial-min`.**  For every `R > 0` the minimum of `‖f‖` on `|z| = R` is
attained at `z = R`, and only there. -/
theorem norm_lpSymbol_radial_min (h : IsLPData γ x) {R : ℝ} (hR : 0 < R) {z : ℂ}
    (hz : ‖z‖ = R) (hne : z ≠ (R : ℂ)) :
    ‖lpSymbol γ x (R : ℂ)‖ < ‖lpSymbol γ x z‖ := by
  refine norm_lpSymbol_lt_of_re_lt h (by simp [Complex.norm_real, abs_of_pos hR, hz]) ?_
  have hre : z.re ≤ R := by
    have := Complex.re_le_norm z
    rw [hz] at this
    exact this
  rcases eq_or_lt_of_le hre with heq | hlt
  · -- `Re z = R = ‖z‖` forces `z = R`, contradicting `hne`
    exfalso
    refine hne (Complex.ext (by simpa using heq) ?_)
    have hz2 : Complex.normSq z = R ^ 2 := by
      rw [Complex.normSq_eq_norm_sq, hz]
    simp only [Complex.normSq_apply] at hz2
    have him : z.im * z.im = 0 := by linear_combination hz2 - (R + z.re) * heq
    simpa using mul_self_eq_zero.mp him
  · simpa using hlt

/-! ### Non-vacuity

The hypothesis class is inhabited by a genuine infinite-zero symbol: `x_ν = 2^ν` has summable
reciprocals, so `IsLPData` holds at every `γ ≥ 0`.  Without a witness the results above would
be consistent with an empty class. -/

theorem isLPData_two_pow {γ : ℝ} (hγ : 0 ≤ γ) : IsLPData γ (fun n => (2 : ℝ) ^ n) where
  gamma_nonneg := hγ
  pos := fun n => by positivity
  summable := by
    refine (summable_geometric_of_lt_one (r := (2 : ℝ)⁻¹) (by norm_num) (by norm_num)).congr ?_
    intro n
    rw [← inv_pow]

/-- The whole package is inhabited, at a symbol with infinitely many distinct zeros. -/
theorem exists_radial_min :
    ∃ γ : ℝ, ∃ x : ℕ → ℝ, IsLPData γ x ∧
      ∀ z : ℂ, ‖z‖ = 1 → z ≠ 1 → ‖lpSymbol γ x 1‖ < ‖lpSymbol γ x z‖ :=
  ⟨0, fun n => (2 : ℝ) ^ n, isLPData_two_pow le_rfl, fun z hz hne =>
    norm_lpSymbol_radial_min (isLPData_two_pow le_rfl) one_pos (by simpa using hz)
      (by simpa using hne)⟩

/-! ### Axiom footprint -/

/-- info: 'ExtSinc.normSq_one_sub_div_ofReal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms normSq_one_sub_div_ofReal

/-- info: 'ExtSinc.normSq_one_sub_div_ofReal_polar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms normSq_one_sub_div_ofReal_polar

/-- info: 'ExtSinc.norm_lpSymbol_lt_of_re_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms norm_lpSymbol_lt_of_re_lt

/-- info: 'ExtSinc.eq_or_eq_conj_of_norm_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms eq_or_eq_conj_of_norm_eq

/-- info: 'ExtSinc.norm_lpSymbol_radial_min' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms norm_lpSymbol_radial_min

/-- info: 'ExtSinc.exists_radial_min' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms exists_radial_min

end ExtSinc
