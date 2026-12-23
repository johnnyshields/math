/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johnny Shields
-/
import NewtonBoundary.Expansion

/-!
# `prop:app-Newton-expansion`: the scaling `t = τ(1 - z/n)`

Formalizes `shields-2026-toeplitz-newton-boundary.tex`, appendix A (`app:Newton-proof`),
`prop:app-Newton-expansion` — the step that turns the all-local term of `lem:appNF-outer` into
the profile `eq:appNF-Jk`.

`Expansion` supplies the estimates: the Vandermonde scaling `Δ(t)² = (τ/n)^{k(k-1)}Δ(z)²`, the
substitution error `(1-z/n)^{-n} = e^z(1+O(n^{-1}))`, the additive propagation through a `k`-fold
product, the `2^k` bookkeeping and `Dnk_split`.  What is added here is the change of variable
itself and the passage from a bound on the integrand to a bound on the `k`-fold integral.

## The change of variable

The local contour `C_n` is the image of the fixed circle `|z| = R₀` under `z ↦ τ(1 - z/n)`,
which is the circle about `τ` of radius `‖τ/n‖R₀`.  The substitution is therefore an affine
change of variable in a **one-variable** circle integral, and `circleIntegral_affine` is it:
`∮_{|w - c| = ‖b‖R} f(w)\,dw = b∮_{|z| = R} f(c + bz)\,dz`, for every `b`, with no hypothesis
beyond `0 ≤ R`.  Its proof is that `c + b\,\mathrm{circleMap}\,0\,R\,θ` is
`\mathrm{circleMap}\,c\,(‖b‖R)\,(θ + \arg b)`, so the two integrands differ by a rotation of the
parameter, which a `2π`-periodic integrand does not see.

**No polycircle about `τ` is ever formed.**  `Dnk_split` has already separated the `k`-fold
integral into products of one-variable integrals, so the substitution enters one variable at a
time; the `k` copies are put back together in the `z` variable by
`circleIntegralPow_vandermondeSq_comp_prod`, a twisted form of `Expansion`'s resummation in
which the monomials carry `g(z)` while the contour carries `z`.  That is what lets `Δ(τ(1-z/n))²`
appear inside a `z`-integral and be scaled by `vandermondeProd_local_sq`.

## Main results

* `circleIntegral_affine`, `circleIntegral_local_sub` — the change of variable.
* `circleIntegralPow_vandermondeSq_comp_prod` — the twisted resummation.
* `local_prod_eq` — the all-local term of `Dnk_split` as one `k`-fold integral in `z`, with the
  scaling factor `(-(τ/n))^k(τ/n)^{k(k-1)}` pulled out.
* `norm_circleIntegralPow_vandermondeSq_sub_le` — an additive `ε` on the one-variable factor
  becomes an additive `(2πR₀)^k(2R₀)^{k(k-1)}k(B+ε)^{k-1}ε` on the `k`-fold integral.  Additive,
  never multiplicative, which is what keeps `prop:app-Newton-expansion` valid at zeros of `𝒥_k`.
* `local_term_eq_Jk` and `norm_local_sub_Jk_le` — the all-local term against
  `(scaling)·W^k·k!(2πi)^k𝒥_k`, with the error explicit.
* `appNF_exterior_asymptotic` — `eq:appNF-exterior-asymptotic` assembled: the scaling constant
  is `σ_kτ^{-kn}n^{k(r-ν-k)}` after the two signs cancel, and the error is additive.

Sorry-free.
-/

open scoped Real BigOperators
open Complex Filter Finset Metric Set Polynomial

namespace NewtonBoundary

/-! ## The affine change of variable in a circle integral -/

/-- `c + b\,\mathrm{circleMap}\,0\,R\,θ = \mathrm{circleMap}\,c\,(‖b‖R)\,(θ + \arg b)`: an
affine map carries a circle about `0` to a circle about `c`, rotating the parameter by `arg b`
and scaling the radius by `‖b‖`. -/
theorem affine_circleMap (c b : ℂ) (R θ : ℝ) :
    c + b * circleMap 0 R θ = circleMap c (‖b‖ * R) (θ + Complex.arg b) := by
  have hb : (‖b‖ : ℂ) * Complex.exp (Complex.arg b * I) = b := Complex.norm_mul_exp_arg_mul_I b
  simp only [circleMap, zero_add, Complex.ofReal_add, Complex.ofReal_mul, add_mul,
    Complex.exp_add]
  linear_combination (-(R : ℂ) * Complex.exp (θ * I)) * hb

/-- The same for the Jacobian factor, which the affine map scales by `b` outright. -/
theorem affine_deriv_circleMap (b : ℂ) (R θ : ℝ) :
    b * circleMap 0 R θ = circleMap 0 (‖b‖ * R) (θ + Complex.arg b) := by
  simpa using affine_circleMap 0 b R θ

/-- **The affine change of variable.**  `∮_{|w-c| = ‖b‖R} f(w)\,dw = b∮_{|z| = R} f(c+bz)\,dz`.
The parameter shift by `arg b` is invisible to a `2π`-periodic integrand. -/
theorem circleIntegral_affine (f : ℂ → ℂ) (c b : ℂ) (R : ℝ) :
    (∮ w in C(c, ‖b‖ * R), f w) = b * ∮ z in C((0 : ℂ), R), f (c + b * z) := by
  set g : ℝ → ℂ := fun φ => circleMap 0 (‖b‖ * R) φ * I * f (circleMap c (‖b‖ * R) φ) with hg
  have hper : Function.Periodic g (2 * π) := by
    intro φ
    simp only [hg]
    rw [periodic_circleMap 0 (‖b‖ * R) φ, periodic_circleMap c (‖b‖ * R) φ]
  have hL : (∮ w in C(c, ‖b‖ * R), f w) = ∫ φ in (0 : ℝ)..(2 * π), g φ := by
    simp only [circleIntegral, deriv_circleMap, smul_eq_mul, hg]
  have hR : b * (∮ z in C((0 : ℂ), R), f (c + b * z))
      = ∫ θ in (0 : ℝ)..(2 * π), g (θ + Complex.arg b) := by
    simp only [circleIntegral, deriv_circleMap, smul_eq_mul]
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    simp only [hg]
    rw [affine_circleMap c b R θ, ← affine_deriv_circleMap b R θ]
    ring
  have key : (∫ θ in (0 : ℝ)..(2 * π), g (θ + Complex.arg b))
      = ∫ φ in (0 : ℝ)..(2 * π), g φ := by
    rw [intervalIntegral.integral_comp_add_right g (Complex.arg b), zero_add]
    have h2 := hper.intervalIntegral_add_eq (Complex.arg b) 0
    rw [zero_add] at h2
    rw [show 2 * π + Complex.arg b = Complex.arg b + 2 * π from by ring]
    exact h2
  rw [hL, hR, key]

/-- The local radius of `prop:app-Newton-expansion`: the circle `|z| = R₀` maps to the circle
about `τ` of radius `‖τ/n‖R₀` under `z ↦ τ(1 - z/n)`. -/
noncomputable def localRadius (τ nn : ℂ) (R₀ : ℝ) : ℝ := ‖τ / nn‖ * R₀

/-- **The substitution `t = τ(1 - z/n)` in a one-variable contour integral.**  The factor
`-(τ/n)` is `dt/dz`, and its sign is what cancels the sign of `-C_n` in the deformation. -/
theorem circleIntegral_local_sub (f : ℂ → ℂ) (τ nn : ℂ) (R₀ : ℝ) :
    (∮ t in C(τ, localRadius τ nn R₀), f t)
      = -(τ / nn) * ∮ z in C((0 : ℂ), R₀), f (τ * (1 - z / nn)) := by
  have hnorm : ‖-(τ / nn)‖ = ‖τ / nn‖ := norm_neg _
  have h := circleIntegral_affine f τ (-(τ / nn)) R₀
  rw [hnorm] at h
  have hfun : (fun z : ℂ => f (τ + -(τ / nn) * z)) = fun z : ℂ => f (τ * (1 - z / nn)) := by
    funext z
    congr 1
    ring
  rw [localRadius, h, hfun]

/-! ## The twisted resummation -/

/-- The Andréief integrand with the Vandermonde read in a **transformed** variable:
`Δ(g(z))²∏_a h(z_a)` separates into a finite sum of products of one-variable functions, the
monomials carrying `g(z)` and the remaining factor `h(z)`. -/
theorem vandermondeSq_comp_prod_eq_sum {k : ℕ} (g h : ℂ → ℂ) (z : Fin k → ℂ) :
    vandermondeProd (fun a => g (z a)) ^ 2 * ∏ a, h (z a)
      = ∑ p : Equiv.Perm (Fin k) × Equiv.Perm (Fin k),
          ((Equiv.Perm.sign p.1 : ℤ) : ℂ) * ((Equiv.Perm.sign p.2 : ℤ) : ℂ) *
            ∏ a, (g (z a) ^ ((p.1 a : ℕ) + (p.2 a : ℕ)) * h (z a)) := by
  rw [vandermondeProd_sq_expand, Finset.sum_mul]
  refine Finset.sum_congr rfl fun p _ => ?_
  have hd : (∏ a, g (z a) ^ ((p.1 a : ℕ) + (p.2 a : ℕ))) * ∏ a, h (z a)
      = ∏ a, (g (z a) ^ ((p.1 a : ℕ) + (p.2 a : ℕ)) * h (z a)) := Finset.prod_mul_distrib.symm
  rw [mul_assoc, hd]

set_option maxHeartbeats 1000000 in
-- The twisted `k`-fold Fubini carries a substitution through every factor of the permutation
-- sum, so the elaboration is heavier than the untwisted form and exceeds the default budget.
/-- **The twisted resummation.**  The `k`-fold integral of `Δ(g(z))²∏_a h(z_a)` over the
polycircle `|z_a| = ρ` is the permutation sum of products of one-variable integrals of
`g(z)^m h(z)`.  With `g = \mathrm{id}` this is
`Expansion.circleIntegralPow_vandermondeSq_prod`; the point of the general form is that the
contour stays in `z` while the monomials follow the substituted variable. -/
theorem circleIntegralPow_vandermondeSq_comp_prod {k : ℕ} {ρ : ℝ} (hρ : 0 < ρ) {g h : ℂ → ℂ}
    (hg : ContinuousOn g (sphere (0 : ℂ) ρ)) (hh : ContinuousOn h (sphere (0 : ℂ) ρ)) :
    circleIntegralPow k ρ (fun z => vandermondeProd (fun a => g (z a)) ^ 2 * ∏ a, h (z a))
      = ∑ p : Equiv.Perm (Fin k) × Equiv.Perm (Fin k),
          ((Equiv.Perm.sign p.1 : ℤ) : ℂ) * ((Equiv.Perm.sign p.2 : ℤ) : ℂ) *
            ∏ a, ∮ z in C((0 : ℂ), ρ), g z ^ ((p.1 a : ℕ) + (p.2 a : ℕ)) * h z := by
  classical
  have hmapsTo : ∀ a : Fin k, Set.MapsTo (fun t : Fin k → ℂ => t a) (polyCircle k ρ)
      (sphere (0 : ℂ) ρ) := by
    intro a t ht
    rw [mem_sphere_zero_iff_norm, mem_polyCircle.mp ht a, abs_of_pos hρ]
  have hint : ∀ m : Fin k → ℕ, CircleIntegrablePow k ρ
      (fun z => ∏ a, (g (z a) ^ m a * h (z a))) := by
    intro m
    refine CircleIntegrablePow.of_continuousOn (continuousOn_finsetProd _ fun a _ => ?_)
    exact ((hg.comp (continuous_apply a).continuousOn (hmapsTo a)).pow _).mul
      (hh.comp (continuous_apply a).continuousOn (hmapsTo a))
  rw [circleIntegralPow_congr (fun z _ => vandermondeSq_comp_prod_eq_sum g h z),
    circleIntegralPow_finset_sum _ _ (fun p _ =>
      (hint (fun a => (p.1 a : ℕ) + (p.2 a : ℕ))).const_mul _)]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [circleIntegralPow_const_mul,
    circleIntegralPow_prod (k := k) ρ (fun a z => g z ^ ((p.1 a : ℕ) + (p.2 a : ℕ)) * h z)]

/-- **The all-local term as one `k`-fold integral in `z`.**  Substituting one variable at a time
and resumming gives the Andréief integrand back, now in the scaled variable, and
`vandermondeProd_local_sq` pulls the whole scaling out in front. -/
theorem local_prod_eq {k : ℕ} {R₀ : ℝ} (hR₀ : 0 < R₀) (τ nn : ℂ) (f : ℂ → ℂ)
    (hf : ContinuousOn (fun z : ℂ => f (τ * (1 - z / nn))) (sphere (0 : ℂ) R₀)) :
    (∑ p : Equiv.Perm (Fin k) × Equiv.Perm (Fin k),
        ((Equiv.Perm.sign p.1 : ℤ) : ℂ) * ((Equiv.Perm.sign p.2 : ℤ) : ℂ) *
          ∏ a, ∮ t in C(τ, localRadius τ nn R₀),
            t ^ ((p.1 a : ℕ) + (p.2 a : ℕ)) * f t)
      = (-(τ / nn)) ^ k * (τ / nn) ^ (k * (k - 1)) *
          circleIntegralPow k R₀
            (fun z => vandermondeProd z ^ 2 * ∏ a, f (τ * (1 - z a / nn))) := by
  classical
  have hg : ContinuousOn (fun z : ℂ => τ * (1 - z / nn)) (sphere (0 : ℂ) R₀) :=
    (continuousOn_const.mul (continuousOn_const.sub (continuousOn_id.div_const _)))
  -- Substitute in each one-variable integral.
  have hone : ∀ m : ℕ, (∮ t in C(τ, localRadius τ nn R₀), t ^ m * f t)
      = -(τ / nn) * ∮ z in C((0 : ℂ), R₀),
          (τ * (1 - z / nn)) ^ m * f (τ * (1 - z / nn)) := by
    intro m
    exact circleIntegral_local_sub (fun t => t ^ m * f t) τ nn R₀
  have hsum : (∑ p : Equiv.Perm (Fin k) × Equiv.Perm (Fin k),
        ((Equiv.Perm.sign p.1 : ℤ) : ℂ) * ((Equiv.Perm.sign p.2 : ℤ) : ℂ) *
          ∏ a, ∮ t in C(τ, localRadius τ nn R₀), t ^ ((p.1 a : ℕ) + (p.2 a : ℕ)) * f t)
      = (-(τ / nn)) ^ k * ∑ p : Equiv.Perm (Fin k) × Equiv.Perm (Fin k),
          ((Equiv.Perm.sign p.1 : ℤ) : ℂ) * ((Equiv.Perm.sign p.2 : ℤ) : ℂ) *
            ∏ a, ∮ z in C((0 : ℂ), R₀),
              (τ * (1 - z / nn)) ^ ((p.1 a : ℕ) + (p.2 a : ℕ)) * f (τ * (1 - z / nn)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    have hp : (∏ a, ∮ t in C(τ, localRadius τ nn R₀),
          t ^ ((p.1 a : ℕ) + (p.2 a : ℕ)) * f t)
        = (-(τ / nn)) ^ k * ∏ a, ∮ z in C((0 : ℂ), R₀),
            (τ * (1 - z / nn)) ^ ((p.1 a : ℕ) + (p.2 a : ℕ)) * f (τ * (1 - z / nn)) := by
      rw [Finset.prod_congr rfl fun a (_ : a ∈ Finset.univ) => hone _,
        Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [hp]
    ring
  have hcong : circleIntegralPow k R₀
        (fun z => vandermondeProd (fun a => τ * (1 - z a / nn)) ^ 2 *
          ∏ a, f (τ * (1 - z a / nn)))
      = (τ / nn) ^ (k * (k - 1)) * circleIntegralPow k R₀
          (fun z => vandermondeProd z ^ 2 * ∏ a, f (τ * (1 - z a / nn))) := by
    rw [← circleIntegralPow_const_mul]
    refine circleIntegralPow_congr fun z _ => ?_
    rw [vandermondeProd_local_sq τ nn z]
    ring
  rw [hsum, ← circleIntegralPow_vandermondeSq_comp_prod hR₀ hg hf, hcong]
  ring

/-! ## From an integrand bound to an integral bound -/

/-- The Andréief integrand of `eq:appNF-Jk` with the exponential distributed over the
variables: `e^{∑z_a}Δ(z)²∏H/P = Δ(z)²∏_a(e^{z_a}H(z_a)/P(z_a))`. -/
theorem profileIntegrand_eq_vandermondeSq_prod {H P : ℂ[X]} {k : ℕ} (z : Fin k → ℂ) :
    profileIntegrand H P k z
      = vandermondeProd z ^ 2 * ∏ a, (Complex.exp (z a) * H.eval (z a) / P.eval (z a)) := by
  rw [profileIntegrand, Complex.exp_sum]
  have hsplit : ∏ a, (Complex.exp (z a) * H.eval (z a) / P.eval (z a))
      = (∏ a, Complex.exp (z a)) * ∏ a, H.eval (z a) / P.eval (z a) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun a _ => by rw [mul_div_assoc]
  rw [hsplit]
  ring

/-- The `k`-fold integral of the limit integrand is `k!(2πi)^k𝒥_k`, with the constant `W`
of the scaling pulled out as `W^k`. -/
theorem circleIntegralPow_limit_eq {H P : ℂ[X]} {k : ℕ} {ρ : ℝ} (W : ℂ) :
    circleIntegralPow k ρ (fun z => vandermondeProd z ^ 2 *
        ∏ a, (W * (Complex.exp (z a) * H.eval (z a) / P.eval (z a))))
      = W ^ k * ((Nat.factorial k : ℂ) * (2 * π * I) ^ k * Jk H P k ρ) := by
  have hfac : ((Nat.factorial k : ℂ)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hpi : ((2 * π * I : ℂ)) ^ k ≠ 0 := by
    refine pow_ne_zero _ ?_
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hpull : ∀ z : Fin k → ℂ, vandermondeProd z ^ 2 *
        ∏ a, (W * (Complex.exp (z a) * H.eval (z a) / P.eval (z a)))
      = W ^ k * profileIntegrand H P k z := by
    intro z
    rw [profileIntegrand_eq_vandermondeSq_prod, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin]
    ring
  rw [circleIntegralPow_congr (fun z _ => hpull z), circleIntegralPow_const_mul, Jk]
  field_simp

/-- **An additive error survives the `k`-fold Andréief integral.**  If the one-variable factor
`f₁` is within `ε` of `f₂` on the contour and `‖f₂‖ ≤ B` there, the two `k`-fold integrals of
`Δ(z)²∏_af_i(z_a)` differ by at most `(2π|ρ|)^k(2ρ)^{k(k-1)}k(B+ε)^{k-1}ε`.  Additive, never
multiplicative: nothing is divided by the limit, which is what keeps
`prop:app-Newton-expansion` valid at zeros of `𝒥_k`. -/
theorem norm_circleIntegralPow_vandermondeSq_sub_le {k : ℕ} {ρ B ε : ℝ} (hρ : 0 < ρ)
    {f₁ f₂ : ℂ → ℂ} (hB : 0 ≤ B) (hε : 0 ≤ ε)
    (hf₁ : ContinuousOn f₁ (sphere (0 : ℂ) ρ)) (hf₂ : ContinuousOn f₂ (sphere (0 : ℂ) ρ))
    (h₂ : ∀ z ∈ sphere (0 : ℂ) ρ, ‖f₂ z‖ ≤ B)
    (hd : ∀ z ∈ sphere (0 : ℂ) ρ, ‖f₁ z - f₂ z‖ ≤ ε) :
    ‖circleIntegralPow k ρ (fun z => vandermondeProd z ^ 2 * ∏ a, f₁ (z a))
        - circleIntegralPow k ρ (fun z => vandermondeProd z ^ 2 * ∏ a, f₂ (z a))‖
      ≤ ((2 * π) ^ k * |ρ| ^ k)
          * ((2 * ρ) ^ (k * (k - 1)) * ((k : ℝ) * (B + ε) ^ (k - 1) * ε)) := by
  classical
  have hmapsTo : ∀ a : Fin k, Set.MapsTo (fun t : Fin k → ℂ => t a) (polyCircle k ρ)
      (sphere (0 : ℂ) ρ) := by
    intro a t ht
    rw [mem_sphere_zero_iff_norm, mem_polyCircle.mp ht a, abs_of_pos hρ]
  have hint : ∀ f : ℂ → ℂ, ContinuousOn f (sphere (0 : ℂ) ρ) →
      CircleIntegrablePow k ρ (fun z => vandermondeProd z ^ 2 * ∏ a, f (z a)) := by
    intro f hf
    refine CircleIntegrablePow.of_continuousOn ((continuous_vandermondeProd.continuousOn.pow 2).mul
      (continuousOn_finsetProd _ fun a _ => ?_))
    exact hf.comp (continuous_apply a).continuousOn (hmapsTo a)
  rw [← circleIntegralPow_sub (hint f₁ hf₁) (hint f₂ hf₂)]
  refine norm_circleIntegralPow_le (M := (2 * ρ) ^ (k * (k - 1)) *
    ((k : ℝ) * (B + ε) ^ (k - 1) * ε)) fun t ht => ?_
  have hmem : ∀ a, t a ∈ sphere (0 : ℂ) ρ := fun a => hmapsTo a ht
  have hnormt : ∀ a, ‖t a‖ ≤ ρ := by
    intro a
    rw [mem_polyCircle.mp ht a, abs_of_pos hρ]
  have hV : ‖vandermondeProd t ^ 2‖ ≤ (2 * ρ) ^ (k * (k - 1)) := by
    rw [norm_pow]
    have h := norm_vandermondeProd_le hnormt
    have hnn : (0 : ℝ) ≤ ‖vandermondeProd t‖ := norm_nonneg _
    calc ‖vandermondeProd t‖ ^ 2 ≤ ((2 * ρ) ^ (k * (k - 1) / 2)) ^ 2 := by
          gcongr
      _ = (2 * ρ) ^ (k * (k - 1) / 2 * 2) := by rw [← pow_mul]
      _ = (2 * ρ) ^ (k * (k - 1)) := by
          congr 1
          obtain ⟨m, hm⟩ : Even (k * (k - 1)) := Nat.even_mul_pred_self k
          omega
  have hP : ‖(∏ a, f₁ (t a)) - ∏ a, f₂ (t a)‖ ≤ (k : ℝ) * (B + ε) ^ (k - 1) * ε :=
    norm_prod_sub_prod_le hB hε k _ _ (fun a => hd _ (hmem a)) (fun a => h₂ _ (hmem a))
  have hfac : vandermondeProd t ^ 2 * (∏ a, f₁ (t a)) - vandermondeProd t ^ 2 * ∏ a, f₂ (t a)
      = vandermondeProd t ^ 2 * ((∏ a, f₁ (t a)) - ∏ a, f₂ (t a)) := by ring
  rw [hfac, norm_mul]
  exact mul_le_mul hV hP (norm_nonneg _) (by positivity)

/-! ## The all-local term against the profile -/

/-- The all-local term of `lem:appNF-outer`, before the deformation sign is applied: the
permutation sum of products of one-variable integrals over the local contour `C_n`. -/
noncomputable def localSum (k : ℕ) (τ nn : ℂ) (R₀ : ℝ) (Floc : ℂ → ℂ) : ℂ :=
  ∑ p : Equiv.Perm (Fin k) × Equiv.Perm (Fin k),
    ((Equiv.Perm.sign p.1 : ℤ) : ℂ) * ((Equiv.Perm.sign p.2 : ℤ) : ℂ) *
      ∏ a, ∮ t in C(τ, localRadius τ nn R₀), t ^ ((p.1 a : ℕ) + (p.2 a : ℕ)) * Floc t

/-- **`prop:app-Newton-expansion`, the local term against the profile.**  The all-local term is
the scaling factor times `W^k k!(2πi)^k𝒥_k`, up to an additive error controlled by the uniform
accuracy `ε` of `eq:appNF-F-expand` on the contour. -/
theorem norm_localSum_sub_Jk_le {k : ℕ} {R₀ : ℝ} (hR₀ : 0 < R₀) (τ nn W : ℂ)
    {H P : ℂ[X]} (hP : RootsInside P R₀) {Floc : ℂ → ℂ} {B ε : ℝ} (hB : 0 ≤ B) (hε : 0 ≤ ε)
    (hcont : ContinuousOn (fun z : ℂ => Floc (τ * (1 - z / nn))) (sphere (0 : ℂ) R₀))
    (hbound : ∀ z ∈ sphere (0 : ℂ) R₀, ‖W * (Complex.exp z * H.eval z / P.eval z)‖ ≤ B)
    (hdiff : ∀ z ∈ sphere (0 : ℂ) R₀,
      ‖Floc (τ * (1 - z / nn)) - W * (Complex.exp z * H.eval z / P.eval z)‖ ≤ ε) :
    ‖localSum k τ nn R₀ Floc
        - (-(τ / nn)) ^ k * (τ / nn) ^ (k * (k - 1))
            * (W ^ k * ((Nat.factorial k : ℂ) * (2 * π * I) ^ k * Jk H P k R₀))‖
      ≤ ‖(-(τ / nn)) ^ k * (τ / nn) ^ (k * (k - 1))‖
          * (((2 * π) ^ k * |R₀| ^ k)
              * ((2 * R₀) ^ (k * (k - 1)) * ((k : ℝ) * (B + ε) ^ (k - 1) * ε))) := by
  have h1 : localSum k τ nn R₀ Floc
      = (-(τ / nn)) ^ k * (τ / nn) ^ (k * (k - 1)) *
          circleIntegralPow k R₀
            (fun z => vandermondeProd z ^ 2 * ∏ a, Floc (τ * (1 - z a / nn))) :=
    local_prod_eq hR₀ τ nn Floc hcont
  have h2 : W ^ k * ((Nat.factorial k : ℂ) * (2 * π * I) ^ k * Jk H P k R₀)
      = circleIntegralPow k R₀ (fun z => vandermondeProd z ^ 2 *
          ∏ a, (W * (Complex.exp (z a) * H.eval (z a) / P.eval (z a)))) :=
    (circleIntegralPow_limit_eq (H := H) (P := P) W).symm
  rw [h1, h2, ← mul_sub, norm_mul]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  have hlim : ContinuousOn (fun z : ℂ => W * (Complex.exp z * H.eval z / P.eval z))
      (sphere (0 : ℂ) R₀) := by
    refine continuousOn_const.mul (ContinuousOn.div ?_ ?_ ?_)
    · exact Complex.continuous_exp.continuousOn.mul (Polynomial.continuous H).continuousOn
    · exact (Polynomial.continuous P).continuousOn
    · intro z hz
      exact eval_ne_zero_of_rootsInside hP (by rw [mem_sphere_zero_iff_norm] at hz; exact hz)
  exact norm_circleIntegralPow_vandermondeSq_sub_le
    (f₁ := fun z : ℂ => Floc (τ * (1 - z / nn)))
    (f₂ := fun z : ℂ => W * (Complex.exp z * H.eval z / P.eval z))
    hR₀ hB hε hcont hlim hbound hdiff

/-! ## The power bookkeeping -/

/-- The two signs of `prop:app-Newton-expansion` cancel, and the powers collapse:
`(-1)^k(-(τ/n))^k(τ/n)^{k(k-1)}(τ^{-n-k}n^d)^k = τ^{-kn}n^{k d - k^2}`.  The first `(-1)^k` is
the deformation's `-C_n`, the second is `dt = -(τ/n)dz`. -/
theorem scaling_constant_eq {τ nn : ℂ} (hτ : τ ≠ 0) (hnn : nn ≠ 0) (k n : ℕ) (d : ℤ) :
    (-1 : ℂ) ^ k * ((-(τ / nn)) ^ k * (τ / nn) ^ (k * (k - 1))
        * (τ ^ (-(n : ℤ) - (k : ℤ)) * nn ^ d) ^ k)
      = τ ^ (-((k : ℤ) * n)) * nn ^ ((k : ℤ) * d - (k : ℤ) * (k : ℤ)) := by
  have hkk : k + k * (k - 1) = k * k := by
    cases k with
    | zero => rfl
    | succ m => simp only [Nat.succ_sub_one]; ring
  have hsign : (-1 : ℂ) ^ k * (-(τ / nn)) ^ k = (τ / nn) ^ k := by
    rw [← mul_pow]
    congr 1
    ring
  have hmerge : (τ / nn) ^ k * (τ / nn) ^ (k * (k - 1)) = (τ / nn) ^ (k * k) := by
    rw [← pow_add, hkk]
  calc (-1 : ℂ) ^ k * ((-(τ / nn)) ^ k * (τ / nn) ^ (k * (k - 1))
        * (τ ^ (-(n : ℤ) - (k : ℤ)) * nn ^ d) ^ k)
      = ((-1 : ℂ) ^ k * (-(τ / nn)) ^ k) * (τ / nn) ^ (k * (k - 1))
          * (τ ^ (-(n : ℤ) - (k : ℤ)) * nn ^ d) ^ k := by ring
    _ = (τ / nn) ^ (k * k) * (τ ^ (-(n : ℤ) - (k : ℤ)) * nn ^ d) ^ k := by
        rw [hsign, hmerge]
    _ = τ ^ (-((k : ℤ) * n)) * nn ^ ((k : ℤ) * d - (k : ℤ) * (k : ℤ)) := by
        have hτz : (τ / nn) ^ (k * k)
            = τ ^ ((k : ℤ) * (k : ℤ)) * (nn ^ ((k : ℤ) * (k : ℤ)))⁻¹ := by
          rw [div_pow, ← zpow_natCast τ (k * k), ← zpow_natCast nn (k * k), div_eq_mul_inv]
          push_cast
          ring_nf
        have hWz : (τ ^ (-(n : ℤ) - (k : ℤ)) * nn ^ d) ^ k
            = τ ^ ((-(n : ℤ) - (k : ℤ)) * (k : ℤ)) * nn ^ (d * (k : ℤ)) := by
          rw [mul_pow, ← zpow_natCast (τ ^ (-(n : ℤ) - (k : ℤ))) k, ← zpow_natCast (nn ^ d) k,
            ← zpow_mul, ← zpow_mul]
        rw [hτz, hWz, ← zpow_neg]
        rw [show τ ^ ((k : ℤ) * (k : ℤ)) * nn ^ (-((k : ℤ) * (k : ℤ)))
              * (τ ^ ((-(n : ℤ) - (k : ℤ)) * (k : ℤ)) * nn ^ (d * (k : ℤ)))
            = (τ ^ ((k : ℤ) * (k : ℤ)) * τ ^ ((-(n : ℤ) - (k : ℤ)) * (k : ℤ)))
              * (nn ^ (-((k : ℤ) * (k : ℤ))) * nn ^ (d * (k : ℤ))) from by ring,
          ← zpow_add₀ hτ, ← zpow_add₀ hnn]
        congr 1
        · congr 1
          ring
        · congr 1
          ring

/-! ## `eq:appNF-exterior-asymptotic` -/

/-- The nonlocal remainder of `lem:appNF-outer`: everything in the `2^k` expansion of
`Dnk_split` except the all-local term `S = ∅`. -/
noncomputable def nonlocalRemainder (k : ℕ) (A B : ℕ → ℂ) : ℂ :=
  ∑ p : Equiv.Perm (Fin k) × Equiv.Perm (Fin k),
    ((Equiv.Perm.sign p.1 : ℤ) : ℂ) * ((Equiv.Perm.sign p.2 : ℤ) : ℂ) *
      ((∑ S ∈ (Finset.univ : Finset (Fin k)).powerset,
          (-1 : ℂ) ^ (Finset.univ \ S).card *
            ((∏ a ∈ S, A ((p.1 a : ℕ) + (p.2 a : ℕ))) *
              ∏ a ∈ Finset.univ \ S, B ((p.1 a : ℕ) + (p.2 a : ℕ))))
        - (-1 : ℂ) ^ k * ∏ a, B ((p.1 a : ℕ) + (p.2 a : ℕ)))

/-- **The nonlocal remainder is exponentially small.**  `lem:appNF-outer` bounds each subset
term by `Y^kq^{n|S|}`, so `norm_sum_powerset_sub_empty_le` collapses the `2^k - 1` nonlocal ones
to `(2^k-1)Y^kq^n` per permutation pair, and there are `(k!)^2` of them. -/
theorem norm_nonlocalRemainder_le {k n : ℕ} {A B : ℕ → ℂ} {X Y q : ℝ}
    (hY : 0 ≤ Y) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hA : ∀ m, ‖A m‖ ≤ X) (hB : ∀ m, ‖B m‖ ≤ Y) (hXY : X ≤ q ^ n * Y) :
    ‖nonlocalRemainder k A B‖
      ≤ (Nat.factorial k : ℝ) ^ 2 * ((2 ^ k - 1 : ℕ) * (Y ^ k * q ^ n)) := by
  classical
  have hterm : ∀ p : Equiv.Perm (Fin k) × Equiv.Perm (Fin k),
      ‖((Equiv.Perm.sign p.1 : ℤ) : ℂ) * ((Equiv.Perm.sign p.2 : ℤ) : ℂ) *
        ((∑ S ∈ (Finset.univ : Finset (Fin k)).powerset,
            (-1 : ℂ) ^ (Finset.univ \ S).card *
              ((∏ a ∈ S, A ((p.1 a : ℕ) + (p.2 a : ℕ))) *
                ∏ a ∈ Finset.univ \ S, B ((p.1 a : ℕ) + (p.2 a : ℕ))))
          - (-1 : ℂ) ^ k * ∏ a, B ((p.1 a : ℕ) + (p.2 a : ℕ)))‖
        ≤ (2 ^ k - 1 : ℕ) * (Y ^ k * q ^ n) := by
    intro p
    have hempty : (-1 : ℂ) ^ ((Finset.univ : Finset (Fin k)) \ ∅).card *
          ((∏ a ∈ (∅ : Finset (Fin k)), A ((p.1 a : ℕ) + (p.2 a : ℕ))) *
            ∏ a ∈ (Finset.univ : Finset (Fin k)) \ ∅, B ((p.1 a : ℕ) + (p.2 a : ℕ)))
        = (-1 : ℂ) ^ k * ∏ a, B ((p.1 a : ℕ) + (p.2 a : ℕ)) := by
      rw [Finset.sdiff_empty, Finset.prod_empty, one_mul, Finset.card_univ, Fintype.card_fin]
    have hbnd : ∀ S : Finset (Fin k), S.Nonempty →
        ‖(-1 : ℂ) ^ (Finset.univ \ S).card *
          ((∏ a ∈ S, A ((p.1 a : ℕ) + (p.2 a : ℕ))) *
            ∏ a ∈ Finset.univ \ S, B ((p.1 a : ℕ) + (p.2 a : ℕ)))‖
          ≤ Y ^ k * q ^ (n * S.card) := by
      intro S _
      rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
      exact norm_prod_outer_local_le hY hq0 (fun a => hA _) (fun a => hB _) hXY
    have hsign : ‖((Equiv.Perm.sign p.1 : ℤ) : ℂ) * ((Equiv.Perm.sign p.2 : ℤ) : ℂ)‖ = 1 := by
      rw [norm_mul]
      have hs : ∀ σ : Equiv.Perm (Fin k), ‖((Equiv.Perm.sign σ : ℤ) : ℂ)‖ = 1 := by
        intro σ
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> rw [h] <;> norm_num
      rw [hs, hs, one_mul]
    rw [norm_mul, hsign, one_mul, ← hempty]
    exact norm_sum_powerset_sub_empty_le hq0 hq1 (by positivity) hbnd
  calc ‖nonlocalRemainder k A B‖
      ≤ ∑ _p : Equiv.Perm (Fin k) × Equiv.Perm (Fin k), ((2 ^ k - 1 : ℕ) * (Y ^ k * q ^ n)) :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ => hterm p)
    _ = (Nat.factorial k : ℝ) ^ 2 * ((2 ^ k - 1 : ℕ) * (Y ^ k * q ^ n)) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        simp [Fintype.card_perm, sq]

/-- **`lem:appNF-outer` with the local contour named.**  `Dnk_split` with the local integrals
taken over the circle `C_n` about `τ`: the staircase determinant is the all-local term, carrying
the deformation sign `(-1)^k`, plus the nonlocal remainder. -/
theorem Dnk_eq_localSum_add {k : ℕ} {ρ R₀ : ℝ} {Floc : ℂ → ℂ} (n : ℤ) (hρ : 0 < ρ) {τ nn : ℂ}
    (hF : ContinuousOn Floc (sphere (0 : ℂ) ρ)) {c : ℤ → ℂ}
    (hc : ∀ m : ℤ, c m = (2 * Real.pi * Complex.I)⁻¹ * ∮ t in C((0 : ℂ), ρ),
      Floc t * t ^ (-m - 1)) {A : ℕ → ℂ} {G : ℂ → ℂ}
    (hdef : ∀ m : ℕ, (∮ z in C((0 : ℂ), ρ), z ^ m * (Floc z * z ^ (-n - (k : ℤ))))
      = A m - ∮ t in C(τ, localRadius τ nn R₀), t ^ m * G t) :
    Dnk c n k
      = sigmaSign k / ((Nat.factorial k : ℂ) * (2 * Real.pi * Complex.I) ^ k) *
          ((-1 : ℂ) ^ k * localSum k τ nn R₀ G
            + nonlocalRemainder k A
                (fun m => ∮ t in C(τ, localRadius τ nn R₀), t ^ m * G t)) := by
  classical
  rw [Dnk_split n hρ hF hc hdef, localSum, nonlocalRemainder]
  congr 1
  conv_rhs => rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun p _ => by ring

/-- **`eq:appNF-exterior-asymptotic`.**  With the deformation of `lem:appNF-outer` supplying the
local contour, the uniform expansion `eq:appNF-F-expand` supplying the accuracy `ε` on that
contour, and `lem:appNF-outer` bounding the nonlocal remainder by `N`, the staircase determinant
is `σ_kτ^{-kn}n^{k(r-ν-k)}𝒥_k` up to an additive error.

The two signs have canceled — the `(-1)^k` of `-C_n` against the `(-1)^k` of `dt = -(τ/n)dz` —
and `scaling_constant_eq` has collapsed the powers.  The error is additive throughout, which is
what `rem:appNF-additive` asks: no step divides by `𝒥_k`, so the estimate survives at its
zeros. -/
theorem appNF_exterior_asymptotic {k : ℕ} {R₀ : ℝ} (hR₀ : 0 < R₀) {τ nn : ℂ}
    (hτ : τ ≠ 0) (hnn : nn ≠ 0) (nexp : ℕ) (d : ℤ)
    {H P : ℂ[X]} (hP : RootsInside P R₀) {G : ℂ → ℂ} {Dn Rem : ℂ} {B ε N : ℝ}
    (hB : 0 ≤ B) (hε : 0 ≤ ε)
    (hsplit : Dn = (-1 : ℂ) ^ k * localSum k τ nn R₀ G + Rem)
    (hRem : ‖Rem‖ ≤ N)
    (hcont : ContinuousOn (fun z : ℂ => G (τ * (1 - z / nn))) (sphere (0 : ℂ) R₀))
    (hbound : ∀ z ∈ sphere (0 : ℂ) R₀,
      ‖τ ^ (-(nexp : ℤ) - (k : ℤ)) * nn ^ d * (Complex.exp z * H.eval z / P.eval z)‖ ≤ B)
    (hdiff : ∀ z ∈ sphere (0 : ℂ) R₀,
      ‖G (τ * (1 - z / nn))
        - τ ^ (-(nexp : ℤ) - (k : ℤ)) * nn ^ d * (Complex.exp z * H.eval z / P.eval z)‖ ≤ ε) :
    ‖Dn - τ ^ (-((k : ℤ) * nexp)) * nn ^ ((k : ℤ) * d - (k : ℤ) * (k : ℤ))
          * ((Nat.factorial k : ℂ) * (2 * Real.pi * Complex.I) ^ k * Jk H P k R₀)‖
      ≤ ‖(-(τ / nn)) ^ k * (τ / nn) ^ (k * (k - 1))‖
          * (((2 * Real.pi) ^ k * |R₀| ^ k)
              * ((2 * R₀) ^ (k * (k - 1)) * ((k : ℝ) * (B + ε) ^ (k - 1) * ε))) + N := by
  set W : ℂ := τ ^ (-(nexp : ℤ) - (k : ℤ)) * nn ^ d with hW
  have hlocal := norm_localSum_sub_Jk_le (k := k) hR₀ τ nn W hP hB hε hcont hbound hdiff
  have hconst : (-1 : ℂ) ^ k * ((-(τ / nn)) ^ k * (τ / nn) ^ (k * (k - 1)) * W ^ k)
      = τ ^ (-((k : ℤ) * nexp)) * nn ^ ((k : ℤ) * d - (k : ℤ) * (k : ℤ)) :=
    scaling_constant_eq hτ hnn k nexp d
  have hmain : Dn - τ ^ (-((k : ℤ) * nexp)) * nn ^ ((k : ℤ) * d - (k : ℤ) * (k : ℤ))
        * ((Nat.factorial k : ℂ) * (2 * Real.pi * Complex.I) ^ k * Jk H P k R₀)
      = (-1 : ℂ) ^ k * (localSum k τ nn R₀ G
          - (-(τ / nn)) ^ k * (τ / nn) ^ (k * (k - 1))
              * (W ^ k * ((Nat.factorial k : ℂ) * (2 * Real.pi * Complex.I) ^ k
                  * Jk H P k R₀))) + Rem := by
    rw [hsplit, ← hconst]
    ring
  rw [hmain]
  refine (norm_add_le _ _).trans ?_
  refine add_le_add ?_ hRem
  rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  exact hlocal

end NewtonBoundary
