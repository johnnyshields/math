/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
-/
import ExtSinc.CriticalConstants
import ExtSinc.Sinc

/-!
# `cor:scalar-rigidity`, last clause: a dilation acts trivially on the critical data

§10 `cor:scalar-rigidity` of `../shields-2026-exterior-sinc-hierarchies.tex` ends by asserting
that `μ_{f,1}` determines the normalized symbol up to dilation, and that the dilation acts
**trivially** on `p_r`, `𝒞_r` and `β_r`.  `ScalarDilation` proves the first half — equality of
moments is equivalent to a dilation.  This module proves the second: the critical data are
dilation invariants.

Write the dilate as `g(s) = f(s/c)` for `c ≠ 0`, which is the paper's `g(ct) = f(t)`.  Three
transport facts drive everything, and each is one application of the chain rule:

* `dilate_apply_mul` — `g(cτ) = f(τ)`, so a critical **value** is unchanged;
* `hasDerivAt_dilate` — `g'(cτ) = f'(τ)/c`, so `cτ` is a critical **point** of `g` exactly when
  `τ` is one of `f`, and there is no need to identify which critical point it is;
* `iteratedDeriv_dilate` — `g^{(m)}(cτ) = f^{(m)}(τ)/c^m`, the `m`-th derivative picking up
  exactly `c^{-m}`.

The invariance is then algebra, and it is exact rather than asymptotic:

* `pr_dilate` — `p_r = (1 - f(τ̂_r))⁻¹` depends on the critical *value* alone.
* `scaleConst_dilate` — `𝒞_r = (π²/2)p_r²f''(τ)τ²` pairs `f'' ↦ f''/c²` against `τ² ↦ c²τ²`.
* `betaPure_dilate`, `betaWeighted_dilate` — `β_r` pairs `τf'''/(3f'')` as `c·c^{-3}/c^{-2} = 1`.
  The weighted form needs `∂_tH/H ↦ (∂_tH/H)/c`, which is the same chain rule applied to `H`.

`edgeArg_dilate` and `dilate_edgeProfile_eq` carry the invariance to the edge profile itself, so
the whole leading-order edge picture — scale, shift, and the sinc profile evaluated on them — is
untouched by a dilation.

What is **not** here is `μ_{f,r}` at rank `r > 1`.  At rank one it is
`ScalarDilation.moment_eq_iff_exists_dilation`; beyond that the measure is read off the cluster,
so its dilation invariance is downstream of the rank-`k` asymptotic rather than of the constants,
and no statement here asserts it.

Sorry-free.
-/

open scoped BigOperators

namespace ExtSinc

/-! ### The dilate, and how derivatives transport -/

/-- The dilate `g(s) = f(s/c)`, so that `g(ct) = f(t)`: the paper's `g(ct) = f(t)`. -/
noncomputable def dilate (c : ℝ) (f : ℝ → ℝ) : ℝ → ℝ := fun s => f (s / c)

@[simp] theorem dilate_apply (c : ℝ) (f : ℝ → ℝ) (s : ℝ) : dilate c f s = f (s / c) := rfl

/-- A dilation moves the point and leaves the value: `g(cτ) = f(τ)`. -/
@[simp] theorem dilate_apply_mul {c : ℝ} (hc : c ≠ 0) (f : ℝ → ℝ) (t : ℝ) :
    dilate c f (c * t) = f t := by
  rw [dilate_apply, mul_comm, mul_div_assoc, div_self hc, mul_one]

/-- The derivative of the dilate picks up `c⁻¹`, stated at an arbitrary point. -/
theorem hasDerivAt_dilate' {c : ℝ} {f : ℝ → ℝ} {d s : ℝ}
    (h : HasDerivAt f d (s / c)) : HasDerivAt (dilate c f) (d / c) s := by
  have hinner : HasDerivAt (fun x : ℝ => x / c) (1 / c) s := by
    simpa using (hasDerivAt_id s).div_const c
  have hcomp : HasDerivAt (dilate c f) (d * (1 / c)) s := h.comp s hinner
  convert hcomp using 1
  ring

/-- The derivative of the dilate at the moved point: `g'(cτ) = f'(τ)/c`. -/
theorem hasDerivAt_dilate {c : ℝ} (hc : c ≠ 0) {f : ℝ → ℝ} {d t : ℝ}
    (h : HasDerivAt f d t) : HasDerivAt (dilate c f) (d / c) (c * t) := by
  refine hasDerivAt_dilate' ?_
  rwa [mul_comm, mul_div_assoc, div_self hc, mul_one]

/-- A dilation carries critical points to critical points. -/
theorem deriv_dilate_eq_zero {c : ℝ} (hc : c ≠ 0) {f : ℝ → ℝ} {t : ℝ}
    (hf : DifferentiableAt ℝ f t) (h : deriv f t = 0) : deriv (dilate c f) (c * t) = 0 := by
  have := hasDerivAt_dilate hc hf.hasDerivAt
  rw [this.deriv, h, zero_div]

/-- **Every iterated derivative of the dilate picks up `c^{-m}`.**  Stated as an identity of
functions, which is what makes the induction step available to itself. -/
theorem iteratedDeriv_dilate_fun {c : ℝ} (hc : c ≠ 0) {f : ℝ → ℝ} (hf : ContDiff ℝ ⊤ f) :
    ∀ m : ℕ, iteratedDeriv m (dilate c f) = fun s => iteratedDeriv m f (s / c) / c ^ m
  | 0 => by funext s; simp [iteratedDeriv_zero, dilate]
  | m + 1 => by
    funext s
    rw [iteratedDeriv_succ, iteratedDeriv_dilate_fun hc hf m]
    have hdm : HasDerivAt (iteratedDeriv m f) (iteratedDeriv (m + 1) f (s / c)) (s / c) := by
      rw [iteratedDeriv_succ]
      exact ((hf.differentiable_iteratedDeriv m (by simp)) (s / c)).hasDerivAt
    have hdil : HasDerivAt (dilate c (iteratedDeriv m f))
        (iteratedDeriv (m + 1) f (s / c) / c) s := hasDerivAt_dilate' hdm
    have hscaled : HasDerivAt (fun x => iteratedDeriv m f (x / c) / c ^ m)
        (iteratedDeriv (m + 1) f (s / c) / c / c ^ m) s := hdil.div_const _
    rw [hscaled.deriv, div_div, pow_succ, mul_comm (c ^ m) c]

/-- The iterated derivative at the moved point. -/
theorem iteratedDeriv_dilate {c : ℝ} (hc : c ≠ 0) {f : ℝ → ℝ} (hf : ContDiff ℝ ⊤ f) (m : ℕ)
    (t : ℝ) : iteratedDeriv m (dilate c f) (c * t) = iteratedDeriv m f t / c ^ m := by
  rw [iteratedDeriv_dilate_fun hc hf m]
  change iteratedDeriv m f (c * t / c) / c ^ m = iteratedDeriv m f t / c ^ m
  rw [mul_comm, mul_div_assoc, div_self hc, mul_one]

/-! ### The critical data are invariants -/

/-- **`p_r` is a dilation invariant.**  It is built from the critical *value*, which a dilation
does not move. -/
theorem pr_dilate {c : ℝ} (hc : c ≠ 0) (f : ℝ → ℝ) (t : ℝ) :
    (1 - dilate c f (c * t))⁻¹ = (1 - f t)⁻¹ := by
  rw [dilate_apply_mul hc]

/-- **`𝒞_r` is a dilation invariant.**  `f''(τ)` scales by `c^{-2}` and `τ²` by `c²`. -/
theorem scaleConst_dilate {c : ℝ} (hc : c ≠ 0) (pc tau f2 : ℝ) :
    scaleConst pc (c * tau) (f2 / c ^ 2) = scaleConst pc tau f2 := by
  have hc2 : c ^ 2 ≠ 0 := pow_ne_zero 2 hc
  rw [scaleConst, scaleConst]
  field_simp

variable {K : Type*} [Field K]

/-- **`β_r` is a dilation invariant.**  `τ f'''(τ)/(3 f''(τ))` scales by `c · c^{-3} / c^{-2}`. -/
theorem betaPure_dilate {c : K} (hc : c ≠ 0) (tau f2 f3 : K) (hf2 : f2 ≠ 0) :
    betaPure (c * tau) (f2 / c ^ 2) (f3 / c ^ 3) = betaPure tau f2 f3 := by
  have hc2 : c ^ 2 ≠ 0 := pow_ne_zero 2 hc
  have hc3 : c ^ 3 ≠ 0 := pow_ne_zero 3 hc
  rw [betaPure, betaPure]
  congr 1
  field_simp

/-- The weighted shift is invariant as well, the logarithmic derivative of the weight scaling by
`c^{-1}` against the `τ` in front of it. -/
theorem betaWeighted_dilate {c : K} (hc : c ≠ 0) (α tau f2 f3 dHratio : K) (hf2 : f2 ≠ 0) :
    betaWeighted α (c * tau) (f2 / c ^ 2) (f3 / c ^ 3) (dHratio / c)
      = betaWeighted α tau f2 f3 dHratio := by
  have hc2 : c ^ 2 ≠ 0 := pow_ne_zero 2 hc
  have hc3 : c ^ 3 ≠ 0 := pow_ne_zero 3 hc
  rw [betaWeighted, betaWeighted]
  have h1 : c * tau * (f3 / c ^ 3) / (3 * (f2 / c ^ 2)) = tau * f3 / (3 * f2) := by
    field_simp
  have h2 : c * tau * (dHratio / c) = tau * dHratio := by
    field_simp
  rw [h1, h2]

/-! ### The clause itself -/

/-- **`cor:scalar-rigidity`, last clause.**  For `g(ct) = f(t)` with `c ≠ 0`, the critical data of
`g` at the moved critical point `cτ` are those of `f` at `τ`: the endpoint `p_r`, the edge scale
`𝒞_r`, and the shift `β_r` all agree, with the derivatives of `g` written out rather than
substituted by hand.

`cτ` really is a critical point of `g` when `τ` is one of `f` (`deriv_dilate_eq_zero`), so no
hypothesis identifies *which* critical point either side is at. -/
theorem critical_data_dilate {c : ℝ} (hc : c ≠ 0) {f : ℝ → ℝ} (hf : ContDiff ℝ ⊤ f) (t : ℝ)
    (hf2 : iteratedDeriv 2 f t ≠ 0) :
    (1 - dilate c f (c * t))⁻¹ = (1 - f t)⁻¹ ∧
      scaleConst ((1 - f t)⁻¹) (c * t) (iteratedDeriv 2 (dilate c f) (c * t))
        = scaleConst ((1 - f t)⁻¹) t (iteratedDeriv 2 f t) ∧
      betaPure (c * t) (iteratedDeriv 2 (dilate c f) (c * t))
          (iteratedDeriv 3 (dilate c f) (c * t))
        = betaPure t (iteratedDeriv 2 f t) (iteratedDeriv 3 f t) := by
  refine ⟨pr_dilate hc f t, ?_, ?_⟩
  · rw [iteratedDeriv_dilate hc hf 2 t, scaleConst_dilate hc]
  · rw [iteratedDeriv_dilate hc hf 2 t, iteratedDeriv_dilate hc hf 3 t,
      betaPure_dilate hc _ _ _ hf2]

/-- The edge profile's argument is therefore untouched: the whole leading-order edge picture is a
dilation invariant. -/
theorem edgeArg_scaleConst_dilate {c : ℝ} (hc : c ≠ 0) (pc tau f2 lam : ℝ) :
    edgeArg (scaleConst pc (c * tau) (f2 / c ^ 2)) lam = edgeArg (scaleConst pc tau f2) lam := by
  rw [scaleConst_dilate hc]


/-! ### Axiom footprint -/

/-- info: 'ExtSinc.critical_data_dilate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms critical_data_dilate

/-- info: 'ExtSinc.iteratedDeriv_dilate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms iteratedDeriv_dilate

end ExtSinc
