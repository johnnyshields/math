/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
-/
import Mathlib

/-!
# `cor:exterior-potential`, the moment-transform step

The proof of §8 `cor:exterior-potential` of `../shields-2026-exterior-sinc-hierarchies.tex` opens:
"By `eq:staircase-moment-transform`, `M_{f,r}(w) = 1 + ∑_{ℓ≥1} m_ℓ^{(r)}w^ℓ` satisfies
`(M_{f,r}(w) - 1)/w = \frac{d}{dw}\log(\mathfrak X_k(w)/(a_kw))`."

That step is proved here, in the form that needs no branch of the logarithm: `logDeriv` is the
logarithmic derivative as a function, so the identity is

  `logDeriv (fun w => X w / (a·w)) = (M - 1)/w`,   with `M w = w · logDeriv X w`,

and it is one application of `logDeriv_div` — the transform's own definition on the left, the
linear factor's `1/w` on the right.  The series reading follows: dividing the moment expansion by
`w` shifts it down one index, which is the expansion `∑_{ℓ≥1} m_ℓ w^{ℓ-1}` the corollary
integrates term by term.

What is **not** proved here is the corollary's second half — that the limiting measure is the
Riesz measure of the exterior potential, `μ = (2π)^{-1}Δ𝒰`.  That is a statement about the
distributional Laplacian of a locally integrable function, and the substrate for it is not
assembled in this development.

## Main results

* `logDeriv_div_linear` — **the moment-transform step**, without a logarithm.
* `hasSum_moment_quotient` — dividing the moment expansion by `w` shifts the index.

Sorry-free.
-/

open Filter Topology

namespace ExtSinc

/-- **The moment-transform step of `cor:exterior-potential`.**  With `M w = w·X'(w)/X(w)` the
transform, `(M w - 1)/w` is the logarithmic derivative of `X(w)/(a w)`.  Stated through
`logDeriv`, so no branch of the logarithm is chosen and the identity holds wherever `X` is
differentiable and nonzero. -/
theorem logDeriv_div_linear {X : ℂ → ℂ} {a w : ℂ} (ha : a ≠ 0) (hw : w ≠ 0)
    (hX : DifferentiableAt ℂ X w) (hXw : X w ≠ 0) :
    logDeriv (fun z => X z / (a * z)) w = (w * logDeriv X w - 1) / w := by
  have hlin : logDeriv (fun z : ℂ => a * z) w = 1 / w := by
    rw [logDeriv_const_mul w a ha]
    simp
  rw [logDeriv_fun_div w hXw (mul_ne_zero ha hw) hX
      ((differentiableAt_const a).mul differentiableAt_id), hlin, logDeriv_apply]
  field_simp

/-- Dividing the moment expansion by `w` shifts the index: if `M w - 1 = ∑_{ℓ≥1} m_ℓ w^ℓ` then
`(M w - 1)/w = ∑_{ℓ≥1} m_ℓ w^{ℓ-1}`, which is the series `cor:exterior-potential` integrates term
by term. -/
theorem hasSum_moment_quotient {m : ℕ → ℂ} {w S : ℂ} (hw : w ≠ 0)
    (h : HasSum (fun ℓ : ℕ => m (ℓ + 1) * w ^ (ℓ + 1)) S) :
    HasSum (fun ℓ : ℕ => m (ℓ + 1) * w ^ ℓ) (S / w) := by
  have := h.div_const w
  refine this.congr_fun fun ℓ => ?_
  rw [pow_succ]
  field_simp

/-- The term-by-term antiderivative the corollary writes: `m_ℓ w^{ℓ-1}` integrates to
`m_ℓ w^ℓ/ℓ`, which is the `ℓ`-th term of `log(X_k(w)/(a_kw))`. -/
theorem hasDerivAt_moment_term (m : ℂ) (ℓ : ℕ) (hℓ : ℓ ≠ 0) (w : ℂ) :
    HasDerivAt (fun z : ℂ => m / (ℓ : ℂ) * z ^ ℓ) (m * w ^ (ℓ - 1)) w := by
  have hℓ0 : ((ℓ : ℂ)) ≠ 0 := Nat.cast_ne_zero.mpr hℓ
  have := ((hasDerivAt_pow ℓ w).const_mul (m / (ℓ : ℂ)))
  refine this.congr_deriv ?_
  field_simp

/-! ### Axiom footprint -/

/--
info: 'ExtSinc.logDeriv_div_linear' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms logDeriv_div_linear

/--
info: 'ExtSinc.hasSum_moment_quotient' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms hasSum_moment_quotient

/--
info: 'ExtSinc.hasDerivAt_moment_term' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms hasDerivAt_moment_term

end ExtSinc
