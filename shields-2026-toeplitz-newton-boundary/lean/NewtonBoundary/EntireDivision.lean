/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johnny Shields
-/
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Calculus.DSlope

/-!
# Dividing one entire function by another with simple zeros

Formalizes the reduction step of `eq:Phi-product` in
`shields-2026-toeplitz-newton-boundary.tex`, `thm:ML-spectrum`: Hadamard's genus-zero
factorization asserts `Φ_m = Φ_m(0)·∏(1 - λ/w_j)`, and the first half of any proof of it is that
the *quotient* of the two sides is entire.  That half is proved here, in general.

If `P` is entire with **simple** zeros, and every zero of `P` is a zero of `f`, then `f/P`
extends to an entire function: `entireQuot f P` is that extension, `differentiable_entireQuot`
is its entirety, and `entireQuot_mul` is `f = (f/P)·P` — an identity at every point of `ℂ`,
the zeros included.

The construction is by `dslope` rather than by Riemann's removable-singularity theorem: at a zero
`z₀` of `P` the two factorizations `f z = (z - z₀)·dslope f z₀ z` and
`P z = (z - z₀)·dslope P z₀ z` are *global* — `sub_smul_dslope_of_zero` — and their quotient is
already the value the extension must take, because `dslope P z₀ z₀ = P'(z₀) ≠ 0` is exactly
simplicity.  `Complex.differentiableOn_dslope` supplies the entirety of the two divided
differences, and the extension is analytic at `z₀` because it *equals* `dslope f z₀ / dslope P z₀`
on a whole neighborhood, `z₀` included, with no punctured-neighborhood argument.

**What this leaves.**  With the quotient `g := entireQuot f P` in hand, Hadamard's theorem is the
single statement that `g` is *constant*.  That needs a lower bound for `|P|` — the minimum-modulus
theorem, i.e. Cartan's lemma on covering the small-modulus set by discs of controlled total
radius — or the Poisson–Jensen representation of `f'/f`.  Measured at Mathlib `8e45b05`: Jensen's
formula is present (`Mathlib/Analysis/Complex/JensenFormula.lean`, with
`AnalyticOnNhd.sum_divisor_le`) and so is Borel–Carathéodory
(`Mathlib/Analysis/Complex/BorelCaratheodory.lean`), but **there is no minimum-modulus theorem, no
Cartan lemma, and no Poisson–Jensen formula**, and no open PR for any of them.  That single
missing primitive is what `thm:ML-spectrum` still cites Hadamard for.

Sorry-free.
-/

open Complex Metric Filter Topology

namespace NewtonBoundary

/-- The entire extension of `f/P`, when `P` has simple zeros contained in those of `f`.  At a
zero of `P` the value is the l'Hôpital limit `f'(z₀)/P'(z₀)`. -/
noncomputable def entireQuot (f P : ℂ → ℂ) (z : ℂ) : ℂ :=
  if P z = 0 then deriv f z / deriv P z else f z / P z

/-- Off the zeros of `P` the extension is the quotient. -/
theorem entireQuot_of_ne {f P : ℂ → ℂ} {z : ℂ} (hz : P z ≠ 0) :
    entireQuot f P z = f z / P z := ite_eq_right hz

/-- At a zero of `P` the extension is the ratio of derivatives. -/
theorem entireQuot_of_eq {f P : ℂ → ℂ} {z : ℂ} (hz : P z = 0) :
    entireQuot f P z = deriv f z / deriv P z := ite_eq_left hz

/-- Near a zero of `P` the extension **is** the ratio of the two divided differences — at the
zero as well as around it, which is what makes it analytic there. -/
theorem entireQuot_eventuallyEq_dslope {f P : ℂ → ℂ} {z₀ : ℂ}
    (_hf : Differentiable ℂ f) (hP : Differentiable ℂ P)
    (hPz : P z₀ = 0) (hfz : f z₀ = 0) (hsimple : deriv P z₀ ≠ 0) :
    entireQuot f P =ᶠ[𝓝 z₀] fun z => dslope f z₀ z / dslope P z₀ z := by
  have hp0 : dslope P z₀ z₀ ≠ 0 := by rwa [dslope_same]
  have hpc : ContinuousAt (dslope P z₀) z₀ := continuousAt_dslope_same.mpr (hP z₀)
  filter_upwards [hpc.eventually_ne hp0] with z hz
  rcases eq_or_ne z z₀ with rfl | hzz
  · rw [entireQuot_of_eq hPz, dslope_same, dslope_same]
  · have hPfac : P z = (z - z₀) * dslope P z₀ z := by
      have := sub_smul_dslope_of_zero hPz z
      simpa [smul_eq_mul] using this.symm
    have hffac : f z = (z - z₀) * dslope f z₀ z := by
      have := sub_smul_dslope_of_zero hfz z
      simpa [smul_eq_mul] using this.symm
    have hsub : z - z₀ ≠ 0 := sub_ne_zero.mpr hzz
    have hPne : P z ≠ 0 := by rw [hPfac]; exact mul_ne_zero hsub hz
    rw [entireQuot_of_ne hPne, hPfac, hffac, mul_div_mul_left _ _ hsub]

/-- **The quotient is entire.**  `P` entire with simple zeros, all of them zeros of `f`, makes
`f/P` extend across them. -/
theorem differentiable_entireQuot {f P : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hP : Differentiable ℂ P) (hzero : ∀ z, P z = 0 → f z = 0)
    (hsimple : ∀ z, P z = 0 → deriv P z ≠ 0) :
    Differentiable ℂ (entireQuot f P) := by
  intro z₀
  rcases eq_or_ne (P z₀) 0 with hPz | hPz
  · have hds : ∀ g : ℂ → ℂ, Differentiable ℂ g → Differentiable ℂ (dslope g z₀) := by
      intro g hg
      rw [← differentiableOn_univ]
      exact (Complex.differentiableOn_dslope (by simp)).mpr hg.differentiableOn
    have hp0 : dslope P z₀ z₀ ≠ 0 := by rw [dslope_same]; exact hsimple z₀ hPz
    refine DifferentiableAt.congr_of_eventuallyEq ?_
      (entireQuot_eventuallyEq_dslope hf hP hPz (hzero z₀ hPz) (hsimple z₀ hPz))
    exact ((hds f hf) z₀).div ((hds P hP) z₀) hp0
  · have hne : ∀ᶠ z in 𝓝 z₀, P z ≠ 0 := (hP z₀).continuousAt.eventually_ne hPz
    refine DifferentiableAt.congr_of_eventuallyEq ((hf z₀).div (hP z₀) hPz) ?_
    filter_upwards [hne] with z hz using entireQuot_of_ne hz

/-- **The factorization.**  `f = (f/P)·P` at every point of `ℂ`, the zeros of `P` included. -/
theorem entireQuot_mul {f P : ℂ → ℂ} (hzero : ∀ z, P z = 0 → f z = 0) (z : ℂ) :
    entireQuot f P z * P z = f z := by
  rcases eq_or_ne (P z) 0 with hPz | hPz
  · rw [hPz, mul_zero, (hzero z hPz).symm]
  · rw [entireQuot_of_ne hPz, div_mul_cancel₀ _ hPz]

/-- **Hadamard's factorization, reduced to one statement.**  Under the hypotheses above, `f` is
the product of `P` with an entire function, and that function is `f(0)/P(0)` exactly when it is
constant.  So the whole of Hadamard's genus-zero theorem is the constancy of `entireQuot f P`. -/
theorem eq_const_mul_of_entireQuot_const {f P : ℂ → ℂ} (hzero : ∀ z, P z = 0 → f z = 0)
    {c : ℂ} (hconst : ∀ z, entireQuot f P z = c) (z : ℂ) : f z = c * P z := by
  rw [← entireQuot_mul hzero z, hconst z, mul_comm]

end NewtonBoundary
