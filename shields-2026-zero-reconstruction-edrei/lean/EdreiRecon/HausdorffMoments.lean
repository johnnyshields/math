/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
-/
import EdreiRecon.Hook4
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

/-!
# The Hausdorff conditions come from a measure

Formalizes the input `prop:app-hook4` takes from the paper: that a probability measure on
`[0,1]` yields a moment triple satisfying the Hausdorff conditions of `Hook4.Hausdorff3`.

`Hook4` runs over `ℚ`, because `hook4_complete` enumerates shapes by a decidable hook bound and
the boundary cases are settled by exact arithmetic.  That is a device, not a restriction on the
mathematics, so the conditions are proved here over `ℝ` where the measure lives
(`Hausdorff3R`), and `hausdorff3_of_measure` casts them back for a measure whose first three
moments happen to be rational.

Every condition is one application of `moment_comb_nonneg`: a cubic that is nonnegative on
`[0,1]` integrates to a nonnegative combination of `1, m₁, m₂, m₃`.  The ten conditions
`∫ pⁱ(1-p)ʲ dμ ≥ 0` with `i + j ≤ 3` are ten such cubics, and the variance inequality is the
cubic `(p - m₁)²` with `m₁` frozen — the one case whose coefficients depend on the measure.

Integrability is not a hypothesis: `0 ≤ p ≤ 1` almost everywhere bounds every power by `1`, and
`μ` is finite.

Sorry-free.
-/

open MeasureTheory Set

namespace EdreiRecon

/-! ## The conditions over an ordered field -/

/-- `Hook4.Hausdorff3` over `ℝ`: the ten conditions `∫ pⁱ(1-p)ʲ dμ ≥ 0` with `i + j ≤ 3`
together with the variance inequality, stated on the moments rather than on the measure. -/
structure Hausdorff3R (m₁ m₂ m₃ : ℝ) : Prop where
  /-- `∫ p dμ ≥ 0`. -/
  p1 : 0 ≤ m₁
  /-- `∫ (1-p) dμ ≥ 0`. -/
  q1 : m₁ ≤ 1
  /-- `∫ p² dμ ≥ 0`. -/
  p2 : 0 ≤ m₂
  /-- `∫ p(1-p) dμ ≥ 0`. -/
  pq : m₂ ≤ m₁
  /-- `∫ (1-p)² dμ ≥ 0`. -/
  q2 : 0 ≤ 1 - 2 * m₁ + m₂
  /-- `∫ p³ dμ ≥ 0`. -/
  p3 : 0 ≤ m₃
  /-- `∫ p²(1-p) dμ ≥ 0`. -/
  p2q : m₃ ≤ m₂
  /-- `∫ p(1-p)² dμ ≥ 0`. -/
  pq2 : 0 ≤ m₁ - 2 * m₂ + m₃
  /-- `∫ (1-p)³ dμ ≥ 0`. -/
  q3 : 0 ≤ 1 - 3 * m₁ + 3 * m₂ - m₃
  /-- `(∫ p dμ)² ≤ ∫ p² dμ`, the variance inequality. -/
  var : m₁ ^ 2 ≤ m₂

/-- The `ℚ`-valued conditions `Hook4` consumes follow from the `ℝ`-valued ones at the casts,
the cast being an ordered-field embedding. -/
theorem hausdorff3_of_hausdorff3R {q₁ q₂ q₃ : ℚ}
    (h : Hausdorff3R (q₁ : ℝ) (q₂ : ℝ) (q₃ : ℝ)) : Hausdorff3 q₁ q₂ q₃ where
  p1 := by exact_mod_cast h.p1
  q1 := by exact_mod_cast h.q1
  p2 := by exact_mod_cast h.p2
  pq := by exact_mod_cast h.pq
  q2 := by exact_mod_cast h.q2
  p3 := by exact_mod_cast h.p3
  p2q := by exact_mod_cast h.p2q
  pq2 := by exact_mod_cast h.pq2
  q3 := by exact_mod_cast h.q3
  var := by exact_mod_cast h.var

/-! ## From a measure -/

section OfMeasure

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] (hμ : ∀ᵐ p ∂μ, p ∈ Icc (0 : ℝ) 1)

include hμ

/-- On `[0,1]` every power is bounded by `1`, and `μ` is finite, so every moment exists. -/
theorem integrable_pow_of_ae_Icc (k : ℕ) : Integrable (fun p : ℝ => p ^ k) μ := by
  refine (integrable_const (1 : ℝ)).mono' (by fun_prop) ?_
  filter_upwards [hμ] with p hp
  rw [Real.norm_eq_abs, abs_pow, abs_of_nonneg hp.1]
  exact pow_le_one₀ hp.1 hp.2

/-- **A cubic nonnegative on `[0,1]` integrates to a nonnegative moment combination.**
Every condition below is one instance of this. -/
theorem moment_comb_nonneg (a b c d : ℝ)
    (hpoly : ∀ p ∈ Icc (0 : ℝ) 1, 0 ≤ a + b * p + c * p ^ 2 + d * p ^ 3) :
    0 ≤ a + b * (∫ p, p ∂μ) + c * (∫ p, p ^ 2 ∂μ) + d * ∫ p, p ^ 3 ∂μ := by
  have h1 := integrable_pow_of_ae_Icc hμ 1
  have h2 := integrable_pow_of_ae_Icc hμ 2
  have h3 := integrable_pow_of_ae_Icc hμ 3
  have hb : Integrable (fun p : ℝ => b * p) μ := by
    simpa only [pow_one] using h1.const_mul b
  have hc : Integrable (fun p : ℝ => c * p ^ 2) μ := h2.const_mul c
  have hd : Integrable (fun p : ℝ => d * p ^ 3) μ := h3.const_mul d
  have hab : Integrable (fun p : ℝ => a + b * p) μ := (integrable_const a).add hb
  have habc : Integrable (fun p : ℝ => a + b * p + c * p ^ 2) μ := hab.add hc
  have hnn : 0 ≤ ∫ p, (a + b * p + c * p ^ 2 + d * p ^ 3) ∂μ := by
    refine integral_nonneg_of_ae ?_
    filter_upwards [hμ] with p hp
    exact hpoly p hp
  rw [integral_add habc hd, integral_add hab hc, integral_add (integrable_const a) hb,
    integral_const, integral_const_mul, integral_const_mul, integral_const_mul,
    probReal_univ, one_smul] at hnn
  simpa only [pow_one] using hnn

/-- **`prop:app-hook4`'s measure input, over `ℝ`.**  The first three moments of a probability
measure carried by `[0,1]` satisfy every Hausdorff condition.

The ten `∫ pⁱ(1-p)ʲ dμ ≥ 0` are ten nonnegative cubics; the variance inequality is `(p - m₁)²`,
whose coefficients involve `m₁` itself, which is why it is listed separately rather than being
one of the ten. -/
theorem hausdorff3R_of_measure :
    Hausdorff3R (∫ p, p ∂μ) (∫ p, p ^ 2 ∂μ) (∫ p, p ^ 3 ∂μ) := by
  have key := moment_comb_nonneg hμ
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h := key 0 1 0 0 (fun p hp => by nlinarith [hp.1])
    linarith
  · have h := key 1 (-1) 0 0 (fun p hp => by nlinarith [hp.2])
    linarith
  · have h := key 0 0 1 0 (fun p _ => by nlinarith [sq_nonneg p])
    linarith
  · have h := key 0 1 (-1) 0
      (fun p hp => by nlinarith [mul_nonneg hp.1 (sub_nonneg.2 hp.2)])
    linarith
  · have h := key 1 (-2) 1 0 (fun p _ => by nlinarith [sq_nonneg (1 - p)])
    linarith
  · have h := key 0 0 0 1 (fun p hp => by nlinarith [pow_nonneg hp.1 3])
    linarith
  · have h := key 0 0 1 (-1)
      (fun p hp => by nlinarith [mul_nonneg (sq_nonneg p) (sub_nonneg.2 hp.2)])
    linarith
  · have h := key 0 1 (-2) 1
      (fun p hp => by nlinarith [mul_nonneg hp.1 (sq_nonneg (1 - p))])
    linarith
  · have h := key 1 (-3) 3 (-1)
      (fun p hp => by nlinarith [pow_nonneg (sub_nonneg.2 hp.2) 3])
    linarith
  · -- the variance inequality: `(p - m₁)² ≥ 0` with `m₁` frozen
    have h := key ((∫ p, p ∂μ) ^ 2) (-2 * ∫ p, p ∂μ) 1 0
      (fun p _ => by nlinarith [sq_nonneg (p - ∫ q, q ∂μ)])
    nlinarith [h]

/-- **`prop:app-hook4`'s measure input, in the form `Hook4` consumes.**  A probability measure
on `[0,1]` whose first three moments are rational supplies `Hausdorff3` at those rationals, so
the quantifier over `Hausdorff3` in `Automatic` and `prop_app_hook4` is met by measures and not
merely assumed. -/
theorem hausdorff3_of_measure {q₁ q₂ q₃ : ℚ} (h1 : (∫ p, p ∂μ) = (q₁ : ℝ))
    (h2 : (∫ p, p ^ 2 ∂μ) = (q₂ : ℝ)) (h3 : (∫ p, p ^ 3 ∂μ) = (q₃ : ℝ)) :
    Hausdorff3 q₁ q₂ q₃ := by
  refine hausdorff3_of_hausdorff3R ?_
  rw [← h1, ← h2, ← h3]
  exact hausdorff3R_of_measure hμ

end OfMeasure

end EdreiRecon
