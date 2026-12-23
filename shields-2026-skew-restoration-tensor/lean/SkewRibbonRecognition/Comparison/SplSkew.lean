-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Comparison/SplSkew.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Comparison/SplSkew.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Comparison/SplSkew.lean (dependency closure of the cell admission)
import Mathlib

/-!
# The skew quadratic form vanishes

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:endpoint-splice`: multiplying the
complete first responses `F_1 = A x + b` by the outside coordinates `x` and summing, skewness of
the first matrix `A` kills the quadratic term `x^T A x`, leaving `x · b`
(`skew_sum_response`).  The algebraic content is `skew_quadratic_zero`, over a field of
characteristic zero.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open Finset

variable {K : Type*} [Field K] [CharZero K] {ι : Type*} [Fintype ι]

/-- **A skew form vanishes on the diagonal**: `∑_i ∑_j x_i A_{ij} x_j = 0` when `A_{ij} = -A_{ji}`. -/
theorem skew_quadratic_zero (A : ι → ι → K) (hskew : ∀ i j, A i j = -A j i) (x : ι → K) :
    ∑ i, ∑ j, x i * A i j * x j = 0 := by
  have h : ∑ i, ∑ j, x i * A i j * x j = -∑ i, ∑ j, x i * A i j * x j := by
    conv_lhs => rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [hskew j i]; ring
  have h2 : (2 : K) * ∑ i, ∑ j, x i * A i j * x j = 0 := by linear_combination h
  exact (mul_eq_zero.mp h2).resolve_left two_ne_zero

/-- **The weighted sum of the first responses**: if `F_i = ∑_j A_{ij} x_j + b_i` with `A` skew, then
`∑_i x_i F_i = ∑_i x_i b_i`. -/
theorem skew_sum_response (A : ι → ι → K) (hskew : ∀ i j, A i j = -A j i) (x b F : ι → K)
    (hF : ∀ i, F i = ∑ j, A i j * x j + b i) :
    ∑ i, x i * F i = ∑ i, x i * b i := by
  have hq := skew_quadratic_zero A hskew x
  have : ∑ i, x i * F i = ∑ i, ∑ j, x i * A i j * x j + ∑ i, x i * b i := by
    rw [← Finset.sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [hF i, mul_add, Finset.mul_sum]
    congr 1
    exact sum_congr rfl fun j _ => by ring
  rw [this, hq, zero_add]

end SkewRibbonRecognition.Comparison
