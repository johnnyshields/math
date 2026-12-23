-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Comparison/SplBaselineGrad.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Comparison/SplBaselineGrad.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Comparison/SplBaselineGrad.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Comparison.SplPureBlocks
import SkewRibbonRecognition.Comparison.LandingGradient2Rot

/-!
# The baseline identity in the range of the terminal gradient

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:ordinary-baseline`: the Jacobi current
`J_b` vanishes for `b ≥ M`, so `BaselineJ` (the sum over `0 ≤ n ≤ M`) is the sum over
`2 ≤ n ≤ M - 1` at `τ = 0` (using `J_1 = 0`) and over `3 ≤ n ≤ M` at `τ = 1`.  The baseline is an
identity of the chart field, so its outside gradient is the hypothesis `hbase` of the terminal
gradient (`splTerminalZero`, `splTerminalOne`).

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open Finset

variable {K : Type*} [CommRing K]

theorem jacobiForm_ge (a : ℕ → ℕ → K) (R : ℤ → K) (M b : ℕ) (hb : M ≤ b) :
    jacobiForm a R M b = 0 := by
  unfold jacobiForm
  refine Finset.sum_eq_zero fun j hj => Finset.sum_eq_zero fun k hk => ?_
  have hj' := Finset.mem_Icc.mp hj
  have hk' := Finset.mem_range.mp hk
  have h1 : k < b := by omega
  have h2 : (M : ℤ) - b < j := by omega
  simp [h1, h2]

/-- **The baseline at `τ = 0` in the range `2 ≤ n ≤ M - 1`.** -/
theorem baselineJ_zero_range (a : ℕ → ℕ → K) (R : ℕ → K) (T : ℕ → K) (M : ℕ) (hM : 3 ≤ M)
    (h : BaselineJ a R T M 0)
    (hJ1 : jacobiForm a (fun l : ℤ => if 1 ≤ l then R l.toNat else 0) M 1 = 0) :
    ∑ n ∈ Icc 2 (M - 1), jacobiForm a (fun l : ℤ => if 1 ≤ l then R l.toNat else 0) M
        (M - n + 1) * T n = 0 := by
  unfold BaselineJ at h
  have hsplit : range (M + 1) = {0, 1} ∪ (Icc 2 (M - 1) ∪ {M}) := by
    ext x; simp only [mem_range, mem_union, mem_insert, mem_singleton, mem_Icc]; omega
  rw [hsplit, sum_union (by
      rw [disjoint_left]; intro x hx; simp only [mem_insert, mem_singleton] at hx
      simp only [mem_union, mem_Icc, mem_singleton]; omega),
    sum_union (by
      rw [disjoint_left]; intro x hx; simp only [mem_Icc] at hx
      simp only [mem_singleton]; omega),
    sum_pair (by norm_num), sum_singleton] at h
  rw [jacobiForm_ge a _ M (M - 0 + 1 + 0) (by omega), jacobiForm_ge a _ M (M - 1 + 1 + 0)
    (by omega), show M - M + 1 + 0 = 1 by omega, hJ1] at h
  simp only [mul_zero, zero_add, add_zero] at h
  refine Eq.trans (sum_congr rfl fun n hn => ?_) h
  exact mul_comm _ _

/-- **The baseline at `τ = 1` in the range `3 ≤ n ≤ M`.** -/
theorem baselineJ_one_range (a : ℕ → ℕ → K) (R : ℕ → K) (T : ℕ → K) (M : ℕ) (hM : 3 ≤ M)
    (h : BaselineJ a R T M 1) :
    ∑ n ∈ Icc 3 M, jacobiForm a (fun l : ℤ => if 1 ≤ l then R l.toNat else 0) M
        (M - n + 2) * T n = 0 := by
  unfold BaselineJ at h
  have hsplit : range (M + 1) = {0, 1, 2} ∪ Icc 3 M := by
    ext x; simp only [mem_range, mem_union, mem_insert, mem_singleton, mem_Icc]; omega
  rw [hsplit, sum_union (by
      rw [disjoint_left]; intro x hx; simp only [mem_insert, mem_singleton] at hx
      simp only [mem_Icc]; omega)] at h
  have h0 : ∑ n ∈ ({0, 1, 2} : Finset ℕ), T n *
      jacobiForm a (fun l : ℤ => if 1 ≤ l then R l.toNat else 0) M (M - n + 1 + 1) = 0 := by
    rw [sum_insert (by simp), sum_insert (by simp), sum_singleton,
      jacobiForm_ge a _ M (M - 0 + 1 + 1) (by omega), jacobiForm_ge a _ M (M - 1 + 1 + 1)
      (by omega), jacobiForm_ge a _ M (M - 2 + 1 + 1) (by omega)]
    simp
  rw [h0, zero_add] at h
  refine Eq.trans (sum_congr rfl fun n hn => ?_) h
  rw [mul_comm]

end SkewRibbonRecognition.Comparison
