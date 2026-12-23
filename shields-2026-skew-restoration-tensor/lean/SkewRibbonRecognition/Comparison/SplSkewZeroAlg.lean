-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Comparison/SplSkewZeroAlg.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Comparison/SplSkewZeroAlg.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Comparison/SplSkewZeroAlg.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Comparison.SplTailReduce

/-!
# The zero equation from the skew sum and the low terms

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:endpoint-splice`: with
\(K = N + \delta\), \(P' = [HG]_{<N}\), \(P^* = [HC]_{<N}\), the coefficient
\([z^K]\{P'(C-1) - (G-1)P^*\}\) is a sum over the rows \(i < N\) and the columns \(j \in
(\delta, N)\).  It vanishes when the skew sum over the outside interval \((v, N)\) holds and the low
terms (rows \(i < v\), the contact \(i = v\), columns \(\delta < j \le v\)) are as in the paper
(`skewZero_of_parts`).

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open PowerSeries Polynomial Finset

variable {K : Type*} [CommRing K]

theorem coeff_trunc_mul_sub_one (A : PowerSeries K) (C : K[X]) (N δ : ℕ) :
    PowerSeries.coeff (N + δ) ((((PowerSeries.trunc N A : K[X]) : PowerSeries K)) *
        ((C : PowerSeries K) - 1))
      = ∑ i ∈ range N, PowerSeries.coeff i A * C.coeff (N + δ - i) := by
  rw [mul_sub, mul_one, map_sub, PowerSeries.coeff_mul]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have h1 : PowerSeries.coeff (N + δ) (((PowerSeries.trunc N A : K[X]) : PowerSeries K)) = 0 := by
    rw [Polynomial.coeff_coe, PowerSeries.coeff_trunc, if_neg (by omega)]
  rw [h1, sub_zero]
  have : range (N + δ).succ = range N ∪ Finset.Ico N (N + δ).succ := by
    ext x; simp only [mem_range, mem_union, mem_Ico]; omega
  rw [this, Finset.sum_union (by
    rw [Finset.disjoint_left]; intro x hx hx'; simp only [mem_range, mem_Ico] at hx hx'; omega)]
  have h2 : ∑ x ∈ Finset.Ico N (N + δ).succ,
      PowerSeries.coeff x (((PowerSeries.trunc N A : K[X]) : PowerSeries K)) *
        PowerSeries.coeff (N + δ - x) (C : PowerSeries K) = 0 := by
    refine Finset.sum_eq_zero fun x hx => ?_
    rw [mem_Ico] at hx
    rw [Polynomial.coeff_coe, PowerSeries.coeff_trunc, if_neg (by omega), zero_mul]
  rw [h2, add_zero]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [mem_range] at hx
  rw [Polynomial.coeff_coe, PowerSeries.coeff_trunc, if_pos hx, Polynomial.coeff_coe]

theorem coeff_sub_one_mul_trunc (A : PowerSeries K) (G : K[X]) (N δ : ℕ) :
    PowerSeries.coeff (N + δ) (((G : PowerSeries K) - 1) *
        (((PowerSeries.trunc N A : K[X]) : PowerSeries K)))
      = ∑ m ∈ range N, PowerSeries.coeff m A * G.coeff (N + δ - m) := by
  rw [mul_comm]
  exact coeff_trunc_mul_sub_one A G N δ

/-- **The zero equation from the skew sum and the low terms.**  Indices: rows `i`, and columns
`j = N + δ - m`.  `S` is the skew sum over the outside interval, `L1` the rows below the contact
`v`, `L2` the columns `δ < j ≤ v`, and `Lv` the border `C_{r+δ} = G_{r+δ}`. -/
theorem skewZero_of_parts (H : PowerSeries K) (G C : K[X]) (N v δ : ℕ) (hδv : δ ≤ v)
    (hvN : v < N) (hG : ∀ j, N ≤ j → G.coeff j = 0)
    (S : ∑ m ∈ Finset.Ico (δ + 1) (N + δ - v),
        PowerSeries.coeff m (H * (C : PowerSeries K)) * G.coeff (N + δ - m)
      = ∑ i ∈ Finset.Ico (v + 1) N,
          PowerSeries.coeff i (H * (G : PowerSeries K)) * C.coeff (N + δ - i)
        + G.coeff (N + δ - v) * PowerSeries.coeff v (H * (G : PowerSeries K)))
    (L1 : ∑ i ∈ range v, PowerSeries.coeff i (H * (G : PowerSeries K)) * C.coeff (N + δ - i) = 0)
    (Lv : C.coeff (N + δ - v) = G.coeff (N + δ - v))
    (L2 : ∑ m ∈ Finset.Ico (N + δ - v) N,
        PowerSeries.coeff m (H * (C : PowerSeries K)) * G.coeff (N + δ - m) = 0) :
    PowerSeries.coeff (N + δ)
      ((((PowerSeries.trunc N (H * (G : PowerSeries K)) : K[X]) : PowerSeries K)) *
          ((C : PowerSeries K) - 1)
        - ((G : PowerSeries K) - 1) *
          (((PowerSeries.trunc N (H * (C : PowerSeries K)) : K[X]) : PowerSeries K))) = 0 := by
  rw [map_sub, coeff_trunc_mul_sub_one, coeff_sub_one_mul_trunc]
  -- the rows
  have hr : ∑ i ∈ range N, PowerSeries.coeff i (H * (G : PowerSeries K)) * C.coeff (N + δ - i)
      = ∑ i ∈ range v, PowerSeries.coeff i (H * (G : PowerSeries K)) * C.coeff (N + δ - i)
        + PowerSeries.coeff v (H * (G : PowerSeries K)) * C.coeff (N + δ - v)
        + ∑ i ∈ Finset.Ico (v + 1) N,
          PowerSeries.coeff i (H * (G : PowerSeries K)) * C.coeff (N + δ - i) := by
    rw [← Finset.sum_range_add_sum_Ico _ (show v + 1 ≤ N by omega), Finset.sum_range_succ]
  -- the columns
  have hc : ∑ m ∈ range N, PowerSeries.coeff m (H * (C : PowerSeries K)) * G.coeff (N + δ - m)
      = ∑ m ∈ Finset.Ico (δ + 1) (N + δ - v),
          PowerSeries.coeff m (H * (C : PowerSeries K)) * G.coeff (N + δ - m)
        + ∑ m ∈ Finset.Ico (N + δ - v) N,
          PowerSeries.coeff m (H * (C : PowerSeries K)) * G.coeff (N + δ - m) := by
    have h0 : ∑ m ∈ range (δ + 1),
        PowerSeries.coeff m (H * (C : PowerSeries K)) * G.coeff (N + δ - m) = 0 :=
      Finset.sum_eq_zero fun m hm => by
        rw [mem_range] at hm
        rw [hG _ (by omega), mul_zero]
    rw [← Finset.sum_range_add_sum_Ico _ (show N + δ - v ≤ N by omega),
      ← Finset.sum_range_add_sum_Ico _ (show δ + 1 ≤ N + δ - v by omega), h0, zero_add]
  rw [hr, hc, S, L2, L1, Lv]
  ring

end SkewRibbonRecognition.Comparison
