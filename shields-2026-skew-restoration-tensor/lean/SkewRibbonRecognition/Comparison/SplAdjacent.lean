-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Comparison/SplAdjacent.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Comparison/SplAdjacent.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Comparison/SplAdjacent.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Comparison.SplRowValueInputs
import SkewRibbonRecognition.Comparison.LandingGradient2Dup

/-!
# The adjacent prefix identity and `J_1 = 0` from the duplicate relations

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:gradient`: `Ĵ_a = J_{a+1}` and
`J_1 = 0`.  Subtracting adjacent prefixes replaces column `a` by column zero and row `M - a` by
row `M`, which are the duplicate determinants of `dup_relations_of_coequal`.  Abstractly, if the
array `w` satisfies the column relations `∑_j w_{j k} R_j = 0` (`k < M`) and the row relations
`∑_k w_{j k} R_{M-k} = 0` (`1 ≤ j ≤ M`), then `∑_n c_n R_n = J_{a+1}`
(`adjacent_prefix_of_dup`).

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open Finset

variable {K : Type*} [CommRing K]

/-- **`Ĵ_a = J_{a+1}` from the duplicate relations.** -/
theorem adjacent_prefix_of_dup (M a : ℕ) (ha1 : 1 ≤ a) (haM : a < M) (w : ℕ → ℕ → K)
    (R : ℤ → K) (hR : ∀ l : ℤ, l < 1 → R l = 0)
    (hcol : ∀ k₀ < M, ∑ j ∈ Icc 1 M, w j k₀ * R j = 0)
    (hrow : ∀ j₀ ∈ Icc 1 M, ∑ k ∈ range M, w j₀ k * R ((M : ℤ) - k) = 0) :
    ∑ n ∈ Icc 2 M, cutoffCoeff M a w n * R (n : ℤ) = jacobiForm w R M (a + 1) := by
  have h := cutoff_regroup M a w (fun n : ℤ => R n) (fun n hn => hR _ (by omega))
  have hsplit : ∑ n ∈ range (M + 1), cutoffCoeff M a w n * R (n : ℤ)
      = ∑ n ∈ Icc 2 M, cutoffCoeff M a w n * R (n : ℤ) := by
    have : range (M + 1) = {0, 1} ∪ Icc 2 M := by
      ext x; simp only [mem_range, mem_union, mem_insert, mem_singleton, mem_Icc]; omega
    rw [this, sum_union (by
      rw [disjoint_left]; intro x hx; simp only [mem_insert, mem_singleton] at hx
      simp only [mem_Icc]; omega), sum_pair (by norm_num), cutoffCoeff_zero, cutoffCoeff_one]
    simp
  rw [← hsplit, ← h]
  unfold jacobiForm
  have hpt : ∀ j ∈ Icc 1 M, ∀ k ∈ range M,
      w j k * (((if k < a + 1 then (1 : K) else 0) - (if (M : ℤ) - ((a + 1 : ℕ) : ℤ) < j then 1 else 0))
          * R ((j : ℤ) - k + ((a + 1 : ℕ) : ℤ) - 1))
        = w j k * (((if k < a then (1 : K) else 0) - (if M < j + a then 1 else 0))
          * R ((j : ℤ) + a - k))
          + (if k = a then w j k * R ((j : ℤ) + a - k) else 0)
          - (if j = M - a then w j k * R ((j : ℤ) + a - k) else 0) := by
    intro j hj k hk
    have hk' := mem_range.mp hk
    have hj' := mem_Icc.mp hj
    have e1 : ((j : ℤ) - k + ((a + 1 : ℕ) : ℤ) - 1) = (j : ℤ) + a - k := by push_cast; ring
    rw [e1]
    split_ifs <;> first | (exfalso; omega) | ring
  rw [sum_congr rfl fun j hj => sum_congr rfl fun k hk => hpt j hj k hk]
  simp only [sum_sub_distrib, sum_add_distrib]
  have hc : ∑ j ∈ Icc 1 M, ∑ k ∈ range M, (if k = a then w j k * R ((j : ℤ) + a - k) else 0)
      = 0 := by
    have : ∀ j ∈ Icc 1 M, ∑ k ∈ range M, (if k = a then w j k * R ((j : ℤ) + a - k) else 0)
        = w j a * R (j : ℤ) := fun j _ => by
      rw [sum_ite_eq']
      simp only [mem_range, haM, if_true]
      rw [show (j : ℤ) + a - a = j by ring]
    rw [sum_congr rfl this]
    exact hcol a haM
  have hr : ∑ j ∈ Icc 1 M, ∑ k ∈ range M, (if j = M - a then w j k * R ((j : ℤ) + a - k) else 0)
      = 0 := by
    rw [sum_comm]
    have : ∀ k ∈ range M, ∑ j ∈ Icc 1 M, (if j = M - a then w j k * R ((j : ℤ) + a - k) else 0)
        = w (M - a) k * R ((M : ℤ) - k) := fun k _ => by
      rw [sum_ite_eq']
      simp only [mem_Icc]
      rw [if_pos ⟨by omega, by omega⟩]
      rw [show (((M - a : ℕ) : ℤ) + a - k) = (M : ℤ) - k by omega]
    rw [sum_congr rfl this]
    exact hrow (M - a) (by simp only [mem_Icc]; omega)
  rw [hc, hr]
  ring

end SkewRibbonRecognition.Comparison
