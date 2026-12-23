-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Comparison/SplIndexSets.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Comparison/SplIndexSets.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Comparison/SplIndexSets.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.ReturnedAlphabet

/-!
# The outside index sets as intervals

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:endpoint-splice`: the sums over the
outside numerator inputs (the missing rows of \(J\) in \((v, N)\)) and the outside denominator
inputs (the present columns of \(J\) in \((v, N)\)) are sums over the whole interval \((v, N)\)
when the summand vanishes at every row below the span, respectively off a column inside the interval
(`sum_outsideP_eq`, `sum_outsideG_eq`).

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonRecognition.Comparison

variable {K : Type*} [AddCommMonoid K]

/-- **The numerator sum is the interval sum** when the summand vanishes at every row. -/
theorem sum_outsideP_eq (J : Diagram) (v : ℤ) (f : ℤ → K)
    (hf : ∀ i ∈ betaX J, i < (span J : ℤ) → f i = 0) :
    ∑ p : OutsideP J v, f p.val = ∑ i ∈ Finset.Ioo v (span J : ℤ), f i := by
  classical
  unfold OutsideP
  rw [Finset.sum_coe_sort (availableRows J v) f]
  unfold availableRows
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun i hi => ?_
  by_cases h : i ∈ betaX J
  · simp [h, hf i h (Finset.mem_Ioo.mp hi).2]
  · simp [h]

/-- **The denominator sum is the interval sum** when the summand vanishes off every column. -/
theorem sum_outsideG_eq (J : Diagram) (v : ℤ) (f : ℤ → K)
    (hf : ∀ j, v < j → j < (span J : ℤ) → j ∉ betaY J → f j = 0) :
    ∑ g : OutsideG J v, f g.val = ∑ j ∈ Finset.Ioo v (span J : ℤ), f j := by
  classical
  unfold OutsideG
  rw [Finset.sum_coe_sort (availableCols J v) f]
  unfold availableCols
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun j hj => ?_
  by_cases h : j ∈ betaY J
  · simp [h]
  · simp [h, hf j (Finset.mem_Ioo.mp hj).1 (Finset.mem_Ioo.mp hj).2 h]

/-- **An interval sum over `ℤ` is an interval sum over `ℕ`.** -/
theorem sum_Ioo_toNat_eq_Ico (F : ℕ → K) (a b : ℕ) :
    ∑ i ∈ Finset.Ioo (a : ℤ) (b : ℤ), F i.toNat = ∑ i ∈ Finset.Ico (a + 1) b, F i := by
  refine Finset.sum_nbij' (fun i => i.toNat) (fun i => (i : ℤ)) ?_ ?_ ?_ ?_ ?_
  · intro i hi; simp only [Finset.mem_Ioo, Finset.mem_Ico] at hi ⊢; omega
  · intro i hi; simp only [Finset.mem_Ioo, Finset.mem_Ico] at hi ⊢; omega
  · intro i hi; simp only [Finset.mem_Ioo] at hi; omega
  · intro i _; simp
  · intro i _; rfl

/-- **Reflection of an interval sum**: `m = K - j`. -/
theorem sum_Ico_reflect_K (F : ℕ → K) (v N δ : ℕ) (hvN : v < N) :
    ∑ j ∈ Finset.Ico (v + 1) N, F (N + δ - j)
      = ∑ m ∈ Finset.Ico (δ + 1) (N + δ - v), F m := by
  refine Finset.sum_nbij' (fun j => N + δ - j) (fun m => N + δ - m) ?_ ?_ ?_ ?_ ?_
  · intro j hj; simp only [Finset.mem_Ico] at hj ⊢; omega
  · intro m hm; simp only [Finset.mem_Ico] at hm ⊢; omega
  · intro j hj; simp only [Finset.mem_Ico] at hj; omega
  · intro m hm; simp only [Finset.mem_Ico] at hm; omega
  · intro j _; rfl

end SkewRibbonRecognition
