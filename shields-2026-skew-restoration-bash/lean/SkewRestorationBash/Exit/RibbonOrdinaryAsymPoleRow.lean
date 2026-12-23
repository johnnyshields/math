/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.RibbonOrdinaryNoTailLinkSplit

/-!
# The pole row is the border row of the inverse

For a board `A` with inverse `D`, the pole row of the minor inverse is the row `bot` of `D`
divided by the corner `D bot top`.
-/

open scoped Matrix

namespace SkewRestorationBash

variable {s K : Type*} [Fintype s] [DecidableEq s] [Field K]

/-- The pole row of the minor inverse is `(D bot top)⁻¹` times the row `bot` of `D`. -/
theorem poleRow_eq_border_row (A D : Matrix s s K) (hAD : A * D = 1) (top bot : s)
    (hc : D bot top ≠ 0) (i : s) :
    poleRow top bot A (minorInverse D top bot) i = (D bot top)⁻¹ * D bot i := by
  have hs : ∀ i', ∑ j, A top j * D j i' = if top = i' then 1 else 0 := by
    intro i'
    have := congrFun (congrFun hAD top) i'
    simpa [Matrix.mul_apply, Matrix.one_apply] using this
  have hsplit : ∀ i', ∑ j : {j // j ≠ bot}, A top j * D j i' =
      (if top = i' then 1 else 0) - A top bot * D bot i' := by
    intro i'
    have h := hs i'
    rw [Fintype.sum_eq_add_sum_subtype_ne _ bot] at h
    linear_combination h
  unfold poleRow
  by_cases hi : i = top
  · subst hi
    simp [hc]
  · rw [dif_pos hi]
    have h1 := hsplit i
    have h2 := hsplit top
    simp only [minorInverse, Matrix.of_apply]
    have : ∑ j : {j // j ≠ bot}, A top j * (D j i - (D bot top)⁻¹ * (D j top * D bot i)) =
        ∑ j : {j // j ≠ bot}, A top j * D j i -
          (D bot top)⁻¹ * D bot i * ∑ j : {j // j ≠ bot}, A top j * D j top := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [this, h1, h2]
    have hit : top ≠ i := fun h => hi h.symm
    simp only [if_neg hit, if_true]
    field_simp
    ring
end SkewRestorationBash
