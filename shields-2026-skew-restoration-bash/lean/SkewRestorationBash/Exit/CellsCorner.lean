/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.OrdinaryZeroGap

/-!
# The top corner of a board's inverse is nonzero when its minor is a board

If `V` is a board with a row at the last position and a column at position zero, and the minor
that removes that row and that column is again a board, then the `(0, last)` entry of the physical
inverse of `V` is nonzero.
-/

open scoped Matrix

namespace SkewRestorationBash

theorem board_corner_ne_zero {K : Type*} [Field K] {w : ℕ}
    {H : Matrix (Fin (w + 1)) (Fin (w + 1)) K} (V pr : OrdinaryGapBoard H)
    (hrow : Fin.last w ∈ V.rows) (hcol : (0 : Fin (w + 1)) ∈ V.cols)
    (hprr : pr.rows = V.rows.erase (Fin.last w)) (hprc : pr.cols = V.cols.erase 0) :
    V.physicalInverse 0 (Fin.last w) ≠ 0 := by
  intro h0
  let y : Fin (w + 1) → K := fun i => V.physicalInverse i (Fin.last w)
  let e : Fin (w + 1) → K := Pi.single 0 1
  have hy0 : y 0 = 0 := h0
  have hsupp : ∀ i ∉ pr.cols, y i = 0 := by
    intro i hi
    by_cases hi0 : i = 0
    · subst hi0; exact hy0
    · have : i ∉ V.cols := fun hm => hi (by rw [hprc]; exact Finset.mem_erase.mpr ⟨hi0, hm⟩)
      exact V.output_absent this
  have hrowEq : ∀ i ∈ V.rows, (H *ᵥ y) i = -(if i = Fin.last w then 1 else 0) := by
    intro i hi
    have := V.row_equation hi (Fin.last w)
    simp only [Matrix.mul_apply, Matrix.neg_apply, Matrix.one_apply] at this
    simpa [Matrix.mulVec, dotProduct, y] using this
  have hsolve := pr.solve_unique (Matrix.vecMulVec y e) 0
    (by intro i hi j; simp [Matrix.vecMulVec_apply, hsupp i hi])
    (fun _ _ _ => rfl)
    (by
      intro i hi j
      rw [Matrix.mul_vecMulVec, Matrix.mul_zero]
      have hiV : i ∈ V.rows := by
        rw [hprr] at hi; exact (Finset.mem_erase.mp hi).2
      have hne : i ≠ Fin.last w := by
        rw [hprr] at hi; exact (Finset.mem_erase.mp hi).1
      have := hrowEq i hiV
      rw [if_neg hne, neg_zero] at this
      simp [Matrix.vecMulVec_apply, this])
  have hyz : y = 0 := by
    funext i
    have := congrFun (congrFun hsolve i) 0
    simpa [Matrix.vecMulVec_apply, e] using this
  have := hrowEq (Fin.last w) hrow
  rw [hyz, if_pos rfl] at this
  simp at this

end SkewRestorationBash
