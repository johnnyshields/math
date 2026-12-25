/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Algebra.Visible

/-!
# Rank one at a nonzero column

`subsec:column-law`: "the full retained rank at a nonzero column is one", so a row which vanishes
on that column vanishes on the whole retained rectangle.  This is the `row` input of
`two_depths`.  That the retained rank is at most one is `lem:head-rank` at one gain and is a
hypothesis here.
-/

namespace SkewExistenceAyb.ClosingColumn

open Matrix Finset

variable {K : Type*} [Field K] {m n : Type*} [Fintype m] [Fintype n]

omit [Fintype m] [Fintype n] in
/-- In a block of rank at most one with a nonzero entry in the column `c`, a row vanishing at `c`
vanishes on the block. -/
theorem row_eq_zero_of_rectRank_le_one {M : Matrix m n K} {R : Finset m} {C : Finset n}
    (hr : rectRank M R C ≤ 1) {c : n} (hc : c ∈ C) {k : m} (hk : k ∈ R) (hkc : M k c ≠ 0)
    {i : m} (hi : i ∈ R) {j : n} (hj : j ∈ C) (hic : M i c = 0) : M i j = 0 := by
  by_contra hij
  set N : Matrix (Fin 2) (Fin 2) K := M.submatrix ![k, i] ![c, j] with hN
  have hdet : N.det ≠ 0 := by
    have : N.det = M k c * M i j := by
      rw [det_fin_two]
      simp [hN, hic]
    rw [this]
    exact mul_ne_zero hkc hij
  have hrank : N.rank = 2 := by
    rw [rank_of_isUnit N ((isUnit_iff_isUnit_det N).2 (isUnit_iff_ne_zero.2 hdet)),
      Fintype.card_fin]
  let f : Fin 2 → R := ![⟨k, hk⟩, ⟨i, hi⟩]
  let g : Fin 2 → C := ![⟨c, hc⟩, ⟨j, hj⟩]
  have hsub : N = (M.submatrix (Subtype.val : R → m) (Subtype.val : C → n)).submatrix f g := by
    ext a b
    fin_cases a <;> fin_cases b <;> rfl
  have hle : N.rank ≤ rectRank M R C := by
    rw [hsub, rectRank]
    exact rank_submatrix_le _ _ _
  omega

/-- The hypotheses hold on a nonzero rank-one block with a vanishing row. -/
theorem row_eq_zero_nonvacuous :
    rectRank (!![1, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℚ) univ univ ≤ 1 ∧
      (!![1, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℚ) 0 0 ≠ 0 ∧
      (!![1, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℚ) 1 0 = 0 := by
  refine ⟨?_, by simp, by simp⟩
  have h : (!![1, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℚ)
      = vecMulVec ![1, 0] ![1, 1] := by
    ext a b
    fin_cases a <;> fin_cases b <;> simp [vecMulVec_apply]
  rw [rectRank, h]
  exact le_trans (rank_submatrix_le _ _ _) (rank_vecMulVec_le _ _)

end SkewExistenceAyb.ClosingColumn
