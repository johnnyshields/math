/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.StraightHeadSlotTypes
import SkewRestorationBash.Exit.StraightHeadKappa

/-!
# Nonvanishing of the proper determinant and of every window

The proper physical square of a connected diagram has determinant the image of the nonzero
complete Jacobi–Trudi determinant, so every window factor of its factorization is nonzero.  A
central reading board has a unit determinant.
-/

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction
open SkewCoframeRigidity.Coframe (CohField)

theorem proper_square_det_ne_zero {r n : ℕ} (P : Profile r) (hT : P.xi 0 = ((n + 1 : ℕ) : ℤ)) :
    ((physicalRawMatrix (n + 1)).submatrix (wholeProperRows P hT) (wholeProperCols P hT)).det ≠ 0 := by
  rw [wholeProperRows_eq_weakCap P hT, wholeProperCols_eq_weakCap P hT]
  exact weak_cap_raw_submatrix_det_ne_zero (profileProperCap P) (proper_cap_bound P hT)

/-- Every window of the grid factorization of a connected diagram is nonzero. -/
theorem slotWindow_ne_zero {H : Diagram} {n M p w₀ : ℕ}
    (hT : (cellProfile H).2.xi 0 = ((n + 1 : ℕ) : ℤ)) (hN : n + 1 = M * p + w₀) (hw : w₀ < p)
    (hG : ∀ j, j < M → GridBoundaryReturn H (j * p) (p + w₀) (w₀ + 1) ∧
      GridBoundaryReturn H (j * p) (p + w₀) p) {u : ℕ} (hu : u < 2 * M + 1) :
    slotWindow H (cellProfile H).2 hT p w₀ u ≠ 0 := by
  have h := proper_square_det_ne_zero (cellProfile H).2 hT
  rw [det_proper_slotWindows hT hN hw hG] at h
  exact Finset.prod_ne_zero_iff.mp h u (Finset.mem_range.mpr hu)

/-- A central reading board has nonzero determinant. -/
theorem CentralReadingBoard.det_ne_zero {D : Diagram} {n a d : ℕ}
    {hT : (cellProfile D).2.xi 0 = ((n + 1 : ℕ) : ℤ)} {hw : a + (d + 1) ≤ n + 1}
    (B : CentralReadingBoard hT hw) : B.board.det ≠ 0 :=
  B.board.isUnit_det.ne_zero

end SkewRestorationBash
