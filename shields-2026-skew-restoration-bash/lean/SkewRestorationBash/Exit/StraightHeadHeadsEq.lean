/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.StraightHeadKappa
import SkewRestorationBash.Exit.StraightHeadWindowProduct

/-!
# The head windows of coequal diagrams with equal central boards have equal product

With every grid boundary a square cut in both diagrams and one common central determinant, the
equality of the proper determinants `κ` cancels the central powers and leaves the product of the
head windows.
-/

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction
open SkewCoframeRigidity.Coframe (CohField)

theorem head_windows_prod_eq {F H : Diagram} {n M p w₀ d : ℕ} (hF : IsConnectedSkew F)
    (hH : IsConnectedSkew H) (hs : cellSchur F = cellSchur H)
    (hTF : (cellProfile F).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hTH : (cellProfile H).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hN : n + 1 = M * p + w₀) (hw : w₀ < p)
    (cF : OrdinaryRibbonGridCuts F M p w₀) (cH : OrdinaryRibbonGridCuts H M p w₀)
    (hp : w₀ + 1 + (d + 1) = p) (c : CohField) (hc : c ≠ 0)
    (hBF : ∀ k, k < M → ∃ (hA : k * p + (w₀ + 1) + (d + 1) ≤ n + 1)
      (B : CentralReadingBoard hTF hA), B.board.det = c)
    (hBH : ∀ k, k < M → ∃ (hA : k * p + (w₀ + 1) + (d + 1) ≤ n + 1)
      (B : CentralReadingBoard hTH hA), B.board.det = c) :
    ∏ k ∈ Finset.range (M + 1), properWindowDet (cellProfile H).2 hTH
        (headCutSeq p w₀ (2 * k)) (headCutSeq p w₀ (2 * k + 1)) =
      ∏ k ∈ Finset.range (M + 1), properWindowDet (cellProfile F).2 hTF
        (headCutSeq p w₀ (2 * k)) (headCutSeq p w₀ (2 * k + 1)) := by
  have hk := proper_square_det_eq_of_cellSchur_eq hF hH hs hTF hTH
  rw [det_proper_heads_pow hTF hN hw cF hp c hBF,
    det_proper_heads_pow hTH hN hw cH hp c hBH] at hk
  exact (mul_left_cancel₀ (pow_ne_zero M hc) hk).symm

end SkewRestorationBash
