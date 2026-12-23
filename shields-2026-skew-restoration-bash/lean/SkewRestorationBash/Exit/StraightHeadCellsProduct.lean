/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.StraightHeadCellsCentral
import SkewRestorationBash.Exit.StraightHeadWindowProduct
import SkewRestorationBash.Exit.CellsCentralNodes

/-!
# The proper determinant of the cells-exit mate: heads times a power of one central board
-/

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction

/-- In the pure-cell setting the proper determinant of the mate is the product of its `M + 1`
head windows and the `M`-th power of the determinant of one central reading board. -/
theorem det_proper_cells_heads_pow {η : MarkedInner} (hη : η.IsLegal)
    (hq : 2 ≤ η.period) {C H : Diagram} (hC : IsConnectedSkew C) (hC₂ : 2 ≤ C.card)
    (hd : HasDiscreteInterior C) (hne : (SkewRibbonPeriod.interior C).Nonempty)
    (hH : IsConnectedSkew H) (hwhole : cellSchur H = cellSchur (η.compose C))
    {n d : ℕ} (hM : 2 ≤ span C) (hspan : span H = n + 1)
    (hp : η.width + 1 + (d + 1) = η.period.toNat)
    (hT : (cellProfile H).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hN : n + 1 = span C * η.period.toNat + η.width) (hw : η.width < η.period.toNat)
    (cH : OrdinaryRibbonGridCuts H (span C) η.period.toNat η.width)
    (h0 : 0 * η.period.toNat + (η.width + 1) + (d + 1) ≤ n + 1)
    (B0 : CentralReadingBoard hT h0) :
    ((physicalRawMatrix (n + 1)).submatrix (wholeProperRows (cellProfile H).2 hT)
        (wholeProperCols (cellProfile H).2 hT)).det =
      B0.board.det ^ span C * ∏ k ∈ Finset.range (span C + 1), properWindowDet (cellProfile H).2 hT
        (headCutSeq η.period.toNat η.width (2 * k)) (headCutSeq η.period.toNat η.width (2 * k + 1)) := by
  refine det_proper_heads_pow hT hN hw cH hp B0.board.det ?_
  intro k hk
  have hA : k * η.period.toNat + (η.width + 1) + (d + 1) ≤ n + 1 := by
    have : (k + 1) * η.period.toNat ≤ span C * η.period.toNat := Nat.mul_le_mul_right _ hk
    have h2 : (k + 1) * η.period.toNat = k * η.period.toNat + η.period.toNat := by ring
    omega
  obtain ⟨Bk⟩ := cells_board_exists hη hq hC hC₂ hd hne hH hwhole
    (D := H) (Or.inr (Or.inr (Or.inl rfl))) hk hp hT hA
  exact ⟨hA, Bk, cells_central_boards_det_const hη hq hC hC₂ hd hne hH hwhole hM hspan hp hT hk Bk B0⟩

end SkewRestorationBash
