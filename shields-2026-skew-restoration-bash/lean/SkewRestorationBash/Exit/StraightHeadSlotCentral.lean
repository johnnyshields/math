/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.StraightHeadSlotCount
import SkewRestorationBash.Exit.StraightHeadCellsProduct

/-!
# Vacant central windows of the pure-cell mate have one determinant

A vacant slot `j` of the mate has square cuts at `jp + w + 1` and `(j + 1) p`, so its central
window is balanced and equals the determinant of a central reading board; all those boards have
the same determinant.
-/

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction

theorem slot_central_window_const {η : MarkedInner} (hη : η.IsLegal)
    (hq : 2 ≤ η.period) {C H : Diagram} (hC : IsConnectedSkew C) (hC₂ : 2 ≤ C.card)
    (hd : HasDiscreteInterior C) (hne : (SkewRibbonPeriod.interior C).Nonempty)
    (hH : IsConnectedSkew H) (hwhole : cellSchur H = cellSchur (η.compose C))
    {n d : ℕ} (hM : 2 ≤ span C) (hspan : span H = n + 1)
    (hp : η.width + 1 + (d + 1) = η.period.toNat)
    (hT : (cellProfile H).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hN : n + 1 = span C * η.period.toNat + η.width)
    (hG : ∀ j, j < span C → GridBoundaryReturn H (j * η.period.toNat) (η.period.toNat + η.width)
        (η.width + 1) ∧
      GridBoundaryReturn H (j * η.period.toNat) (η.period.toNat + η.width) η.period.toNat)
    (h0 : 0 * η.period.toNat + (η.width + 1) + (d + 1) ≤ n + 1)
    (B0 : CentralReadingBoard hT h0) {j : ℕ} (hj : j < span C)
    (hv : ¬ PlacedPositiveComponent (chartBeta H) (j * η.period.toNat)
      (j * η.period.toNat + (η.period.toNat + η.width))) :
    properWindowDet (cellProfile H).2 hT (headCutSeq η.period.toNat η.width (2 * j + 1))
      (headCutSeq η.period.toNat η.width (2 * j + 2)) = B0.board.det := by
  set p := η.period.toNat with hpdef
  set w₀ := η.width with hwdef
  have hA : j * p + (w₀ + 1) + (d + 1) ≤ n + 1 := by
    have : (j + 1) * p ≤ span C * p := Nat.mul_le_mul_right _ hj
    have h2 : (j + 1) * p = j * p + p := by ring
    omega
  obtain ⟨Bk⟩ := cells_board_exists hη hq hC hC₂ hd hne hH hwhole
    (D := H) (Or.inr (Or.inr (Or.inl rfl))) hj hp hT hA
  have h1 : headCutSeq p w₀ (2 * j + 1) = j * p + (w₀ + 1) := by
    rw [headCutSeq_odd]; ring
  have h2 : headCutSeq p w₀ (2 * j + 2) = j * p + (w₀ + 1) + (d + 1) := by
    rw [show 2 * j + 2 = 2 * (j + 1) by ring, headCutSeq_even]
    have : (j + 1) * p = j * p + p := by ring
    omega
  have cut1 : HasSquareCutBefore (fun i => (wholeProperRows (cellProfile H).2 hT i).val)
      (fun i => (wholeProperCols (cellProfile H).2 hT i).val) (j * p + (w₀ + 1)) :=
    properFlags_cut hT (by
      have := actual_vacant_grid_cut' (hG j hj).1 hv
      simpa [Nat.add_assoc] using this)
  have cut2 : HasSquareCutBefore (fun i => (wholeProperRows (cellProfile H).2 hT i).val)
      (fun i => (wholeProperCols (cellProfile H).2 hT i).val) (j * p + (w₀ + 1) + (d + 1)) :=
    properFlags_cut hT (by
      have := actual_vacant_grid_cut' (hG j hj).2 hv
      have e : j * p + p = j * p + (w₀ + 1) + (d + 1) := by omega
      rw [← e]; exact this)
  have hcw := window_balanced_of_cuts cut1 cut2
  unfold properWindowDet
  rw [h1, h2]
  rw [central_window_det_eq_board Bk hcw]
  exact cells_central_boards_det_const hη hq hC hC₂ hd hne hH hwhole hM hspan hp hT hj Bk B0

end SkewRestorationBash
