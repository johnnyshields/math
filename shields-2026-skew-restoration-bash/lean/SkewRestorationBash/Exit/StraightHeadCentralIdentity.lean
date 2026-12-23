/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.StraightHeadCentralSource
import SkewRestorationBash.Exit.StraightHeadSlotCentral
import SkewRestorationBash.Exit.StraightHeadCellsProduct
import SkewRestorationBash.Exit.StraightHeadCellsBudget

/-!
# `a27central:determinant` for the pure-cell mate, without central return

For every `0 ≤ j < M`, the product of the determinants of the mate's central boards at the
positions `j` and `M - 1 - j` is the square of the determinant `c` of the middle of the native
inner.  The mate's boards are never compared with the child's: the pair identity compares them with
the source's, whose boards are literally the compiled middle.
-/

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction
open SkewCoframeRigidity.Coframe (CohField)

open scoped Classical in
theorem cells_central_det_identity {η : MarkedInner} (hη : η.IsLegal)
    (hq : 2 ≤ η.period) {C H : Diagram} (hC : IsConnectedSkew C) (hC₂ : 2 ≤ C.card)
    (hd : HasDiscreteInterior C) (hne : (SkewRibbonPeriod.interior C).Nonempty)
    (hH : IsConnectedSkew H) (hwhole : cellSchur H = cellSchur (η.compose C))
    {n d : ℕ} (hM : 2 ≤ span C) (hspan : span H = n + 1)
    (hp : η.width + 1 + (d + 1) = η.period.toNat)
    (hN : n + 1 = span C * η.period.toNat + η.width) (hw : η.width < η.period.toNat)
    (hTH : (cellProfile H).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hTF : (cellProfile (η.compose C)).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hTHr : (cellProfile (rotate H)).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hTFr : (cellProfile (rotate (η.compose C))).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    {j : ℕ} (hj : j < span C)
    {hA : j * η.period.toNat + (η.width + 1) + (d + 1) ≤ n + 1}
    {hB : (span C - 1 - j) * η.period.toNat + (η.width + 1) + (d + 1) ≤ n + 1}
    (Hj : CentralReadingBoard hTH hA) (Hm : CentralReadingBoard hTH hB) :
    Hj.board.det * Hm.board.det =
      completeIntoCohField (middleWeakCap (profileProperCap (cellProfile η.E).2)
        η.period.toNat η.width).detA ^ 2 := by
  have hF : IsConnectedSkew (η.compose C) := hη.isConnectedSkew_compose hC
  have hspanF : span (η.compose C) = n + 1 := by
    rw [← hspan]; exact span_eq_of_cellSchur_eq hF hH hwhole.symm
  -- the source boards
  have h0A : 0 * η.period.toNat + (η.width + 1) + (d + 1) ≤ n + 1 := by
    have : η.period.toNat ≤ span C * η.period.toNat := Nat.le_mul_of_pos_left _ (by omega)
    omega
  obtain ⟨F0⟩ := cells_board_exists hη hq hC hC₂ hd hne hH hwhole
    (D := η.compose C) (Or.inl rfl) (by omega : 0 < span C) hp hTF h0A
  obtain ⟨Fj⟩ := cells_board_exists hη hq hC hC₂ hd hne hH hwhole
    (D := η.compose C) (Or.inl rfl) hj hp hTF hA
  obtain ⟨Fm⟩ := cells_board_exists hη hq hC hC₂ hd hne hH hwhole
    (D := η.compose C) (Or.inl rfl) (by omega : span C - 1 - j < span C) hp hTF hB
  obtain ⟨Fj'⟩ := cells_board_exists hη hq hC hC₂ hd hne hH hwhole
    (D := rotate (η.compose C)) (Or.inr (Or.inl rfl)) hj hp hTFr hA
  obtain ⟨Hj'⟩ := cells_board_exists hη hq hC hC₂ hd hne hH hwhole
    (D := rotate H) (Or.inr (Or.inr (Or.inr rfl))) hj hp hTHr hA
  have hpair := original_central_pair_det_eq_source hη hC hH hwhole.symm hp hA hTF hTFr hTH hTHr
    Fj Fj' Hj Hj'
  -- the source boards all have the determinant `c`
  have hc0 : F0.board.det = completeIntoCohField (middleWeakCap
      (profileProperCap (cellProfile η.E).2) η.period.toNat η.width).detA := by
    have hv : ¬ PlacedPositiveComponent (chartBeta (η.compose C)) (0 * η.period.toNat)
        (0 * η.period.toNat + (η.period.toNat + η.width)) := by
      intro h
      have := cellsStart_zero (η.compose C) η.period.toNat (η.period.toNat + η.width)
      rw [cellsStartIndicator_eq_ite, if_pos h] at this
      omega
    have hgrid : ∀ j, j < span C →
        GridBoundaryReturn (η.compose C) (j * η.period.toNat) (η.period.toNat + η.width)
          (η.width + 1) ∧
        GridBoundaryReturn (η.compose C) (j * η.period.toNat) (η.period.toNat + η.width)
          η.period.toNat := by
      intro j hj
      have h1 := original_pure_cell_all_grid_boundaries hη hq hC hC₂ hd hne hH hwhole.symm hj
        (Or.inl rfl)
      have h2 := original_pure_cell_all_grid_boundaries hη hq hC hC₂ hd hne hH hwhole.symm hj
        (Or.inr rfl)
      exact ⟨h1.1.1, h2.1.1⟩
    have e1 := slot_central_window_const hη hq hC hC₂ hd hne hF rfl (by omega) hspanF hp hTF hN
      hgrid h0A F0 (by omega : 0 < span C) hv
    have e2 := vacant_central_window_const hη hq hC hC₂ hd hne hF rfl (by omega) hspanF (by omega) hTF hN
      hgrid (by omega : 0 < span C) hv
    exact e1.symm.trans e2
  have hFj : Fj.board.det = F0.board.det :=
    cells_central_boards_det_const hη hq hC hC₂ hd hne hF rfl (by omega) hspanF hp hTF hj Fj F0
  have hFm : Fm.board.det = F0.board.det :=
    cells_central_boards_det_const hη hq hC hC₂ hd hne hF rfl (by omega) hspanF hp hTF
      (by omega : span C - 1 - j < span C) Fm F0
  have hFj' : Fj'.board.det = Fm.board.det :=
    rotate_board_det_eq hF hN hp hj Fj' Fm
  have hHj' : Hj'.board.det = Hm.board.det :=
    rotate_board_det_eq hH hN hp hj Hj' Hm
  rw [← hHj', hpair, hFj', hFj, hFm, hc0]
  ring

end SkewRestorationBash
