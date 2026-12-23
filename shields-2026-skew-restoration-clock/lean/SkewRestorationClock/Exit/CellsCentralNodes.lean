/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Exit.CellsCentralEnds
import SkewRestorationClock.CentralPairedDiagonals

/-!
# The paired sum of the central windows is constant

At every central position the two directed reads of the mate have the same paired sum of
windows, because each equals the paired sum of the two source reads, and these agree by
stationarity of the source diagonals.
-/

namespace SkewRestorationClock

open SkewGluing SkewAreaInduction
open SkewCoframeRigidity.Coframe (CohField)

/-- The top condition of a connected diagram: the first profile entry is its span. -/
theorem cells_top_of_span {D : Diagram} (hD : IsConnectedSkew D) {n : ℕ}
    (h : span D = n + 1) : (cellProfile D).2.xi 0 = ((n + 1 : ℕ) : ℤ) := by
  rw [← SkewRibbonPeriod.span_eq_xi_zero hD, h]

/-- The paired sum of the central windows of the mate's two reads is the same at any two
central positions. -/
theorem cells_paired_node {η : MarkedInner} (hη : η.IsLegal)
    (hq : 2 ≤ η.period) {C H : Diagram} (hC : IsConnectedSkew C) (hC₂ : 2 ≤ C.card)
    (hd : HasDiscreteInterior C) (hne : (SkewRibbonPeriod.interior C).Nonempty)
    (hH : IsConnectedSkew H) (hwhole : cellSchur H = cellSchur (η.compose C))
    {n d j k : ℕ} (hj : j < span C) (hk : k < span C) (hspan : span H = n + 1)
    (hp : η.width + 1 + (d + 1) = η.period.toNat)
    (hA : (j * η.period.toNat + (η.width + 1)) + (d + 1) ≤ n + 1)
    (hB : (k * η.period.toNat + (η.width + 1)) + (d + 1) ≤ n + 1) :
    let hHT := cells_top_of_span hH hspan
    let hHrT := cells_top_of_span (isConnectedSkew_rotate hH) (span_rotate.trans hspan)
    let Q := (wholePhysicalCoframeCap (cellProfile H).2 hHT).normalized
    let Q' := (wholePhysicalCoframeCap (cellProfile (rotate H)).2 hHrT).normalized
    Q.submatrix (strideWindow hA) (strideWindow hA) +
        Q'.submatrix (strideWindow hA) (strideWindow hA) =
      Q.submatrix (strideWindow hB) (strideWindow hB) +
        Q'.submatrix (strideWindow hB) (strideWindow hB) := by
  intro hHT hHrT Q Q'
  have hF := hη.isConnectedSkew_compose hC
  have hspanF : span (η.compose C) = n + 1 := by
    rw [← hspan]; exact (span_eq_of_cellSchur_eq hH hF hwhole).symm
  have hFT := cells_top_of_span hF hspanF
  have hFrT := cells_top_of_span (isConnectedSkew_rotate hF) (span_rotate.trans hspanF)
  have hgrid (i : ℕ) (hi : i < span C) (D : Diagram) (hD : D = η.compose C ∨ D = rotate (η.compose C)) :
      GridBoundaryReturn D (i * η.period.toNat) (η.period.toNat + η.width) (η.width + 1) ∧
        GridBoundaryReturn D (i * η.period.toNat) (η.period.toNat + η.width)
          η.period.toNat := by
    have h1 := original_pure_cell_all_grid_boundaries hη hq hC hC₂ hd hne hH hwhole.symm hi
      (Or.inl rfl)
    have h2 := original_pure_cell_all_grid_boundaries hη hq hC hC₂ hd hne hH hwhole.symm hi
      (Or.inr rfl)
    rcases hD with rfl | rfl
    · exact ⟨h1.1.1, h2.1.1⟩
    · exact ⟨h1.1.2, h2.1.2⟩
  have bd (i : ℕ) (hi : i < span C) (D : Diagram) (hD : D = η.compose C ∨ D = rotate (η.compose C))
      (hT : (cellProfile D).2.xi 0 = ((n + 1 : ℕ) : ℤ))
      (hw : (i * η.period.toNat + (η.width + 1)) + (d + 1) ≤ n + 1) :
      Nonempty (CentralReadingBoard hT hw) := by
    have hDc : IsConnectedSkew D := by
      rcases hD with rfl | rfl
      · exact hF
      · exact isConnectedSkew_rotate hF
    have hDw : cellSchur D = cellSchur (η.compose C) := by
      rcases hD with rfl | rfl
      · rfl
      · exact cellSchur_rotate _
    have hg := hgrid i hi D hD
    obtain ⟨B⟩ := central_actual_diagonal_of_grid_returns hη hq hC hC₂ hd hne hDc hDw
      (c := i * η.period.toNat) hT hp hw hg.1 hg.2
    exact ⟨B⟩
  obtain ⟨Fj⟩ := bd j hj _ (Or.inl rfl) hFT hA
  obtain ⟨Fk⟩ := bd k hk _ (Or.inl rfl) hFT hB
  obtain ⟨Fj'⟩ := bd j hj _ (Or.inr rfl) hFrT hA
  obtain ⟨Fk'⟩ := bd k hk _ (Or.inr rfl) hFrT hB
  exact original_pure_cell_paired_central_stationary hη hq hC hH hwhole.symm hj hk hp hA hB
    hFT hFrT hHT hHrT Fj Fk Fj' Fk'

/-- The central board of any of the four reads (source, turned source, mate, turned mate) at
every grid exists. -/
theorem cells_board_exists {η : MarkedInner} (hη : η.IsLegal)
    (hq : 2 ≤ η.period) {C H D : Diagram} (hC : IsConnectedSkew C) (hC₂ : 2 ≤ C.card)
    (hd : HasDiscreteInterior C) (hne : (SkewRibbonPeriod.interior C).Nonempty)
    (hH : IsConnectedSkew H) (hwhole : cellSchur H = cellSchur (η.compose C))
    (hD : D = η.compose C ∨ D = rotate (η.compose C) ∨ D = H ∨ D = rotate H)
    {n d i : ℕ} (hi : i < span C)
    (hp : η.width + 1 + (d + 1) = η.period.toNat)
    (hT : (cellProfile D).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hw : (i * η.period.toNat + (η.width + 1)) + (d + 1) ≤ n + 1) :
    Nonempty (CentralReadingBoard hT hw) := by
  have hF := hη.isConnectedSkew_compose hC
  have h1 := original_pure_cell_all_grid_boundaries hη hq hC hC₂ hd hne hH hwhole.symm hi
    (Or.inl rfl)
  have h2 := original_pure_cell_all_grid_boundaries hη hq hC hC₂ hd hne hH hwhole.symm hi
    (Or.inr rfl)
  have hDc : IsConnectedSkew D ∧ cellSchur D = cellSchur (η.compose C) ∧
      GridBoundaryReturn D (i * η.period.toNat) (η.period.toNat + η.width) (η.width + 1) ∧
      GridBoundaryReturn D (i * η.period.toNat) (η.period.toNat + η.width) η.period.toNat := by
    rcases hD with rfl | rfl | rfl | rfl
    · exact ⟨hF, rfl, h1.1.1, h2.1.1⟩
    · exact ⟨isConnectedSkew_rotate hF, cellSchur_rotate _, h1.1.2, h2.1.2⟩
    · exact ⟨hH, hwhole, h1.2.1, h2.2.1⟩
    · exact ⟨isConnectedSkew_rotate hH, (cellSchur_rotate _).trans hwhole, h1.2.2, h2.2.2⟩
  obtain ⟨hDc, hDw, hg1, hg2⟩ := hDc
  obtain ⟨B⟩ := central_actual_diagonal_of_grid_returns hη hq hC hC₂ hd hne hDc hDw
    (c := i * η.period.toNat) hT hp hw hg1 hg2
  exact ⟨B⟩
