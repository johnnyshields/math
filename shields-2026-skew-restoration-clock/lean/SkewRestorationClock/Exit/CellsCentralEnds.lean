/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Exit.CellsCentralBoards
import SkewRestorationClock.CentralEndReturn
import SkewRestorationClock.CentralActualR4

/-!
# The two end windows of the mate's whole inverse agree

At the first and the last central position the normalized whole inverse of the mate, restricted
to the central window, is the same matrix.
-/

namespace SkewRestorationClock

open SkewGluing SkewAreaInduction
open SkewCoframeRigidity.Coframe (CohField)

/-- Both end windows of the mate's normalized whole inverse agree. -/
theorem cells_end_windows_eq {η : MarkedInner} (hη : η.IsLegal)
    (hq : 2 ≤ η.period) {C H : Diagram} (hC : IsConnectedSkew C) (hC₂ : 2 ≤ C.card)
    (hd : HasDiscreteInterior C) (hne : (SkewRibbonPeriod.interior C).Nonempty)
    (hH : IsConnectedSkew H) (hwhole : cellSchur H = cellSchur (η.compose C))
    {n d : ℕ} (hTop : (cellProfile H).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hp : η.width + 1 + (d + 1) = η.period.toNat)
    (h₀ : (η.width + 1) + (d + 1) ≤ n + 1)
    (h₁ : ((span C - 1) * η.period.toNat + (η.width + 1)) + (d + 1) ≤ n + 1) :
    let G := wholePhysicalCoframeCap (cellProfile H).2 hTop
    G.normalized.submatrix (strideWindow h₀) (strideWindow h₀) =
      G.normalized.submatrix (strideWindow h₁) (strideWindow h₁) := by
  intro G
  have hM : 0 < span C := by exact_mod_cast SkewGluing.span_pos hC
  have hgrid (j : ℕ) (hj : j < span C) :
      GridBoundaryReturn H (j * η.period.toNat) (η.period.toNat + η.width) (η.width + 1) ∧
        GridBoundaryReturn H (j * η.period.toNat) (η.period.toNat + η.width)
          η.period.toNat := by
    exact ⟨(original_pure_cell_all_grid_boundaries hη hq hC hC₂ hd hne hH hwhole.symm hj
      (Or.inl rfl)).2.1, (original_pure_cell_all_grid_boundaries hη hq hC hC₂ hd hne hH
      hwhole.symm hj (Or.inr rfl)).2.1⟩
  have hlast : span C - 1 < span C := by omega
  obtain ⟨A⟩ := central_actual_diagonal_of_grid_returns hη hq hC hC₂ hd hne hH hwhole
    (c := 0 * η.period.toNat) hTop hp (by simpa using h₀) (hgrid 0 hM).1 (hgrid 0 hM).2
  obtain ⟨B⟩ := central_actual_diagonal_of_grid_returns hη hq hC hC₂ hd hne hH hwhole
    (c := (span C - 1) * η.period.toNat) hTop hp h₁ (hgrid _ hlast).1 (hgrid _ hlast).2
  have A' : CentralReadingBoard hTop h₀ := by simpa using A
  have hAB := original_pure_cell_literal_central_ends hη hq hC hC₂ hd hne hH hwhole hTop hp
    h₀ h₁ A' B
  have e₀ := CentralReadingBoard.diagonal_series_gauge hTop h₀ A'
  have e₁ := CentralReadingBoard.diagonal_series_gauge hTop h₁ B
  dsimp only at e₀ e₁
  rw [e₀, e₁, hAB]
