/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.SelectedPlacedCount

/-!
# Seat bounds of the native birth starts

A native birth start `a` of a connected whole whose component of least column `a` ends at `a + B`,
where `B` is the span of the selected prime, lies on one side of every square cut together with its
whole component: `a < L` if and only if `a + B < L`.  So a start in a window between two square
cuts has its component inside the window.

Sorry-free.
-/

namespace SkewRestorationBash

open SkewGluing SkewCornerDescent.Matrix SkewCornerDescent.Matrix.SelectedCoordinate

/-- **A start and its component are on one side of every square cut.** -/
theorem selected_start_cut_iff {N : ℕ} (R : NoTailRead N) (hR : IsConnectedSkew R.diagram)
    {D : CornerGluing.Diagram} {hD : CornerGluing.IsConnectedSkew D} {a : ℤ}
    (ha : a ∈ selectedNativeBirthStarts (hD := hD)
      (SkewRibbonPeriod.toCornerProfile (cellProfile R.diagram).2))
    {L : ℕ} (hL : HasPhysicalSquareCutBefore R.diagram L) :
    a < (L : ℤ) ↔ a + (CornerGluing.span D : ℤ) < (L : ℤ) := by
  obtain ⟨i, j, hia, -, hwin, U, hU, hπ, hj, -, -, -⟩ := selected_start_placed_window R hR ha
  have hspan : span U = CornerGluing.span D := by
    have h1 : SkewGluing.IsConnectedSkew D := hD
    have h2 : SkewGluing.cellSchur U = SkewGluing.cellSchur D := by
      rw [hπ, SkewRibbonPeriod.cellSchur_eq_corner h1]
    exact span_eq_of_cellSchur_eq hU h1 h2
  have h3 := hwin L hL
  have e : (j.val : ℤ) = a + (CornerGluing.span D : ℤ) := by
    rw [← hia, ← hspan]; exact_mod_cast hj
  have e1 : i.val < L ↔ a < (L : ℤ) := by omega
  have e2 : j.val < L ↔ a + (CornerGluing.span D : ℤ) < (L : ℤ) := by omega
  rw [← e1, ← e2]
  exact h3

/-- **Seat bound in a window.**  A start in `[L₁, L₂)` between two square cuts has its whole
component below `L₂`. -/
theorem selected_start_seat {N : ℕ} (R : NoTailRead N) (hR : IsConnectedSkew R.diagram)
    {D : CornerGluing.Diagram} {hD : CornerGluing.IsConnectedSkew D} {a : ℤ}
    (ha : a ∈ selectedNativeBirthStarts (hD := hD)
      (SkewRibbonPeriod.toCornerProfile (cellProfile R.diagram).2))
    {L₂ : ℕ} (hL₂ : HasPhysicalSquareCutBefore R.diagram L₂) (haL : a < (L₂ : ℤ)) :
    a + (CornerGluing.span D : ℤ) < (L₂ : ℤ) :=
  (selected_start_cut_iff R hR ha hL₂).mp haL

/-- **A start is a placed copy of the full span.**  Every start `a` of a connected read is the
position of a complete placed copy of the selected prime ending at `a + span D`. -/
theorem selected_start_placed_span {N : ℕ} (R : NoTailRead N) (hR : IsConnectedSkew R.diagram)
    {D : CornerGluing.Diagram} {hD : CornerGluing.IsConnectedSkew D} {a : ℤ}
    (ha : a ∈ selectedNativeBirthStarts (hD := hD)
      (SkewRibbonPeriod.toCornerProfile (cellProfile R.diagram).2)) :
    ∃ i j : Fin (N + 1), (i.val : ℤ) = a ∧ 0 < i.val ∧ (j.val : ℤ) = a + (CornerGluing.span D : ℤ) ∧
      OrdinaryPlacedPrivatePrime R i j (CornerGluing.cellSchur D hD.1) := by
  obtain ⟨i, j, hia, hi0, -, U, hU, hπ, hj, cL, cR, hW⟩ := selected_start_placed_window R hR ha
  have hspan : span U = CornerGluing.span D := by
    have h1 : SkewGluing.IsConnectedSkew D := hD
    have h2 : SkewGluing.cellSchur U = SkewGluing.cellSchur D := by
      rw [hπ, SkewRibbonPeriod.cellSchur_eq_corner h1]
    exact span_eq_of_cellSchur_eq hU h1 h2
  refine ⟨i, j, hia, hi0, ?_, U, hU, hπ, hj, cL, cR, hW⟩
  rw [← hia, ← hspan]
  exact_mod_cast hj

end SkewRestorationBash
