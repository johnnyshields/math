/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.MultipleFreeNode
import SkewRestorationBash.CentralSelfTrace

/-!
# Actual central boards of the mate at free grids, and the paired self trace

At a grid free in both reads the source has square cuts at the two sampled boundaries, and the
paired cut of the original whole transfers them to the mate and its half-turn.  So the mate has
actual central boards there with no mirror count and no hypothesis on the interior of the outer
diagram, and the paired self trace of the mate's windows is the same at any two such grids.
-/

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction SkewRibbonPeriod
open SkewCoframeRigidity.Coframe (CohField)

/-- The mate and its half-turn have actual central boards at a grid free in both reads. -/
theorem mate_free_central_boards {η : MarkedInner} (hη : η.IsLegal) (hq : 2 ≤ η.period)
    {C H : Diagram} (hC : IsConnectedSkew C) (hH : IsConnectedSkew H)
    (hwhole : cellSchur H = cellSchur (η.compose C)) {n d j : ℕ} (hjF : FreeGrid C j)
    (hjR : FreeGrid (rotate C) j) (hspan : span H = n + 1)
    (hp : η.width + 1 + (d + 1) = η.period.toNat)
    (hA : (j * η.period.toNat + (η.width + 1)) + (d + 1) ≤ n + 1)
    (hHT : (cellProfile H).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hHrT : (cellProfile (rotate H)).2.xi 0 = ((n + 1 : ℕ) : ℤ)) :
    Nonempty (CentralReadingBoard hHT hA) ∧ Nonempty (CentralReadingBoard hHrT hA) := by
  have hF := hη.isConnectedSkew_compose hC
  have hspanF : span (η.compose C) = n + 1 := by
    rw [← hspan]; exact (span_eq_of_cellSchur_eq hH hF hwhole).symm
  have hend : j * η.period.toNat + (η.width + 1) + (d + 1) = j * η.period.toNat +
      η.period.toNat := by omega
  have cut (l : ℕ) (hl : l = η.width + 1 ∨ l = η.period.toNat) :
      HasPhysicalSquareCutBefore H (j * η.period.toNat + l) ∧
        HasPhysicalSquareCutBefore (rotate H) (j * η.period.toNat + l) := by
    refine paired_physical_square_cut_of_whole hF hH hwhole.symm ?_
      (source_free_grid_cut hη hq hC hjF hl) (source_free_grid_cut_rotate hη hq hC hjR hl)
    rcases hl with rfl | rfl <;> omega
  refine ⟨central_actual_free_diagonal_of_cuts hHT hA (cut _ (Or.inl rfl)).1 ?_,
    central_actual_free_diagonal_of_cuts hHrT hA (cut _ (Or.inl rfl)).2 ?_⟩
  · rw [hend]; exact (cut _ (Or.inr rfl)).1
  · rw [hend]; exact (cut _ (Or.inr rfl)).2

/-- The self traces of the two directed central windows of the mate have the same total at any
two grids free in both reads. -/
theorem multiple_paired_self_trace_free {η : MarkedInner} (hη : η.IsLegal) (hq : 2 ≤ η.period)
    {C H : Diagram} (hC : IsConnectedSkew C) (hH : IsConnectedSkew H)
    (hwhole : cellSchur H = cellSchur (η.compose C))
    {n d j k : ℕ} (hjF : FreeGrid C j) (hjR : FreeGrid (rotate C) j)
    (hkF : FreeGrid C k) (hkR : FreeGrid (rotate C) k) (hspan : span H = n + 1)
    (hp : η.width + 1 + (d + 1) = η.period.toNat)
    (hA : (j * η.period.toNat + (η.width + 1)) + (d + 1) ≤ n + 1)
    (hB : (k * η.period.toNat + (η.width + 1)) + (d + 1) ≤ n + 1) (q : Fin (d + 1)) :
    let hHT := cells_top_of_span hH hspan
    let hHrT := cells_top_of_span (isConnectedSkew_rotate hH) (span_rotate.trans hspan)
    let Q := (wholePhysicalCoframeCap (cellProfile H).2 hHT).normalized
    let Q' := (wholePhysicalCoframeCap (cellProfile (rotate H)).2 hHrT).normalized
    let T := ordinaryStrideShift CohField (d + 1) q.val
    tracePair T T (Q.submatrix (strideWindow hA) (strideWindow hA))
        (Q.submatrix (strideWindow hA) (strideWindow hA)) +
      tracePair T T (Q'.submatrix (strideWindow hA) (strideWindow hA))
        (Q'.submatrix (strideWindow hA) (strideWindow hA)) =
    tracePair T T (Q.submatrix (strideWindow hB) (strideWindow hB))
        (Q.submatrix (strideWindow hB) (strideWindow hB)) +
      tracePair T T (Q'.submatrix (strideWindow hB) (strideWindow hB))
        (Q'.submatrix (strideWindow hB) (strideWindow hB)) := by
  intro hHT hHrT Q Q' T
  have hnode := multiple_paired_node_free hη hq hC hH hwhole hjF hjR hkF hkR hspan hp hA hB
  obtain ⟨⟨Aj⟩, ⟨Aj'⟩⟩ := mate_free_central_boards hη hq hC hH hwhole hjF hjR hspan hp hA hHT hHrT
  obtain ⟨⟨Ak⟩, ⟨Ak'⟩⟩ := mate_free_central_boards hη hq hC hH hwhole hkF hkR hspan hp hB hHT hHrT
  have ej := CentralReadingBoard.diagonal_series_gauge hHT hA Aj
  have ek := CentralReadingBoard.diagonal_series_gauge hHT hB Ak
  have ej' := CentralReadingBoard.diagonal_series_gauge hHrT hA Aj'
  have ek' := CentralReadingBoard.diagonal_series_gauge hHrT hB Ak'
  dsimp only at ej ek ej' ek' hnode ⊢
  have h := central_actual_self_trace Aj.board Aj'.board Ak.board Ak'.board
    (gridCoframeUnit (wholePhysicalCoframeCap (cellProfile H).2 hHT))
    (gridCoframeUnit (wholePhysicalCoframeCap (cellProfile (rotate H)).2 hHrT))
    (gridCoframeUnit (wholePhysicalCoframeCap (cellProfile H).2 hHT))
    (gridCoframeUnit (wholePhysicalCoframeCap (cellProfile (rotate H)).2 hHrT)) q
  rw [← ej, ← ek, ← ej', ← ek'] at h
  exact h hnode

end SkewRestorationBash
