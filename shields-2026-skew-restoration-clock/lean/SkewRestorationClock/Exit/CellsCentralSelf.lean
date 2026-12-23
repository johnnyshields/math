/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Exit.CellsCentralNodes
import SkewRestorationClock.CentralSelfTrace

/-!
# The paired self trace of the central windows is constant

The paired sum of the mate's two directed windows is the same at every central position, so
the sum of their self traces against any lower stride shift is the same too.
-/

namespace SkewRestorationClock

open SkewGluing SkewAreaInduction
open SkewCoframeRigidity.Coframe (CohField)

/-- The self traces of the two directed central windows of the mate have the same total at
any two central positions. -/
theorem cells_paired_self_trace {η : MarkedInner} (hη : η.IsLegal)
    (hq : 2 ≤ η.period) {C H : Diagram} (hC : IsConnectedSkew C) (hC₂ : 2 ≤ C.card)
    (hd : HasDiscreteInterior C) (hne : (SkewRibbonPeriod.interior C).Nonempty)
    (hH : IsConnectedSkew H) (hwhole : cellSchur H = cellSchur (η.compose C))
    {n d j k : ℕ} (hj : j < span C) (hk : k < span C) (hspan : span H = n + 1)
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
  have hnode := cells_paired_node hη hq hC hC₂ hd hne hH hwhole hj hk hspan hp hA hB
  obtain ⟨Aj⟩ := cells_board_exists hη hq hC hC₂ hd hne hH hwhole
    (D := H) (Or.inr (Or.inr (Or.inl rfl))) hj hp hHT hA
  obtain ⟨Ak⟩ := cells_board_exists hη hq hC hC₂ hd hne hH hwhole
    (D := H) (Or.inr (Or.inr (Or.inl rfl))) hk hp hHT hB
  obtain ⟨Aj'⟩ := cells_board_exists hη hq hC hC₂ hd hne hH hwhole
    (D := rotate H) (Or.inr (Or.inr (Or.inr rfl))) hj hp hHrT hA
  obtain ⟨Ak'⟩ := cells_board_exists hη hq hC hC₂ hd hne hH hwhole
    (D := rotate H) (Or.inr (Or.inr (Or.inr rfl))) hk hp hHrT hB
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
