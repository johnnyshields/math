/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.OrdinaryNoTailsCorners
import SkewRestorationBash.OrdinaryBalancedSource
import SkewRestorationBash.PureCellGridCuts
import SkewRestorationBash.Exit.CellsThreeBandStatement
import SkewRestorationBash.Exit.CellsD0Facts

/-!
# The corner of a head window

The top-right entry of the head window of a read at a grid whose two window ends are strict cuts is
vacant or the negative reciprocal of an actual monic (`ordinary_actual_marked_top_corner`).  The four
head windows of the mate and the source have the same paired sum, and the source windows have zero
corner, so the two corners of the mate sum to zero; two such corners cannot cancel unless both are
vacant.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction
open SkewCoframeRigidity.Coframe (CohField)

section Corners

variable {n : ℕ}

theorem corner_normalized_eq_physicalQ {D : Diagram}
    (ht : (cellProfile D).2.xi 0 = ((n + 1 : ℕ) : ℤ)) :
    (wholePhysicalCoframeCap (cellProfile D).2 ht).normalized = emptyRibbonPhysicalQ D ht := by
  let P := (cellProfile D).2
  let r := wholeProperRows P ht
  let c := wholeProperCols P ht
  let U := wholePhysicalCoframeCap P ht
  let V := embeddedNegativeInverse r c (wholeProperInverse P)
  let b := creationColumn V (physicalRawMatrix (n + 1)) (Pi.single 0 1)
  have hV : U.negativeInverse = V := grid_whole_inverse_eq P ht
  let G := toeplitzGaugeUnit (n + 1) (a := columnCoefficients b)
    (embedded_creation_coefficient_zero r c (wholeProperInverse P) (whole_proper_cols_ne_zero P ht))
  have hG : U.gauge = G := by
    apply Units.ext
    change Shields.toeplitzLower (columnCoefficients (creationColumn U.negativeInverse
      (physicalRawMatrix (n + 1)) (Pi.single 0 1))) (n + 1) = _
    rw [hV]
    rfl
  change normalizedInverse U.gauge U.negativeInverse = normalizedInverse G V
  rw [hG, hV]

/-- **The corner of a head window is vacant or a negative monic reciprocal.** -/
theorem head_window_corner {D : Diagram} {p w g : ℕ} (hw : 0 < w)
    (hT : (cellProfile D).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (h : g * p + 0 + (w + 1) ≤ n + 1)
    (cL : HasPhysicalSquareCutBefore D (g * p + 0))
    (cR : HasPhysicalSquareCutBefore D (g * p + 0 + (w + 1))) :
    OrdinaryPositiveCorner w (headWin hT p w g 0 (Fin.last w)) := by
  have := ordinary_actual_marked_top_corner (n := n) (a := g * p + 0) (w := w)
    (⟨D, hT⟩ : NoTailRead n) hw h cL cR
  unfold headWin cellsWin
  simp only [h, ↓reduceDIte, Matrix.submatrix_apply]
  change OrdinaryPositiveCorner w (emptyRibbonPhysicalQ D hT _ _) at this
  rw [← corner_normalized_eq_physicalQ hT] at this
  exact this

/-- **The corner of the mate's head windows vanishes where the source's do.**  The paired sum of the
four head windows at a grid is the same for the mate and the source; the source windows have zero
corner; the mate's two corners are vacant or monic reciprocals and sum to zero, so both vanish. -/
theorem head_corner_zero {F H : Diagram} {n p w g : ℕ}
    (hF : IsConnectedSkew F) (hH : IsConnectedSkew H) (hwhole : cellSchur F = cellSchur H)
    (hFT : (cellProfile F).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hFrT : (cellProfile (rotate F)).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hHT : (cellProfile H).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hHrT : (cellProfile (rotate H)).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hw : 0 < w) (h : g * p + 0 + (w + 1) ≤ n + 1)
    (cHL : HasPhysicalSquareCutBefore H (g * p + 0))
    (cHR : HasPhysicalSquareCutBefore H (g * p + 0 + (w + 1)))
    (cHrL : HasPhysicalSquareCutBefore (rotate H) (g * p + 0))
    (cHrR : HasPhysicalSquareCutBefore (rotate H) (g * p + 0 + (w + 1)))
    (hFc : headWin hFT p w g 0 (Fin.last w) = 0)
    (hFrc : headWin hFrT p w g 0 (Fin.last w) = 0) :
    headWin hHT p w g 0 (Fin.last w) = 0 ∧ headWin hHrT p w g 0 (Fin.last w) = 0 := by
  have hsum := cells_head_pair_sum hF hH hwhole hFT hFrT hHT hHrT h
  have he := congrArg (fun M : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField => M 0 (Fin.last w)) hsum
  simp only [Matrix.add_apply, hFc, hFrc, add_zero] at he
  exact ordinary_positive_corner_sum_eq_zero (head_window_corner hw hHT h cHL cHR)
    (head_window_corner hw hHrT h cHrL cHrR) he

/-- A nonspanning native zero model has zero corner. -/
theorem zeroModel_corner_zero {w : ℕ} (N : H8NativeRead w)
    (hg0 : PowerSeries.constantCoeff (N.gauge : PowerSeries CohField) = 1)
    (hzN : 0 ∉ N.zero.cols ∨ Fin.last w ∉ N.zero.rows ∨ N.zero.HasZeroCut) :
    N.zeroModel 0 (Fin.last w) = 0 := by
  unfold H8NativeRead.zeroModel
  rw [normalized_corner _ _ hg0, ordinary_weak_zero_raw_corner N.zero (physical_raw_lower w) hzN]

/-- **The corner hypothesis of a run.**  At every node of a run whose source windows are the native zero
models, and whose four reads have strict cuts at the ends of the node's window, the mate's window has
zero corner, so the node `X_j = headWin H - headWin F` has zero corner; the exterior nodes are zero by
hypothesis. -/
theorem run_corner_zero {F H : Diagram} {n p w ℓ r : ℕ}
    (hF : IsConnectedSkew F) (hH : IsConnectedSkew H) (hwhole : cellSchur F = cellSchur H)
    (hFT : (cellProfile F).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hFrT : (cellProfile (rotate F)).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hHT : (cellProfile H).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hHrT : (cellProfile (rotate H)).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hw : 0 < w) (N O : H8NativeRead w)
    (hg0 : PowerSeries.constantCoeff (N.gauge : PowerSeries CohField) = 1)
    (hh0 : PowerSeries.constantCoeff (O.gauge : PowerSeries CohField) = 1)
    (hzN : 0 ∉ N.zero.cols ∨ Fin.last w ∉ N.zero.rows ∨ N.zero.HasZeroCut)
    (hzO : 0 ∉ O.zero.cols ∨ Fin.last w ∉ O.zero.rows ∨ O.zero.HasZeroCut)
    (X : ℕ → Matrix (Fin (w + 1)) (Fin (w + 1)) CohField) (h0 : X 0 = 0) (hr : X (r + 1) = 0)
    (hX : ∀ j, 1 ≤ j → j ≤ r → X j = headWin hHT p w (ℓ + j) - headWin hFT p w (ℓ + j))
    (hsz : ∀ j, 1 ≤ j → j ≤ r → (ℓ + j) * p + 0 + (w + 1) ≤ n + 1)
    (hFz : ∀ j, 1 ≤ j → j ≤ r → headWin hFT p w (ℓ + j) = N.zeroModel)
    (hFrz : ∀ j, 1 ≤ j → j ≤ r → headWin hFrT p w (ℓ + j) = O.zeroModel)
    (cL : ∀ j, 1 ≤ j → j ≤ r → HasPhysicalSquareCutBefore H ((ℓ + j) * p + 0))
    (cR : ∀ j, 1 ≤ j → j ≤ r → HasPhysicalSquareCutBefore H ((ℓ + j) * p + 0 + (w + 1)))
    (cL' : ∀ j, 1 ≤ j → j ≤ r → HasPhysicalSquareCutBefore (rotate H) ((ℓ + j) * p + 0))
    (cR' : ∀ j, 1 ≤ j → j ≤ r → HasPhysicalSquareCutBefore (rotate H) ((ℓ + j) * p + 0 + (w + 1))) :
    ∀ j ≤ r + 1, X j 0 (Fin.last w) = 0 := by
  intro j hj
  by_cases hj0 : j = 0
  · subst hj0; simp [h0]
  by_cases hjr : j = r + 1
  · subst hjr; simp [hr]
  have h1 : 1 ≤ j := by omega
  have h2 : j ≤ r := by omega
  have hc := head_corner_zero hF hH hwhole hFT hFrT hHT hHrT hw (hsz j h1 h2) (cL j h1 h2)
    (cR j h1 h2) (cL' j h1 h2) (cR' j h1 h2)
    (by rw [hFz j h1 h2]; exact zeroModel_corner_zero N hg0 hzN)
    (by rw [hFrz j h1 h2]; exact zeroModel_corner_zero O hh0 hzO)
  rw [hX j h1 h2, Matrix.sub_apply, hc.1, hFz j h1 h2, zeroModel_corner_zero N hg0 hzN, sub_zero]

end Corners

end SkewRestorationBash
