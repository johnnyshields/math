/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.CentralSourceDiagonals

/-!
# Paired source central reference in the original physical operators

The four directed readings keep their original gauges. Source stationarity
is applied to the actual rotated compiler, not to a copied unrotated source
board. Restricting the original sum gives the same paired reference at
every central sector of the mate.
-/

namespace SkewRestorationClock

open SkewGluing

private theorem source_diagonal_eq_of_compiler {η : MarkedInner} (hη : η.IsLegal)
    (hq : 2 ≤ η.period) {C D : Diagram} (hC : IsConnectedSkew C) (hcomp : D = η.compose C)
    {n p w d j k : ℕ} (hP : p = η.period.toNat) (hW : w = η.width)
    (hj : j < span C) (hk : k < span C) (hp : w + 1 + (d + 1) = p)
    (hTop : (cellProfile D).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hA : (j * p + (w + 1)) + (d + 1) ≤ n + 1)
    (hB : (k * p + (w + 1)) + (d + 1) ≤ n + 1)
    (A : CentralReadingBoard hTop hA) (B : CentralReadingBoard hTop hB) :
    let Q := (wholePhysicalCoframeCap (cellProfile D).2 hTop).normalized
    Q.submatrix (strideWindow hA) (strideWindow hA) =
      Q.submatrix (strideWindow hB) (strideWindow hB) := by
  subst D
  subst p
  subst w
  exact (central_source_diagonal_eq hη hq hC hj hk hp hTop hA hB A B).2

/-- The two actual mate diagonal blocks at each seat sum to the same source
reference. The positive and reflected source receipts retain separate,
actual complete flag squares. -/
theorem original_pure_cell_paired_central_stationary {η : MarkedInner} (hη : η.IsLegal)
    (hq : 2 ≤ η.period) {C H : Diagram} (hC : IsConnectedSkew C) (hH : IsConnectedSkew H)
    (hwhole : cellSchur (η.compose C) = cellSchur H) {n d j k : ℕ}
    (hj : j < span C) (hk : k < span C) (hp : η.width + 1 + (d + 1) = η.period.toNat)
    (hA : (j * η.period.toNat + (η.width + 1)) + (d + 1) ≤ n + 1)
    (hB : (k * η.period.toNat + (η.width + 1)) + (d + 1) ≤ n + 1)
    (hFT : (cellProfile (η.compose C)).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hFrT : (cellProfile (rotate (η.compose C))).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hHT : (cellProfile H).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hHrT : (cellProfile (rotate H)).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (Fj : CentralReadingBoard hFT hA) (Fk : CentralReadingBoard hFT hB)
    (Fj' : CentralReadingBoard hFrT hA) (Fk' : CentralReadingBoard hFrT hB) :
    let Q := (wholePhysicalCoframeCap (cellProfile H).2 hHT).normalized
    let Q' := (wholePhysicalCoframeCap (cellProfile (rotate H)).2 hHrT).normalized
    Q.submatrix (strideWindow hA) (strideWindow hA) +
        Q'.submatrix (strideWindow hA) (strideWindow hA) =
      Q.submatrix (strideWindow hB) (strideWindow hB) +
        Q'.submatrix (strideWindow hB) (strideWindow hB) := by
  let F := η.compose C
  have hF := hη.isConnectedSkew_compose hC
  have hstab := (central_source_diagonal_eq hη hq hC hj hk hp hFT hA hB Fj Fk).2
  have hrt := MarkedInner.rotate_compose hC.2.1 η
  have hper := MarkedInner.period_rotate η
  have hw := MarkedInner.width_rotate η
  have hrstab := source_diagonal_eq_of_compiler (MarkedInner.isLegal_rotate hη)
    (by rwa [hper]) (isConnectedSkew_rotate hC) hrt.symm
    (congrArg Int.toNat hper.symm) hw.symm (by rwa [span_rotate]) (by rwa [span_rotate])
    hp hFrT hA hB Fj' Fk'
  have hkA := original_head_diagonal_pair hF hH hwhole hA hFT hFrT hHT hHrT
  have hkB := original_head_diagonal_pair hF hH hwhole hB hFT hFrT hHT hHrT
  dsimp only at hstab hrstab hkA hkB ⊢
  exact hkA.trans ((congrArg₂ (· + ·) hstab hrstab).trans hkB.symm)

end SkewRestorationClock
