/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.CellsPairData
import SkewRestorationBash.Exit.CellsPairDataCorner

/-!
# The cells entrance with the pair laws produced from board data

`two_start_hCs_split_tables` with the two pair-law hypotheses replaced by the board data of the
two parents.
-/

namespace SkewRestorationBash

open scoped Matrix WithZero
open SkewGluing SkewAreaInduction
open SkewCoframeRigidity.Coframe (CohField topQuotientOf cohLetters)

theorem two_start_hCs_cells_entrance {η : MarkedInner} {F H : Diagram} {n : ℕ}
    (hF : IsConnectedSkew F) (hH : IsConnectedSkew H) (hwhole : cellSchur F = cellSchur H)
    (hFT : (cellProfile F).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hFrT : (cellProfile (rotate F)).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hHT : (cellProfile H).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hHrT : (cellProfile (rotate H)).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hp : 0 < η.period.toNat) (hwp : η.width < η.period.toNat)
    (hw : η.period.toNat + ((η.period.toNat + η.width) + 1) ≤ n + 1)
    (pH : PlacedPositiveComponent (chartBeta H) η.period.toNat
      (η.period.toNat + (η.period.toNat + η.width)))
    (pHr : PlacedPositiveComponent (chartBeta (rotate H)) η.period.toNat
      (η.period.toNat + (η.period.toNat + η.width)))
    (pF : PlacedPositiveComponent (chartBeta F) η.period.toNat
      (η.period.toNat + (η.period.toNat + η.width)))
    (pFr : PlacedPositiveComponent (chartBeta (rotate F)) η.period.toNat
      (η.period.toNat + (η.period.toNat + η.width)))
    (AH : CentralOccupiedGridReceipt η (c := η.period.toNat) (l := η.width + 1) hHT hw)
    (AHr : CentralOccupiedGridReceipt η (c := η.period.toNat) (l := η.width + 1) hHrT hw)
    (AF : CentralOccupiedGridReceipt η (c := η.period.toNat) (l := η.width + 1) hFT hw)
    (AFr : CentralOccupiedGridReceipt η (c := η.period.toNat) (l := η.width + 1) hFrT hw)
    (N O N' O' : H8NativeRead η.width)
    (s t sr tr : ℤ)
    (tN : NativeZeroTable η s t N) (tN' : NativeZeroTable η s t N')
    (tO : NativeZeroTable η.rotate sr tr O) (tO' : NativeZeroTable η.rotate sr tr O')
    (cHF : ∀ k ≤ η.width, (wholePhysicalCoframeCap (cellProfile H).2 hHT).coefficients k =
      (wholePhysicalCoframeCap (cellProfile F).2 hFT).coefficients k)
    (cHFr : ∀ k ≤ η.width, (wholePhysicalCoframeCap (cellProfile (rotate H)).2 hHrT).coefficients k =
      (wholePhysicalCoframeCap (cellProfile (rotate F)).2 hFrT).coefficients k)
    (DN : PairBoardDataCorner (η.period.toNat + η.width) η.width N O (centralNativeCellProduct η))
    (DN' : PairBoardDataCorner (η.period.toNat + η.width) η.width N' O' (centralNativeCellProduct η))
    (iH : let f : Fin (η.width + 1) → Fin (η.period.toNat + η.width + 1) :=
        strideWindow (by omega : 0 + (η.width + 1) ≤ η.period.toNat + η.width + 1)
      AH.cell.window.proper.submatrix f f = N.initial)
    (iHr : let f : Fin (η.width + 1) → Fin (η.period.toNat + η.width + 1) :=
        strideWindow (by omega : 0 + (η.width + 1) ≤ η.period.toNat + η.width + 1)
      AHr.cell.window.proper.submatrix f f = O.initial)
    (iF : let f : Fin (η.width + 1) → Fin (η.period.toNat + η.width + 1) :=
        strideWindow (by omega : 0 + (η.width + 1) ≤ η.period.toNat + η.width + 1)
      AF.cell.window.proper.submatrix f f = N'.initial)
    (iFr : let f : Fin (η.width + 1) → Fin (η.period.toNat + η.width + 1) :=
        strideWindow (by omega : 0 + (η.width + 1) ≤ η.period.toNat + η.width + 1)
      AFr.cell.window.proper.submatrix f f = O'.initial)
    (gH : ∀ k ≤ η.width, (wholePhysicalCoframeCap (cellProfile H).2 hHT).coefficients k =
      PowerSeries.coeff k (N.gauge : PowerSeries CohField))
    (gHr : ∀ k ≤ η.width, (wholePhysicalCoframeCap (cellProfile (rotate H)).2 hHrT).coefficients k =
      PowerSeries.coeff k (O.gauge : PowerSeries CohField))
    (gF : ∀ k ≤ η.width, (wholePhysicalCoframeCap (cellProfile F).2 hFT).coefficients k =
      PowerSeries.coeff k (N'.gauge : PowerSeries CohField))
    (gFr : ∀ k ≤ η.width, (wholePhysicalCoframeCap (cellProfile (rotate F)).2 hFrT).coefficients k =
      PowerSeries.coeff k (O'.gauge : PowerSeries CohField))
    (d : ℕ) (hd : d < η.width + 1) (i : Fin (η.width + 1)) :
    centralInfinity (η.period.toNat + η.width)
      ((((headWin hHT η.period.toNat η.width 1 - headWin hFT η.period.toNat η.width 1) *ᵥ
        tdVec η.width d hd (gapRow η.width (centralNativeCellProduct η))) i)) < 1  := by
  exact two_start_hCs_split_tables hF hH hwhole hFT hFrT hHT hHrT hp hwp hw pH pHr pF pFr AH AHr AF AFr N O N' O' (-DN.χ⁻¹ - DN.z) (-DN.χ⁻¹ - DN.z) (-DN'.χ⁻¹ - DN'.z) (-DN'.χ⁻¹ - DN'.z) s t sr tr tN tN' tO tO' cHF cHFr DN.laws DN'.laws iH iHr iF iFr gH gHr gF gFr d hd i

end SkewRestorationBash
