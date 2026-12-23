/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.CellsCarriedWords
import SkewRestorationBash.Exit.CellsTwoStart

/-!
# The first-start entrance with the zero tables discharged

`two_start_hCs_split` takes the equality of the two parents' zero tables as input.  When each
native read's zero table is the port-erased native table of the same mark (`NativeZeroTable`) and
the two parents' gauge prefixes agree, that equality is a consequence.  What remains as input is
the native table link `NativeZeroTable` for the four reads, the common gauge prefix of the two
parents, and the native pair laws of each parent.
-/

namespace SkewRestorationBash

open scoped Matrix WithZero
open SkewGluing SkewAreaInduction
open SkewCoframeRigidity.Coframe (CohField topQuotientOf cohLetters)

/-- `two_start_hCs_split` with the equality of the zero tables derived from the native table link
and the common gauge prefix of the two parents. -/
theorem two_start_hCs_split_tables {η : MarkedInner} {F H : Diagram} {n : ℕ}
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
    (N O N' O' : H8NativeRead η.width) (cN cO cN' cO' : CohField)
    (s t sr tr : ℤ)
    (tN : NativeZeroTable η s t N) (tN' : NativeZeroTable η s t N')
    (tO : NativeZeroTable η.rotate sr tr O) (tO' : NativeZeroTable η.rotate sr tr O')
    (cHF : ∀ k ≤ η.width, (wholePhysicalCoframeCap (cellProfile H).2 hHT).coefficients k =
      (wholePhysicalCoframeCap (cellProfile F).2 hFT).coefficients k)
    (cHFr : ∀ k ≤ η.width, (wholePhysicalCoframeCap (cellProfile (rotate H)).2 hHrT).coefficients k =
      (wholePhysicalCoframeCap (cellProfile (rotate F)).2 hFrT).coefficients k)
    (hNative : H8NativePairLaws (η.period.toNat + η.width) N O (centralNativeCellProduct η) cN cO)
    (hNative' : H8NativePairLaws (η.period.toNat + η.width) N' O' (centralNativeCellProduct η) cN' cO')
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
  have hZ : N'.zeroModel = N.zeroModel := by
    apply zeroModel_eq_of_tables tN' tN
    apply gauge_eq_of_prefix
    intro k hk
    rw [← gF k hk, ← gH k hk, cHF k hk]
  have hZ' : O'.zeroModel = O.zeroModel := by
    apply zeroModel_eq_of_tables tO' tO
    apply gauge_eq_of_prefix
    intro k hk
    rw [← gFr k hk, ← gHr k hk, cHFr k hk]
  exact two_start_hCs_split hF hH hwhole hFT hFrT hHT hHrT hp hwp hw pH pHr pF pFr AH AHr AF AFr N O N' O' cN cO cN' cO' hZ hZ' hNative hNative' iH iHr iF iFr gH gHr gF gFr d hd i

end SkewRestorationBash
