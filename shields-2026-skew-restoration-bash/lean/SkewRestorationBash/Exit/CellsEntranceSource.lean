/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.CellsEntranceFinal
import SkewRestorationBash.Exit.CellsSourceChild

/-!
# The first-grid entrance with the source windows supplied

`two_start_hCs_cells_exit_final` without the window existential of the source: a high interior
component of `η.compose C` is a copy of `η.E` and shares its end windows (`source_windows`).
-/

namespace SkewRestorationBash

open scoped Matrix WithZero
open SkewGluing SkewAreaInduction
open SkewCoframeRigidity.Coframe (CohField topQuotientOf cohLetters)

theorem two_start_hCs_cells_exit_source {η : MarkedInner}
    {F H C : Diagram}
    {n : ℕ}
    (hF : IsConnectedSkew F)
    (hH : IsConnectedSkew H)
    (hwhole : cellSchur F = cellSchur H)
    (hFT : (cellProfile F).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hFrT : (cellProfile (rotate F)).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hHT : (cellProfile H).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hHrT : (cellProfile (rotate H)).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hp : 0 < η.period.toNat)
    (hwp : η.width < η.period.toNat)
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
    (hη : η.IsLegalNonempty)
    (hp2 : 2 ≤ η.period)
    (hC : IsConnectedSkew C)
    (hFe : F = η.compose C)
    (d : ℕ)
    (hd : d < η.width + 1)
    (i : Fin (η.width + 1))
    (hwinH1 : ∃ Y ∈ edgeComponents (SkewRibbonPeriod.interior H), IsConnectedSkew Y ∧
      η.period.toNat ≤ span Y ∧
      MarkWindows (SkewGluing.normalize η.E) (SkewGluing.normalize Y) 0 (span η.E) η.width)
    (hC2 : 2 ≤ C.card)
    (hdisc : SkewAreaInduction.HasDiscreteInterior C)
    (hne : (SkewRibbonPeriod.interior C).Nonempty) :
    centralInfinity (η.period.toNat + η.width)
      ((((headWin hHT η.period.toNat η.width 1 - headWin hFT η.period.toNat η.width 1) *ᵥ
        tdVec η.width d hd (gapRow η.width (centralNativeCellProduct η))) i)) < 1 :=
  two_start_hCs_cells_exit_final hF hH hwhole hFT hFrT hHT hHrT hp hwp hw pH pHr pF pFr AH AHr AF AFr
    hη hp2 hC hFe d hd i hwinH1
    (hFe ▸ source_windows hη.1 hC hC2 hdisc hne (by have h := hη.width_pos; change 0 < (η.width : ℤ) at h; omega)) hC2 hdisc hne

end SkewRestorationBash
