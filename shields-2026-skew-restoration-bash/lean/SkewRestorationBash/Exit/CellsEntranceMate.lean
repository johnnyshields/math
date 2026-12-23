/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.CellsMateLaws

/-!
# The cells entrance with the mate read from the source's tables

The source is the composite `η.compose C`; the mate `H` is an arbitrary connected diagram of the
same Schur function whose receipts carry its interior components.  The mate's reads take the source's
gauge, zero table and one table and their own initial blocks, so the source's gap laws, scalars and
omissions are the mate's, and only the initial laws are new.
-/

namespace SkewRestorationBash

open scoped Matrix WithZero
open SkewGluing SkewAreaInduction
open SkewCoframeRigidity.Coframe (CohField topQuotientOf cohLetters)

theorem two_start_hCs_cells_exit_mate {η : MarkedInner}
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
    (hη : η.IsLegalNonempty) (hp2 : 2 ≤ η.period) (hC : IsConnectedSkew C) (hFe : F = η.compose C)
    (N' O' : H8NativeRead η.width) (s t : ℤ) (hph : η.IsPhases s t)
    (tN' : NativeZeroTable η s t N') (oN' : NativeOneTable η s t N')
    (tO' : NativeZeroTable η.rotate (η.widthZ - t) (η.widthZ - s) O')
    (oO' : NativeOneTable η.rotate (η.widthZ - t) (η.widthZ - s) O')
    (iF : let f : Fin (η.width + 1) → Fin (η.period.toNat + η.width + 1) :=
        strideWindow (by omega : 0 + (η.width + 1) ≤ η.period.toNat + η.width + 1);
      AF.cell.window.proper.submatrix f f = N'.initial)
    (iFr : let f : Fin (η.width + 1) → Fin (η.period.toNat + η.width + 1) :=
        strideWindow (by omega : 0 + (η.width + 1) ≤ η.period.toNat + η.width + 1);
      AFr.cell.window.proper.submatrix f f = O'.initial)
    (gF : ∀ k ≤ η.width, (wholePhysicalCoframeCap (cellProfile F).2 hFT).coefficients k =
      PowerSeries.coeff k (N'.gauge : PowerSeries CohField))
    (gFr : ∀ k ≤ η.width, (wholePhysicalCoframeCap (cellProfile (rotate F)).2 hFrT).coefficients k =
      PowerSeries.coeff k (O'.gauge : PowerSeries CohField))
    (cHF : ∀ k ≤ η.width, (wholePhysicalCoframeCap (cellProfile H).2 hHT).coefficients k =
      (wholePhysicalCoframeCap (cellProfile F).2 hFT).coefficients k)
    (cHFr : ∀ k ≤ η.width, (wholePhysicalCoframeCap (cellProfile (rotate H)).2 hHrT).coefficients k =
      (wholePhysicalCoframeCap (cellProfile (rotate F)).2 hFrT).coefficients k)
    (hTF : (N'.gauge : PowerSeries CohField) * (O'.gauge : PowerSeries CohField) =
      centralNativeCellProduct η)
    (hYEH : ∀ Y ∈ edgeComponents (SkewRibbonPeriod.interior H), IsConnectedSkew Y →
      η.period.toNat ≤ span Y → ∀ x : ℤ, 0 ≤ x → x ≤ η.widthZ → Xw Y x = Xw η.E x ∧ Yw Y x = Yw η.E x)
    (hYEHr : ∀ Y ∈ edgeComponents (SkewRibbonPeriod.interior (rotate H)), IsConnectedSkew Y →
      η.period.toNat ≤ span Y → ∀ x : ℤ, 0 ≤ x → x ≤ η.rotate.widthZ → Xw Y x = Xw η.rotate.E x ∧ Yw Y x = Yw η.rotate.E x)
    (hYDH : ∀ Y ∈ edgeComponents (SkewRibbonPeriod.interior H), IsConnectedSkew Y →
      η.period.toNat ≤ span Y → ∀ k ≤ η.width, (cellPhysicalCoframe H).coeff k = (cellPhysicalCoframe Y).coeff k)
    (hYDHr : ∀ Y ∈ edgeComponents (SkewRibbonPeriod.interior (rotate H)), IsConnectedSkew Y →
      η.period.toNat ≤ span Y → ∀ k ≤ η.width, (cellPhysicalCoframe (rotate H)).coeff k = (cellPhysicalCoframe Y).coeff k)
    (hYEF : ∀ Y ∈ edgeComponents (SkewRibbonPeriod.interior F), IsConnectedSkew Y →
      η.period.toNat ≤ span Y → ∀ x : ℤ, 0 ≤ x → x ≤ η.widthZ → Xw Y x = Xw η.E x ∧ Yw Y x = Yw η.E x)
    (hYEFr : ∀ Y ∈ edgeComponents (SkewRibbonPeriod.interior (rotate F)), IsConnectedSkew Y →
      η.period.toNat ≤ span Y → ∀ x : ℤ, 0 ≤ x → x ≤ η.rotate.widthZ → Xw Y x = Xw η.rotate.E x ∧ Yw Y x = Yw η.rotate.E x)
    (hYDF : ∀ Y ∈ edgeComponents (SkewRibbonPeriod.interior F), IsConnectedSkew Y →
      η.period.toNat ≤ span Y → ∀ k ≤ η.width, (cellPhysicalCoframe F).coeff k = (cellPhysicalCoframe Y).coeff k)
    (hYDFr : ∀ Y ∈ edgeComponents (SkewRibbonPeriod.interior (rotate F)), IsConnectedSkew Y →
      η.period.toNat ≤ span Y → ∀ k ≤ η.width, (cellPhysicalCoframe (rotate F)).coeff k = (cellPhysicalCoframe Y).coeff k)
    (hcF : N'.one.physicalInverse 0 (Fin.last η.width) ≠ 0)
    (d : ℕ)
    (hd : d < η.width + 1)
    (i : Fin (η.width + 1)) :
    centralInfinity (η.period.toNat + η.width)
      ((((headWin hHT η.period.toNat η.width 1 - headWin hFT η.period.toNat η.width 1) *ᵥ
        tdVec η.width d hd (gapRow η.width (centralNativeCellProduct η))) i)) < 1  := by
  subst hFe
  have hwS : η.width < η.period.toNat + η.width := by omega
  obtain ⟨DN'⟩ := pairBoardData_of_exit hη hph hp2 hC (MarkedInner.rotate_compose hC.2.1 η).symm
    hFT hFrT hp hw pF pFr AF AFr N' O' (centralNativeCellProduct η) iF iFr tN' oN' tO' oO' gF gFr
    hTF hYEF hYEFr hYDF hYDFr hcF hwS
  have gH' : ∀ k ≤ η.width, (wholePhysicalCoframeCap (cellProfile H).2 hHT).coefficients k =
      PowerSeries.coeff k (N'.gauge : PowerSeries CohField) := fun k hk => (cHF k hk).trans (gF k hk)
  have gHr' : ∀ k ≤ η.width, (wholePhysicalCoframeCap (cellProfile (rotate H)).2 hHrT).coefficients k =
      PowerSeries.coeff k (O'.gauge : PowerSeries CohField) := fun k hk => (cHFr k hk).trans (gFr k hk)
  obtain ⟨IL, IR, hIL, hIR, hlaws⟩ := mate_pair_laws_of_exit hη hph DN' tN' tO' hH hHT hHrT hp hw
    pH pHr AH AHr gH' gHr' hYEH hYEHr hYDH hYDHr
  exact two_start_hCs_split hF hH hwhole hFT hFrT hHT hHrT hp hwp hw pH pHr pF pFr AH AHr AF AFr
    { N' with initial := IL } { O' with initial := IR } N' O' (-DN'.χ⁻¹ - DN'.z) (-DN'.χ⁻¹ - DN'.z) (-DN'.χ⁻¹ - DN'.z)
    (-DN'.χ⁻¹ - DN'.z) rfl rfl hlaws DN'.laws hIL hIR iF iFr gH' gHr' gF gFr d hd i

end SkewRestorationBash
