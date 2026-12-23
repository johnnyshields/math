/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.CellsEntranceWindows
import SkewRestorationBash.Exit.CellsZeroCut

/-!
# The cells entrance with the source reads constructed

The source reads of `two_start_hCs_cells_exit_windows` are produced here from the legal original
mark: their gauges are the own cap coframes, their initial blocks are the receipts' windows, and
their zero and one tables are the native boards of the mark and its half-turn.  The live corner
follows from the one table by a Cramer argument, and the zero cuts from the nonspanning case
hypothesis on the mark.
-/

namespace SkewRestorationBash

open scoped Matrix WithZero
open SkewGluing SkewAreaInduction
open SkewCoframeRigidity.Coframe (CohField topQuotientOf cohLetters)

set_option maxHeartbeats 3200000 in
theorem two_start_hCs_cells_exit_final {η : MarkedInner}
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
    (hwinF1 : ∃ Y ∈ edgeComponents (SkewRibbonPeriod.interior F), IsConnectedSkew Y ∧
      η.period.toNat ≤ span Y ∧
      MarkWindows (SkewGluing.normalize η.E) (SkewGluing.normalize Y) 0 (span η.E) η.width)
    (hC2 : 2 ≤ C.card)
    (hdisc : SkewAreaInduction.HasDiscreteInterior C)
    (hne : (SkewRibbonPeriod.interior C).Nonempty) :
    centralInfinity (η.period.toNat + η.width)
      ((((headWin hHT η.period.toNat η.width 1 - headWin hFT η.period.toNat η.width 1) *ᵥ
        tdVec η.width d hd (gapRow η.width (centralNativeCellProduct η))) i)) < 1 := by
  obtain ⟨s, t, hph⟩ := hη.exists_phases
  have hE : IsConnectedSkew η.E := hη.1.1.1
  have hEr : IsConnectedSkew η.rotate.E := isConnectedSkew_rotate hE
  have hηr : η.rotate.IsLegalNonempty := hη.rotate
  have hphr : η.rotate.IsPhases (η.widthZ - t) (η.widthZ - s) := hη.isPhases_rotate hph
  have hwr : η.rotate.width = η.width := MarkedInner.width_rotate η
  have hneS := phases_ne_of_mixed hη hph
  have hneR := phases_ne_of_mixed hηr hphr
  obtain ⟨IF, hIF⟩ : ∃ IF : Matrix (Fin (η.width + 1)) (Fin (η.width + 1)) CohField,
      AF.cell.window.proper.submatrix
        (strideWindow (by omega : 0 + (η.width + 1) ≤ η.period.toNat + η.width + 1))
        (strideWindow (by omega : 0 + (η.width + 1) ≤ η.period.toNat + η.width + 1)) = IF :=
    ⟨_, rfl⟩
  obtain ⟨IR, hIR⟩ : ∃ IR : Matrix (Fin (η.width + 1)) (Fin (η.width + 1)) CohField,
      AFr.cell.window.proper.submatrix
        (strideWindow (by omega : 0 + (η.width + 1) ≤ η.period.toNat + η.width + 1))
        (strideWindow (by omega : 0 + (η.width + 1) ≤ η.period.toNat + η.width + 1)) = IR :=
    ⟨_, rfl⟩
  obtain ⟨N', hgN0, hiN, tN', oN'⟩ := exists_native_read hη hph hneS rfl (coframeGauge hE) IF
  obtain ⟨O', hgO0, hiO, tO', oO'⟩ :=
    exists_native_read hηr hphr hneR hwr (coframeGauge hEr) IR
  have hgN : (N'.gauge : PowerSeries CohField) = coframeSeries η.E := by rw [hgN0]; rfl
  have hgO : (O'.gauge : PowerSeries CohField) = coframeSeries (rotate η.E) := by rw [hgO0]; rfl
  have hcF := one_table_corner_ne_zero hη hph hneS rfl N' oN'
  have iF : (let f : Fin (η.width + 1) → Fin (η.period.toNat + η.width + 1) :=
        strideWindow (by omega : 0 + (η.width + 1) ≤ η.period.toNat + η.width + 1);
      AF.cell.window.proper.submatrix f f = N'.initial) := hIF.trans hiN.symm
  have iFr : (let f : Fin (η.width + 1) → Fin (η.period.toNat + η.width + 1) :=
        strideWindow (by omega : 0 + (η.width + 1) ≤ η.period.toNat + η.width + 1);
      AFr.cell.window.proper.submatrix f f = O'.initial) := hIR.trans hiO.symm
  exact two_start_hCs_cells_exit_windows hF hH hwhole hFT hFrT hHT hHrT hp hwp hw pH pHr pF pFr AH AHr AF AFr hη hp2 hC hFe N' O' s t hph tN' oN' tO' oO' iF iFr hgN hgO hcF d hd i hwinH1 hwinF1 hC2 hdisc hne

end SkewRestorationBash
