/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.CellsEntranceMate
import SkewRestorationBash.Exit.CellsComponentWindows
import SkewRestorationBash.Exit.CellsWindowsRotate
import SkewRestorationBash.Exit.CellsSourceGauge

/-!
# The mate entrance with the component facts from the shared end windows

`two_start_hCs_cells_exit_mate` with the head words and coframe prefixes of the interior components
derived from the end windows of `a27geometry:shared-heads`, and the whole-cap prefixes of the mate and
the source from the source's first coframe window and the mate's synchronization with the original
cells.
-/

namespace SkewRestorationBash

open scoped Matrix WithZero
open SkewGluing SkewAreaInduction
open SkewCoframeRigidity.Coframe (CohField topQuotientOf cohLetters)

set_option maxHeartbeats 1600000 in
theorem two_start_hCs_cells_exit_windows {η : MarkedInner}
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
    (N' O' : H8NativeRead η.width)
    (s t : ℤ)
    (hph : η.IsPhases s t)
    (tN' : NativeZeroTable η s t N')
    (oN' : NativeOneTable η s t N')
    (tO' : NativeZeroTable η.rotate (η.widthZ - t) (η.widthZ - s) O')
    (oO' : NativeOneTable η.rotate (η.widthZ - t) (η.widthZ - s) O')
    (iF : let f : Fin (η.width + 1) → Fin (η.period.toNat + η.width + 1) :=
        strideWindow (by omega : 0 + (η.width + 1) ≤ η.period.toNat + η.width + 1);
      AF.cell.window.proper.submatrix f f = N'.initial)
    (iFr : let f : Fin (η.width + 1) → Fin (η.period.toNat + η.width + 1) :=
        strideWindow (by omega : 0 + (η.width + 1) ≤ η.period.toNat + η.width + 1);
      AFr.cell.window.proper.submatrix f f = O'.initial)
    (hgN : (N'.gauge : PowerSeries CohField) = coframeSeries η.E)
    (hgO : (O'.gauge : PowerSeries CohField) = coframeSeries (rotate η.E))
    (hcF : N'.one.physicalInverse 0 (Fin.last η.width) ≠ 0)
    (d : ℕ)
    (hd : d < η.width + 1)
    (i : Fin (η.width + 1))
    (hwinH1 : ∃ Y ∈ edgeComponents (SkewRibbonPeriod.interior H), IsConnectedSkew Y ∧
      η.period.toNat ≤ span Y ∧
      MarkWindows (SkewGluing.normalize η.E) (SkewGluing.normalize Y) 0 (span η.E) η.width)
    (hwinF1 : ∃ Y ∈ edgeComponents (SkewRibbonPeriod.interior F), IsConnectedSkew Y ∧
      η.period.toNat ≤ span Y ∧
      MarkWindows (SkewGluing.normalize η.E) (SkewGluing.normalize Y) 0 (span η.E) η.width)
    (hC2 : 2 ≤ C.card) (hdisc : SkewAreaInduction.HasDiscreteInterior C)
    (hne : (SkewRibbonPeriod.interior C).Nonempty) :
    centralInfinity (η.period.toNat + η.width)
      ((((headWin hHT η.period.toNat η.width 1 - headWin hFT η.period.toNat η.width 1) *ᵥ
        tdVec η.width d hd (gapRow η.width (centralNativeCellProduct η))) i)) < 1 := by
  subst hFe
  obtain ⟨YH0, hYH0, -, -, -, -, -, -, hallH, -⟩ :=
    pure_cell_synchronization_of_discrete hη.1 hp2 hC hC2 hdisc hne hH hwhole.symm
  obtain ⟨YF0, hYF0, -, -, -, -, -, -, hallF, -⟩ :=
    pure_cell_synchronization_of_discrete hη.1 hp2 hC hC2 hdisc hne hF rfl
  obtain ⟨YH1, hYH1, -, hYH1sp, hMH1⟩ := hwinH1
  obtain ⟨YF1, hYF1, -, hYF1sp, hMF1⟩ := hwinF1
  have hwinH := windows_all_of_one hH hYH1
    (fun W hW hsp => (hallH W hW hsp).trans (hallH YH1 hYH1 hYH1sp).symm) hMH1
  have hwinF := windows_all_of_one hF hYF1
    (fun W hW hsp => (hallF W hW hsp).trans (hallF YF1 hYF1 hYF1sp).symm) hMF1
  have hwinHr := windows_comps_rotate hH hwinH
  have hwinFr := windows_comps_rotate hF hwinF
  have hwp' := hwp
  have gF : ∀ k ≤ η.width, (wholePhysicalCoframeCap (cellProfile (η.compose C)).2 hFT).coefficients k =
      PowerSeries.coeff k (N'.gauge : PowerSeries CohField) := by
    intro k hk
    rw [hgN]
    exact whole_cap_prefix_coframeSeries hη.1 hp2 hC hFT (by omega) hwp k hk
  have gFr : ∀ k ≤ η.width,
      (wholePhysicalCoframeCap (cellProfile (rotate (η.compose C))).2 hFrT).coefficients k =
        PowerSeries.coeff k (O'.gauge : PowerSeries CohField) := by
    intro k hk
    rw [hgO]
    exact whole_cap_prefix_coframeSeries_rotate hη.1 hp2 hC hFrT (by omega) hwp k hk
  have hTF : (N'.gauge : PowerSeries CohField) * (O'.gauge : PowerSeries CohField) =
      centralNativeCellProduct η := by
    rw [hgN, hgO]; exact coframeSeries_product η
  have hwn : η.width ≤ n := by omega
  have hE : IsConnectedSkew η.E := hη.1.1.1
  have hEr : IsConnectedSkew η.rotate.E := isConnectedSkew_rotate hE
  have hwr : η.rotate.width = η.width := MarkedInner.width_rotate η
  have hlegr : η.rotate.IsLegal := MarkedInner.isLegal_rotate hη.1
  obtain ⟨Y0, hY0, -, hY0span, hcutL, hcutR, hyL, hyR, -, -⟩ :=
    pure_cell_synchronization_of_discrete hη.1 hp2 hC hC2 hdisc hne hH hwhole.symm
  obtain ⟨hpH, -, -⟩ := pure_cell_original_end_heights hη.1 hp2 hC
    (two_le_span_of_two_le_card hC hC2) hH hwhole.symm
  have hY0c : IsConnectedSkew Y0 :=
    isConnectedSkew_component (CornerGluing.IsSkew.interior hH.1) hY0
  have hlcut : HasPhysicalSquareCutBefore H η.period.toNat :=
    nativeCut_of_hwd_pred hH hp hpH hcutL
  have hrcut : HasPhysicalSquareCutBefore (rotate H) η.period.toNat :=
    nativeCut_of_hwd_pred (isConnectedSkew_rotate hH) hp (by rwa [span_rotate]) hcutR
  have hsyncH : ∀ k ≤ η.width,
      (cellPhysicalCoframe H).coeff k = (cellPhysicalCoframe η.E).coeff k := by
    intro k hk
    have h1 := physical_coframe_coeff_eq_before_cut (profileBetaDiagram_connected _) hlcut
      (show k < η.period.toNat by omega)
    have h2 := hyL k (show k < η.period.toNat by omega)
    have h3 := (component_coframe_of_windows hη.1 (hwinH Y0 hY0 hY0c (by omega)) k hk).1
    exact h1.trans (h2.symm.trans h3)
  have hsyncHr : ∀ k ≤ η.width,
      (cellPhysicalCoframe (rotate H)).coeff k = (cellPhysicalCoframe (rotate η.E)).coeff k := by
    intro k hk
    have h1 := physical_coframe_coeff_eq_before_cut (profileBetaDiagram_connected _) hrcut
      (show k < η.period.toNat by omega)
    have h2 := hyR k (show k < η.period.toNat by omega)
    have hY0r : IsConnectedSkew (rotate Y0) := isConnectedSkew_rotate hY0c
    have h3 := (component_coframe_of_windows hη.1 (hwinH Y0 hY0 hY0c (by omega)) k hk).2
    exact h1.trans (h2.symm.trans h3)
  have hwordsH : ∀ Y ∈ edgeComponents (SkewRibbonPeriod.interior H), IsConnectedSkew Y →
      η.period.toNat ≤ span Y → ∀ x : ℤ, 0 ≤ x → x ≤ η.widthZ →
        Xw Y x = Xw η.E x ∧ Yw Y x = Yw η.E x :=
    fun Y hY hYc hsp x h0 h1 => component_words_of_windows hE hYc (hwinH Y hY hYc hsp) h0 h1
  have hYEH' := hwordsH
  have hYEF' : ∀ Y ∈ edgeComponents (SkewRibbonPeriod.interior (η.compose C)), IsConnectedSkew Y →
      η.period.toNat ≤ span Y → ∀ x : ℤ, 0 ≤ x → x ≤ η.widthZ →
        Xw Y x = Xw η.E x ∧ Yw Y x = Yw η.E x :=
    fun Y hY hYc hsp x h0 h1 => component_words_of_windows hE hYc (hwinF Y hY hYc hsp) h0 h1
  have hYEHr' : ∀ Y ∈ edgeComponents (SkewRibbonPeriod.interior (rotate H)), IsConnectedSkew Y →
      η.period.toNat ≤ span Y → ∀ x : ℤ, 0 ≤ x → x ≤ η.rotate.widthZ →
        Xw Y x = Xw η.rotate.E x ∧ Yw Y x = Yw η.rotate.E x :=
    fun Y hY hYc hsp x h0 h1 => component_words_of_windows hEr hYc (hwinHr Y hY hYc hsp) h0 h1
  have hYEFr' : ∀ Y ∈ edgeComponents (SkewRibbonPeriod.interior (rotate (η.compose C))),
      IsConnectedSkew Y → η.period.toNat ≤ span Y → ∀ x : ℤ, 0 ≤ x → x ≤ η.rotate.widthZ →
        Xw Y x = Xw η.rotate.E x ∧ Yw Y x = Yw η.rotate.E x :=
    fun Y hY hYc hsp x h0 h1 => component_words_of_windows hEr hYc (hwinFr Y hY hYc hsp) h0 h1
  have hFpre : ∀ k ≤ η.width, (cellPhysicalCoframe (η.compose C)).coeff k =
      (cellPhysicalCoframe η.E).coeff k ∧ (cellPhysicalCoframe (rotate (η.compose C))).coeff k =
      (cellPhysicalCoframe (rotate η.E)).coeff k := fun k hk =>
    compose_coframe_prefix hη.1 hp2 hC (by omega)
  have hYDH' : ∀ Y ∈ edgeComponents (SkewRibbonPeriod.interior H), IsConnectedSkew Y →
      η.period.toNat ≤ span Y → ∀ k ≤ η.width,
        (cellPhysicalCoframe H).coeff k = (cellPhysicalCoframe Y).coeff k :=
    fun Y hY hYc hsp k hk => (hsyncH k hk).trans
      (component_coframe_of_windows hη.1 (hwinH Y hY hYc hsp) k hk).1.symm
  have hYDF' : ∀ Y ∈ edgeComponents (SkewRibbonPeriod.interior (η.compose C)),
      IsConnectedSkew Y → η.period.toNat ≤ span Y → ∀ k ≤ η.width,
        (cellPhysicalCoframe (η.compose C)).coeff k = (cellPhysicalCoframe Y).coeff k :=
    fun Y hY hYc hsp k hk => (hFpre k hk).1.trans
      (component_coframe_of_windows hη.1 (hwinF Y hY hYc hsp) k hk).1.symm
  have hYDHr' : ∀ Y ∈ edgeComponents (SkewRibbonPeriod.interior (rotate H)), IsConnectedSkew Y →
      η.period.toNat ≤ span Y → ∀ k ≤ η.width,
        (cellPhysicalCoframe (rotate H)).coeff k = (cellPhysicalCoframe Y).coeff k :=
    fun Y hY hYc hsp k hk => (hsyncHr k hk).trans
      (by
        have := (component_coframe_of_windows hlegr (hwinHr Y hY hYc hsp) k (by omega)).1
        exact this.symm)
  have hYDFr' : ∀ Y ∈ edgeComponents (SkewRibbonPeriod.interior (rotate (η.compose C))),
      IsConnectedSkew Y → η.period.toNat ≤ span Y → ∀ k ≤ η.width,
        (cellPhysicalCoframe (rotate (η.compose C))).coeff k = (cellPhysicalCoframe Y).coeff k :=
    fun Y hY hYc hsp k hk => (hFpre k hk).2.trans
      (by
        have := (component_coframe_of_windows hlegr (hwinFr Y hY hYc hsp) k (by omega)).1
        exact this.symm)
  have cHF' : ∀ k ≤ η.width, (wholePhysicalCoframeCap (cellProfile H).2 hHT).coefficients k =
      (wholePhysicalCoframeCap (cellProfile (η.compose C)).2 hFT).coefficients k := by
    intro k hk
    rw [whole_cap_coefficients_eq hHT, whole_cap_coefficients_eq hFT,
      cells_creation_coeff_eq_cellCoframe hH hHT hwn hk, cells_creation_coeff_eq_cellCoframe hF hFT hwn hk,
      hsyncH k hk, (hFpre k hk).1]
  have cHFr' : ∀ k ≤ η.width, (wholePhysicalCoframeCap (cellProfile (rotate H)).2 hHrT).coefficients k =
      (wholePhysicalCoframeCap (cellProfile (rotate (η.compose C))).2 hFrT).coefficients k := by
    intro k hk
    rw [whole_cap_coefficients_eq hHrT, whole_cap_coefficients_eq hFrT,
      cells_creation_coeff_eq_cellCoframe (isConnectedSkew_rotate hH) hHrT hwn hk,
      cells_creation_coeff_eq_cellCoframe (isConnectedSkew_rotate hF) hFrT hwn hk, hsyncHr k hk,
      (hFpre k hk).2]
  exact two_start_hCs_cells_exit_mate hF hH hwhole hFT hFrT hHT hHrT hp hwp hw pH pHr pF pFr AH AHr AF AFr hη hp2 hC rfl N' O' s t hph tN' oN' tO' oO' iF iFr gF gFr (cHF') (cHFr') hTF (hYEH') (hYEHr') (hYDH') (hYDHr') (hYEF') (hYEFr') (hYDF') (hYDFr') hcF d hd i

end SkewRestorationBash
