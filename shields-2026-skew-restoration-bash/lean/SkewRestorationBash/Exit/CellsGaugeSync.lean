/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.CellsEntranceWindows

/-!
# The mate and the source have the same whole-cap prefix

For a chart `F = η.compose C` and a mate `H` of the same Schur function whose first-grid windows are
those of `a27geometry:shared-heads`, the creation coefficients of the whole caps of `H` and `F` agree
through the width `w`, and so do those of their half-turns.  This is the common cap gauge that the
run theorem (`cells_exit_matrix`, `terminal_kill_of_run`) normalizes its windows by; it was proved
inline in `two_start_hCs_cells_exit_windows`.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction
open SkewCoframeRigidity.Coframe (CohField)

/-- **Equal cap prefixes of the mate and the source.** -/
theorem cells_gauge_prefix_eq {η : MarkedInner} {H C : Diagram} {n : ℕ}
    (hH : IsConnectedSkew H) (hwhole : cellSchur (η.compose C) = cellSchur H)
    (hFT : (cellProfile (η.compose C)).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hFrT : (cellProfile (rotate (η.compose C))).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hHT : (cellProfile H).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hHrT : (cellProfile (rotate H)).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hp : 0 < η.period.toNat) (hwp : η.width < η.period.toNat)
    (hw : η.period.toNat + ((η.period.toNat + η.width) + 1) ≤ n + 1)
    (hη : η.IsLegalNonempty) (hp2 : 2 ≤ η.period) (hC : IsConnectedSkew C)
    (hwinH1 : ∃ Y ∈ edgeComponents (SkewRibbonPeriod.interior H), IsConnectedSkew Y ∧
      η.period.toNat ≤ span Y ∧
      MarkWindows (SkewGluing.normalize η.E) (SkewGluing.normalize Y) 0 (span η.E) η.width)
    (hC2 : 2 ≤ C.card) (hdisc : SkewAreaInduction.HasDiscreteInterior C)
    (hne : (SkewRibbonPeriod.interior C).Nonempty) :
    (∀ k ≤ η.width, (wholePhysicalCoframeCap (cellProfile H).2 hHT).coefficients k =
      (wholePhysicalCoframeCap (cellProfile (η.compose C)).2 hFT).coefficients k) ∧
    (∀ k ≤ η.width, (wholePhysicalCoframeCap (cellProfile (rotate H)).2 hHrT).coefficients k =
      (wholePhysicalCoframeCap (cellProfile (rotate (η.compose C))).2 hFrT).coefficients k) := by
  have hF : IsConnectedSkew (η.compose C) := hη.1.isConnectedSkew_compose hC
  obtain ⟨YH0, hYH0, -, -, -, -, -, -, hallH, -⟩ :=
    pure_cell_synchronization_of_discrete hη.1 hp2 hC hC2 hdisc hne hH hwhole.symm
  obtain ⟨YH1, hYH1, -, hYH1sp, hMH1⟩ := hwinH1
  have hwinH := windows_all_of_one hH hYH1
    (fun W hW hsp => (hallH W hW hsp).trans (hallH YH1 hYH1 hYH1sp).symm) hMH1
  have hwwn : η.width ≤ n := by omega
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
    have h3 := (component_coframe_of_windows hη.1 (hwinH Y0 hY0 hY0c (by omega)) k hk).2
    exact h1.trans (h2.symm.trans h3)
  have hFpre : ∀ k ≤ η.width, (cellPhysicalCoframe (η.compose C)).coeff k =
      (cellPhysicalCoframe η.E).coeff k ∧ (cellPhysicalCoframe (rotate (η.compose C))).coeff k =
      (cellPhysicalCoframe (rotate η.E)).coeff k := fun k hk =>
    compose_coframe_prefix hη.1 hp2 hC (by omega)
  refine ⟨fun k hk => ?_, fun k hk => ?_⟩
  · rw [whole_cap_coefficients_eq hHT, whole_cap_coefficients_eq hFT,
      cells_creation_coeff_eq_cellCoframe hH hHT hwwn hk,
      cells_creation_coeff_eq_cellCoframe hF hFT hwwn hk, hsyncH k hk, (hFpre k hk).1]
  · rw [whole_cap_coefficients_eq hHrT, whole_cap_coefficients_eq hFrT,
      cells_creation_coeff_eq_cellCoframe (isConnectedSkew_rotate hH) hHrT hwwn hk,
      cells_creation_coeff_eq_cellCoframe (isConnectedSkew_rotate hF) hFrT hwwn hk, hsyncHr k hk,
      (hFpre k hk).2]

/-- The same statement for the creation coefficients of the wholes, which is the form
`terminal_kill_of_run` takes. -/
theorem cells_creation_prefix_eq {η : MarkedInner} {H C : Diagram} {n : ℕ}
    (hH : IsConnectedSkew H) (hwhole : cellSchur (η.compose C) = cellSchur H)
    (hFT : (cellProfile (η.compose C)).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hFrT : (cellProfile (rotate (η.compose C))).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hHT : (cellProfile H).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hHrT : (cellProfile (rotate H)).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hp : 0 < η.period.toNat) (hwp : η.width < η.period.toNat)
    (hw : η.period.toNat + ((η.period.toNat + η.width) + 1) ≤ n + 1)
    (hη : η.IsLegalNonempty) (hp2 : 2 ≤ η.period) (hC : IsConnectedSkew C)
    (hwinH1 : ∃ Y ∈ edgeComponents (SkewRibbonPeriod.interior H), IsConnectedSkew Y ∧
      η.period.toNat ≤ span Y ∧
      MarkWindows (SkewGluing.normalize η.E) (SkewGluing.normalize Y) 0 (span η.E) η.width)
    (hC2 : 2 ≤ C.card) (hdisc : SkewAreaInduction.HasDiscreteInterior C)
    (hne : (SkewRibbonPeriod.interior C).Nonempty) :
    (∀ k ≤ η.width, wholeCreationCoefficients (cellProfile H).2 hHT k =
      wholeCreationCoefficients (cellProfile (η.compose C)).2 hFT k) := by
  intro k hk
  have := (cells_gauge_prefix_eq hH hwhole hFT hFrT hHT hHrT hp hwp hw hη hp2 hC hwinH1 hC2 hdisc
    hne).1 k hk
  rwa [whole_cap_coefficients_eq hHT, whole_cap_coefficients_eq hFT] at this

end SkewRestorationBash
