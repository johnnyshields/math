/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-tensor/lean/SkewRestorationTensor/LemCellProved.lean (cited tensor)
import SkewRestorationTensor.CellStartAdmission
import SkewRestorationTensor.CellTraceAdmission
import SkewRestorationTensor.RestorationAssemblyN1
import SkewRestorationClock.Domino.RibbonInterior
import SkewRestorationClock.Probes.ParentCutsRows

/-!
# The cell case: a legal mark on the common window

Formalizes `lem:cell` of `shields-2026-skew-restoration-tensor.tex` (`subsec:cell`): if all large
components of the mate are cell components and `w > 0`, the common window `K` admits a legal mark
of pitch `p`.

The one- and two-start branches use the projected comparisons of `CellStartAdmission`.
For two free first heads, `CellTraceAdmission` closes the actual run at the first stop.
In all cases the admitted mark is transported onto the literal common window.

Sorry-free.
-/

namespace SkewRestorationTensor

open SkewGluing SkewRestorationClock SkewRestorationClock.Words SkewRestorationClock.Windows
  SkewRestorationClock.Operators SkewRestorationClock.Ribbon SkewRestorationClock.Grid

/-- **`lem:cell`.**  For a nonribbon proper legal chart source of pitch `p` and width `w > 0`
whose Schur mate has only cell components among its large components, the common window `K`
carries a legal mark of pitch `p` and width `w`. -/
theorem lemCellMark_proved : LemCellMark := by
  classical
  intro r₁ r₂ p P₁ P₂ hS χ hχ hch hp hD hw hcells K _ _ hcc
  have hχp : IsProperLegalOfPitch χ p := ⟨hχ, hp⟩
  by_cases hstarts : (∃ l, LargeComp P₂ p χ.ω.width 1 l) ∨
      ∃ a l, LargeComp P₂ p χ.ω.width a l ∧ a + l = span χ.D - 1
  · exact CellAdmission.legal_mark_on_of_first_start hχp hch hS hcells K hcc hstarts
  have hidx : r₁ + 1 = r₂ + 1 := Probes.profile_index_eq P₁ P₂ hS
  obtain rfl : r₁ = r₂ := by omega
  obtain ⟨t, ht⟩ := hch
  obtain ⟨hP, _, hM, hp₂, hw₂⟩ := hχp.span_data ⟨t, ht⟩
  obtain ⟨A, B, h0, C, hC, hassoc, hs, hl⟩ := Domino.chart_mate_posComp_of_not_ribbon hχp ht hS hD
  have hlen := hcells A B h0 hl
  have hCc : IsConnectedSkew C :=
    CornerGluing.isConnectedSkew_component (CornerGluing.IsSkew.interior hχ.1.1) hC
  have hsC : span C = 1 := by
    change B - A = span C * p + χ.ω.width at hs
    exact Nat.eq_of_mul_eq_mul_right (by omega) (show span C * p = 1 * p by omega)
  obtain ⟨d, hd⟩ := MarkedInner.eq_singleton_of_span_one hCc hsC
  have ha : Associated (compProfile h0).schur (cellSchur χ.ω.E) := by
    rw [hd, MarkedInner.compose_singleton', cellSchur_translate] at hassoc
    exact hassoc
  obtain ⟨S, hSK⟩ := hcc A B h0 hl
  have hr := S.O₂.r_pos
  let hQ := S.O₂.flags.comp 0 hr
  let Q := compProfile hQ
  have hcell : S.cellOf 1 = Q.cells := by
    simp only [Setting.cellOf, hr, dite_true, Q]
  have hlenQ : S.O₂.e 0 - S.O₂.a 1 = p + χ.ω.width := by
    have he : S.O₂.e 0 = S.O₂.a 1 + (B - A) := S.O₂.e_eq 0 hr
    rw [he, Nat.add_sub_cancel_left]
    exact hlen
  have hQspan : Prof.span Q = p + χ.ω.width := (span_compProfile hQ).trans hlenQ
  have hwin : WindowsAgree p Q.cells P₂.cells :=
    Cell.compWindows_of_chart hS hχ ⟨t, ht⟩ hp rfl hM hp₂ hw₂ rfl hP hQ
      (by change p ≤ S.O₂.e 0 - S.O₂.a 1; omega) hlenQ
  have hQSchur : Q.schur = cellSchur χ.ω.E := by
    obtain ⟨ε, he⟩ := Windows.compProfile_schur_occ S.O₂ hr
    have hu : IsUnit (((ε : ℤ) : Lambda)) := (Units.isUnit ε).map (Int.castRingHom Lambda)
    rw [← cellSchur_cells Q]
    apply cellSchur_eq_of_associated Q.isConnectedSkew_cells hχ.2.2.2.1.1
    rw [cellSchur_cells Q, show Q.schur = _ from he]
    exact (associated_unit_mul_left _ _ hu).trans ha
  have hlarge := Grid.exists_largeComp_of_chart_mate hχp ⟨t, ht⟩ hD
    (show cellSchur P₂.cells = cellSchur P₁.cells by simpa only [cellSchur_cells] using hS.symm)
    P₂ (v := 0) SkewGluing.translate_zero.symm
  obtain ⟨η, hη, hηE, hηp, hηw⟩ :=
    cell_mark_of_two_free_firsts Q hχp ⟨t, ht⟩ hS hw hQspan hwin hQSchur hcells hlarge hstarts
  obtain ⟨u, hu⟩ := hSK 1 le_rfl hr
  refine legalMarkOn_of_admits (u := u) ?_
  rw [← hu, hcell]
  exact ⟨η, hη, hηp, hηw, 0, by rw [hηE, SkewGluing.translate_zero]⟩

/-- Apply `lem:cell` to the literal common window and transport the resulting mark to any
occurrence in a supplied setting. The head-layout comparison consumes this occurrence form. -/
theorem cell_admission_from_literal : Grid.PropAdmission := by
  intro F χ p hχ hF hD hw r P H u hu hS cells A B h0 hl S k hk1 hk2
  have hch := Cell.isChartOf_cells hF P u hu
  obtain ⟨hspF, _, hM, hp, hwp⟩ := hχ.span_data hch
  obtain ⟨K, hK, hKspan, hall⟩ := nonribbon_common_inner_of_charts hS.symm hχ.1 hch hχ.2
    (fun A' B' h' hl' S' k' hk1' hk2' hgt => by
      have hs := S'.span_cellOf k' hk2'
      have hlen := cells A' B' h' hl'
      simp only [ite_eq_right (show k' ≠ 0 by omega)] at hs
      omega)
  have hcommon : CommonCells P H p χ.ω.width K := by
    intro A' B' h' hl'
    obtain ⟨S', _, _, h⟩ := hall A' B' h' hl'
    refine ⟨S', fun k' hk1' hk2' => (h k' hk1' hk2').1 ?_⟩
    exact ((S'.span_cellOf k' hk2').trans
      (ite_eq_right (show k' ≠ 0 by omega))).trans (cells A' B' h' hl')
  obtain ⟨η, hη, hηK, hηp, hηw⟩ :=
    lemCellMark_proved hS.symm hχ.1 hch hχ.2 hD hw cells K hK hKspan hcommon
  obtain ⟨S', _, hWin, hK'⟩ := hall A B h0 hl
  have hr : 1 ≤ S'.O₂.r := S'.O₂.r_pos
  have hsp : span (S'.cellOf 1) = p + χ.ω.width :=
    ((S'.span_cellOf 1 hr).trans (ite_eq_right (by decide))).trans (cells A B h0 hl)
  obtain ⟨v, hv⟩ := (hK' 1 le_rfl hr).1 hsp
  have hWinK : WindowsAgree p K H.cells := by
    have h := hWin 1 hr
    rw [hv] at h
    exact (windowsAgree_translate_self hK.2.1 v p).symm.trans h
  obtain ⟨i, rfl⟩ : ∃ i, k = i + 1 := ⟨k - 1, by omega⟩
  have hi : i < S.O₂.r := by omega
  let hQ := S.O₂.flags.comp i hi
  let Q := compProfile hQ
  have hQcell : S.cellOf (i + 1) = Q.cells := by
    simp only [Setting.cellOf, dite_eq_left hi, Q]
  have hQspan : span Q.cells = p + χ.ω.width :=
    (congrArg span hQcell.symm).trans
      (((S.span_cellOf (i + 1) hk2).trans (ite_eq_right (by omega))).trans (cells A B h0 hl))
  have hlen : S.O₂.e i - S.O₂.a (i + 1) = p + χ.ω.width := by
    have he := S.O₂.e_eq i hi
    have hc := cells A B h0 hl
    omega
  have hWinQ : WindowsAgree p Q.cells H.cells :=
    Cell.compWindows_of_chart hS.symm hχ.1 hch hχ.2 rfl hM hp hwp rfl hspF hQ
      (by omega) hlen
  obtain ⟨t, ht⟩ := eq_translate_of_windowsAgree hK Q.isConnectedSkew_cells hwp hKspan hQspan
    hWinK hWinQ
  refine ⟨η, hη, hηp, hηw, -t, ?_⟩
  rw [hQcell, ht, SkewGluing.translate_translate, neg_add_cancel,
    SkewGluing.translate_zero, hηK]

end SkewRestorationTensor
