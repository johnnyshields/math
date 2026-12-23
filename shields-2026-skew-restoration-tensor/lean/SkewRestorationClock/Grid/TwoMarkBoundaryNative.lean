/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Grid/TwoMarkBoundaryNative.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Grid.TwoMarkGreatestFree
import SkewRestorationClock.Grid.TwoMarkNativeReflection

/-! Native first and last internal heads from the two first-head row equalities. -/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon
  SkewRestorationClock.Windows SkewRestorationClock.Compensation SkewRestorationClock.Domino

/-- The first-head special action and the first-head row comparison settle a free boundary
head. Applying this to the turned reading and reflecting its outer witness settles the last
internal head on the original profile. -/
theorem boundary_native_of_first_rows {r p : ℕ} {PF PH : Profile (r + 1)} {χ : Chart}
    (hχ : IsProperLegalOfPitch χ p) (hch : χ.IsChartOf PF.cells) (hD : ¬ IsRibbon χ.D)
    (ih : ∀ n < PF.cells.card, Ribbon.ThmPitchAt n) (hS : PF.schur = PH.schur)
    {ω : MarkedInner} (hω : ω.IsLegal) (hper : ω.period = p) (hwid : χ.ω.width = ω.width)
    (hwin : WindowsAgree p ω.E PH.cells)
    (hdP : Cell.headDev (Prof.properPaddedInverse PH) p χ.ω.width 1 = 0)
    (hdM : Cell.headDev (antiT (Prof.properPaddedInverse PH)) p χ.ω.width 1 = 0) :
    (IsFreeForward PH p χ.ω.width 1 → FreeNative PH ω p (span χ.D) 1) ∧
    (IsFreeForward PH.rotate p χ.ω.width 1 → FreeNative PH.rotate ω.rotate p (span χ.D) 1) ∧
    (IsFreeForward PH p χ.ω.width (span χ.D - 1) →
      FreeNative PH ω p (span χ.D) (span χ.D - 1)) := by
  obtain ⟨hspanF, _, hM2, hp, hwp⟩ := hχ.span_data hch
  obtain ⟨M', hM'⟩ : ∃ M', span χ.D = M' + 1 := ⟨span χ.D - 1, by omega⟩
  have hspanF' : span PF.cells = (M' + 1) * p + χ.ω.width := by rw [hspanF, hM']
  have hsPF : Prof.span PF = span χ.D * p + χ.ω.width := Prof.span_cells.symm.trans hspanF
  have hsPH : Prof.span PH = span χ.D * p + χ.ω.width :=
    (span_eq_of_schur_eq' PH PF hS.symm).trans hsPF
  have htr (P : Profile (r + 1)) : P.cells = translate 0 P.cells := translate_zero.symm
  have first (Q : Profile (r + 1)) (hs : PF.schur = Q.schur) {μ : MarkedInner}
      (hμ : μ.IsLegal) (hμp : μ.period = p) (hμw : μ.width = χ.ω.width)
      (hwinQ : WindowsAgree p μ.E Q.cells)
      (hdev : Cell.headDev (Prof.properPaddedInverse Q) p χ.ω.width 1 = 0)
      (hf : IsFreeForward Q p χ.ω.width 1) : FreeNative Q μ p (span χ.D) 1 := by
    have hsq : Prof.span Q = span χ.D * p + μ.width :=
      (span_eq_of_schur_eq' Q PF hs.symm).trans (hsPF.trans (by rw [hμw]))
    have hsch : cellSchur Q.cells = cellSchur PF.cells := by simpa only [cellSchur_cells] using hs.symm
    obtain ⟨a, l, hL⟩ := exists_largeComp_of_chart_mate hχ hch hD hsch Q (htr Q)
    have ha := free_action_at_special_head_of_chart ih hχ hch rfl hD Q.isConnectedSkew_cells
      hsch Q (htr Q) hμ hμp hμw hwinQ hL (Or.inl rfl) hf
    have hμspan : span μ.E = p + χ.ω.width := by
      have h : (span μ.E : ℤ) = μ.period + μ.width := hμ.1.span_eq
      rw [hμp, hμw] at h
      exact_mod_cast h
    obtain ⟨⟨c0, _⟩, _, _, ⟨cM, _⟩⟩ := chart_source_end_cuts_of_lt hs hχ.1 hch hχ.2 rfl hp
      (by omega) hwp hspanF'
    obtain ⟨c1, c2⟩ := freeHeadCuts_of_chart_mate ih hχ hch rfl hD Q.isConnectedSkew_cells
      hsch Q (htr Q) hμ hμp hμspan hwinQ le_rfl (by omega) hf
    have c0' : IsCut (Prof.properPaddedInverse Q) (μ.width + 1) := by rwa [hμw]
    have cM' : IsCut (Prof.properPaddedInverse Q) (span χ.D * p) := by rwa [hM']
    have c2' : IsCut (Prof.properPaddedInverse Q) (1 * p + (μ.width + 1)) := by rwa [hμw]
    have ha' : FreeHeadActionTied Q p (span χ.D) 1 μ.width := by rwa [hμw]
    have hd' : Cell.headDev (Prof.properPaddedInverse Q) p μ.width 1 = 0 := by rwa [hμw]
    exact freeNative_of_tied_action_and_rows Q hμ hμp hp hsq hwinQ le_rfl (by omega)
      c0' cM' c1 c2' ha' hd'
  have hwinR : WindowsAgree p ω.rotate.E PH.rotate.cells := by
    obtain ⟨v, hv⟩ := rotate_mate_cells PH (htr PH)
    have h := windowsAgree_translate_right (Y := ω.rotate.E)
      (isConnectedSkew_rotate PH.isConnectedSkew_cells).2.1 (-v)
      (windowsAgree_rotate hω.1.1 PH.isConnectedSkew_cells hwin)
    rwa [hv, translate_translate_eq, neg_add_cancel, translate_zero] at h
  have hsR : PF.schur = PH.rotate.schur := by rw [Profile.schur_rotate]; exact hS
  have hωr := MarkedInner.isLegal_rotate hω
  have hωrp := (MarkedInner.period_rotate ω).trans hper
  have hωrw := (MarkedInner.width_rotate ω).trans hwid.symm
  have hdR : Cell.headDev (Prof.properPaddedInverse PH.rotate) p χ.ω.width 1 = 0 := by
    rw [headDev_rotate]; exact hdM
  have hfirstR : IsFreeForward PH.rotate p χ.ω.width 1 → FreeNative PH.rotate ω.rotate p (span χ.D) 1 :=
    first PH.rotate hsR hωr hωrp hωrw hwinR hdR
  refine ⟨first PH hS hω hper hwid.symm hwin hdP, hfirstR, ?_⟩
  intro hlast
  have hf : IsFreeForward PH.rotate p χ.ω.width 1 :=
    (isFreeForward_rotate_iff hsPH (by omega : 1 ≤ span χ.D)).2 hlast
  obtain ⟨_, ⟨_, hcut⟩, _, _⟩ := chart_source_end_cuts_of_lt hS hχ.1 hch hχ.2 rfl hp
    (by omega) hwp hspanF'
  have hsR' : Prof.span PH.rotate = span χ.D * p + ω.rotate.width := by
    rw [Domino.span_rotate_eq, hωrw]; exact hsPH
  have hcutR : IsCut (Prof.properPaddedInverse PH.rotate) (1 * p) := by
    rw [one_mul]; exact (isCut_rotate_iff PH _).2 hcut
  have h := freeNative_rotate PH.rotate hωr hωrp (by omega) hsR' hcutR (hfirstR hf)
  simpa only [Profile.rotate_rotate, MarkedInner.rotate_rotate] using h

end SkewRestorationClock.Grid
