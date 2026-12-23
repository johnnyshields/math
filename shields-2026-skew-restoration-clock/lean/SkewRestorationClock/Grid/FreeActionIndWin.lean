/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Grid.FreeActionIndLarge

/-!
# `lem:free-action` for a free head `a ∈ {1, t}` with the windows of the mate as a hypothesis

Formalizes `shields-2026-skew-restoration-clock.tex`, «Compensated inputs and the last column»
(`lem:free-action`).

`lem_free_action_ind_win` is `lem_free_action_ind_large` with `MateMarkChoiceInd` replaced by its instance at
the mate: the hypothesis `WindowsAgree p χ.ω.E H ∨ WindowsAgree p χ.ω.rotate.E H`.  The windows are those of
the mark of the chart `χ`; for a mate whose own inner `K` has other windows the chart `⟨χ.D, ωK⟩` is the
chart to take (`MateMarkExists`).

Sorry-free.
-/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows
  SkewRestorationClock.Ribbon SkewRestorationClock.Words SkewRestorationClock.Strip
  SkewRestorationClock.Cell SkewRestorationClock.Compensation SkewRestorationClock.Domino
  SkewRestorationClock.Probes PowerSeries Matrix

set_option maxHeartbeats 3200000

theorem lem_free_action_ind_win (hDevL : FreeHeadDevFreeLarge) :
    ∀ n : ℕ, (∀ m < n, Ribbon.ThmPitchAt m) →
    ∀ (F : Diagram) (χ : Chart) (p : ℕ), IsProperLegalOfPitch χ p → χ.IsChartOf F →
      F.card = n → ¬ IsRibbon χ.D → ∀ H : Diagram, IsConnectedSkew H → cellSchur H = cellSchur F →
      (WindowsAgree p χ.ω.E H ∨ WindowsAgree p χ.ω.rotate.E H) →
      ∀ {r : ℕ} (PH : Profile (r + 1)) (v : ℤ × ℤ), H = translate v PH.cells →
      (∃ a₀ l, LargeComp PH p χ.ω.width a₀ l) →
      ∀ a : ℕ, (a = 1 ∨ ∃ a₀, LargeComp PH p χ.ω.width a₀ a) →
        (∀ a₀ l, LargeMateComp H p χ.ω.width a₀ l → ¬ (a₀ ≤ a ∧ a ≤ a₀ + l)) →
        FreeHeadAction PH p (span χ.D) a χ.ω.width ∧
        ((WindowsAgree p χ.ω.E PH.cells ∧ FreeNative PH χ.ω p (span χ.D) a) ∨
          (WindowsAgree p χ.ω.rotate.E PH.cells ∧ FreeNative PH χ.ω.rotate p (span χ.D) a)) := by
  classical
  intro n ih F χ p hχ hF hcardn hD H hH hS hMCn r PH v hHv hlarge a ha hfreeM
  obtain ⟨m, PF, u, hu⟩ := exists_profile_succ_of_chart hχ hF hD
  have hS' : PF.schur = PH.schur := by
    have h1 : cellSchur H = PH.schur := by rw [hHv, cellSchur_translate, cellSchur_cells]
    have h2 : cellSchur F = PF.schur := by rw [hu, cellSchur_translate, cellSchur_cells]
    rw [← h1, ← h2]; exact hS.symm
  have hm : m + 1 = r + 1 := profile_index_eq PF PH hS'
  obtain rfl : m = r := by omega
  have hch0 := Cell.isChartOf_cells hF PF u hu
  obtain ⟨v', hv'⟩ := hch0
  have hch : χ.IsChartOf PF.cells := ⟨v', hv'⟩
  have hcard : PF.cells.card = n := by rw [← hcardn, hu, card_translate]
  have hper : χ.period = p := hχ.2
  have hIH' : ∀ (A B : ℕ) (h0 : IsPosComp (profRows PH, profCols PH) A B), p ≤ B - A →
      ∀ (S : Setting p χ.ω.width (B - A) (compProfile h0).schur PF PH) (k : ℕ), 1 ≤ k →
      k ≤ S.O₂.r → p + χ.ω.width < span (S.cellOf k) →
      ∃ χ' : Chart, χ'.IsProperLegal ∧ χ'.period = p ∧ χ'.ω.width = χ.ω.width ∧
        χ'.IsChartOf (S.cellOf k) :=
    fun A B h0 hl S k hk1 hk2 hsp => hIH_of_thmPitch hS' hχ hv' rfl h0 hl (hcard ▸ ih) S k hk1
      hk2 hsp
  obtain ⟨hspF, -, hM2, hp2, hwp⟩ := IsProperLegalOfPitch.span_data hχ hch
  have hp0 : 0 < p := by omega
  have hspP₁ : Prof.span PF = span χ.D * p + χ.ω.width := by
    exact (Prof.span_cells (P := PF)).symm.trans hspF
  have hspP : Prof.span PH = span χ.D * p + χ.ω.width :=
    (span_eq_of_schur_eq' PH PF hS'.symm).trans hspP₁
  -- the windows of the mate
  have hwinH : WindowsAgree p χ.ω.E PH.cells ∨ WindowsAgree p χ.ω.rotate.E PH.cells := by
    have hne : H.Nonempty := hH.2.1
    have tr : ∀ {Y : Diagram}, WindowsAgree p Y H → WindowsAgree p Y PH.cells := by
      intro Y hY
      have := windowsAgree_translate_right (Y := Y) hne (-v) hY
      rw [hHv, translate_translate_eq, neg_add_cancel, SkewGluing.translate_zero] at this
      exact this
    exact hMCn.imp tr tr
  have hwin : WindowsAgree p χ.ω.E PH.cells ∨
      (WindowsAgree p χ.ω.rotate.E PH.cells ∧ WindowsAgree p χ.ω.E PH.rotate.cells) := by
    rcases hwinH with hw | hw
    · exact Or.inl hw
    · exact Or.inr ⟨hw, (windowsAgree_rotate_iff hχ.1 PH).1 hw⟩
  have hω : χ.ω.IsLegal := hχ.1.2.2.2
  have hωp : χ.ω.period = (p : ℤ) := by rw [← hper]; rfl
  have hKspan : span χ.ω.E = p + χ.ω.width := by
    have hspE : (span χ.ω.E : ℤ) = χ.ω.period + χ.ω.width := hω.1.span_eq
    rw [hωp] at hspE
    exact_mod_cast hspE
  have hlegR : χ.ω.rotate.IsLegal := MarkedInner.isLegal_rotate hω
  have hperR : χ.ω.rotate.period = (p : ℤ) := (MarkedInner.period_rotate _).trans hωp
  have hKspanR : span χ.ω.rotate.E = p + χ.ω.width := by
    have hspE : (span χ.ω.rotate.E : ℤ) = χ.ω.rotate.period + χ.ω.rotate.width :=
      hlegR.1.span_eq
    rw [hperR, MarkedInner.width_rotate] at hspE
    exact_mod_cast hspE
  have hMark : ∃ ωK : MarkedInner, ωK.IsLegal ∧ ωK.period = (p : ℤ) ∧ span ωK.E = p + χ.ω.width ∧
      WindowsAgree p ωK.E PH.cells := by
    rcases hwinH with hw | hw
    · exact ⟨χ.ω, hω, hωp, hKspan, hw⟩
    · exact ⟨χ.ω.rotate, hlegR, hperR, hKspanR, hw⟩
  obtain ⟨ωK, hωK, hperK, hKsp, hKwin⟩ := hMark
  -- the large component and the head
  have hfree : ∀ a₀ l, LargeComp PH p χ.ω.width a₀ l → ¬ (a₀ ≤ a ∧ a ≤ a₀ + l) := by
    rintro a₀ l ⟨A', B', h0', hl', hA', hB'⟩
    exact hfreeM a₀ l ⟨_, PH, v, hHv, A', B', h0', hl', hA', hB'⟩
  have hcomp : ∃ A B : ℕ, ∃ (_ : IsPosComp (profRows PH, profCols PH) A B), p ≤ B - A ∧
      (a = 1 ∨ a * p + χ.ω.width = B - A) ∧ 1 ≤ a ∧ a < span χ.D := by
    rcases ha with rfl | ⟨a₀, A, B, h0, hl, hA, hB⟩
    · obtain ⟨a₁, l₁, A, B, h0, hl, -, -⟩ := hlarge
      exact ⟨A, B, h0, hl, Or.inl rfl, le_rfl, by omega⟩
    · have hlt := largeComp_end_lt hp0 hspP ⟨A, B, h0, hl, hA, hB⟩
      have e : (a₀ + a) * p = a₀ * p + a * p := by ring
      have ha1 : 1 ≤ a := by
        by_contra hcon
        have ha0 : a = 0 := by omega
        have : a * p = 0 := by rw [ha0, zero_mul]
        omega
      exact ⟨A, B, h0, hl, Or.inr (by omega), ha1, by omega⟩
  obtain ⟨A, B, h0, hl, ha', ha1, haM⟩ := hcomp
  refine ⟨lem_free_action_all hS' hχ.1 hch hper rfl rfl h0 hl ha' hIH' hwin hfree, ?_⟩
  have hcuts := freeHeadCuts_chart_source hS' hχ.1 hch hper rfl rfl ⟨A, B, h0, hl⟩ hIH' hωK hperK
    hKsp hKwin
  have hnc : ¬ ∃ a₁ l, LargeComp PH p χ.ω.width a₁ l ∧ a₁ ≤ a ∧ a ≤ a₁ + l := by
    rintro ⟨a₁, l, hl1, h3, h4⟩
    exact hfree a₁ l hl1 ⟨h3, h4⟩
  obtain ⟨c1, c2⟩ := hcuts a haM.le hnc
  obtain ⟨cs, s, t, R, C, hb, hI, hT'⟩ := capIdentification_of_mark (M := span χ.D) hωK hperK hKsp
    hp2 PH.isConnectedSkew_cells ((Prof.span_cells (P := PH)).trans hspP) (by omega) hKwin
  have hdev := hDevL n ih F χ p hχ hF hcardn hD H hH hS a ha1 haM hfreeM PH v hHv ha hspP cs s t R C
    hb hI hT' c1 c2
  exact lem_free_action_native_closed hS' hχ.1 hch hper rfl rfl h0 hl ha' hIH' hwin hfree hdev

/-- **`lem:free-action`, first sentence and `FreeNative`, in the turned read of the mate**: the forward
statement for the half-turn of the mate. -/
theorem lem_free_action_ind_turned_win (hDevL : FreeHeadDevFreeLarge) :
    ∀ n : ℕ, (∀ m < n, Ribbon.ThmPitchAt m) →
    ∀ (F : Diagram) (χ : Chart) (p : ℕ), IsProperLegalOfPitch χ p → χ.IsChartOf F →
      F.card = n → ¬ IsRibbon χ.D → ∀ H : Diagram, IsConnectedSkew H → cellSchur H = cellSchur F →
      (WindowsAgree p χ.ω.E (SkewGluing.rotate H) ∨ WindowsAgree p χ.ω.rotate.E (SkewGluing.rotate H)) →
      ∀ {r : ℕ} (PH : Profile (r + 1)) (v : ℤ × ℤ), SkewGluing.rotate H = translate v PH.cells →
      (∃ a₀ l, LargeComp PH p χ.ω.width a₀ l) →
      ∀ a : ℕ, (a = 1 ∨ ∃ a₀, LargeComp PH p χ.ω.width a₀ a) →
        (∀ a₀ l, LargeMateComp (SkewGluing.rotate H) p χ.ω.width a₀ l → ¬ (a₀ ≤ a ∧ a ≤ a₀ + l)) →
        FreeHeadAction PH p (span χ.D) a χ.ω.width ∧
        ((WindowsAgree p χ.ω.E PH.cells ∧ FreeNative PH χ.ω p (span χ.D) a) ∨
          (WindowsAgree p χ.ω.rotate.E PH.cells ∧ FreeNative PH χ.ω.rotate p (span χ.D) a)) := by
  intro n ih F χ p hχ hF hcardn hD H hH hS hw r PH v hHv
  exact lem_free_action_ind_win hDevL n ih F χ p hχ hF hcardn hD (SkewGluing.rotate H)
    (SkewGluing.isConnectedSkew_rotate hH) (by rw [cellSchur_rotate]; exact hS) hw PH v hHv


end SkewRestorationClock.Grid
