/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Grid/FreeActionInd.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Grid.CoveredTurnedCases
import SkewRestorationClock.Grid.FreeActionNativeClosed
import SkewRestorationClock.Grid.FreeActionAll
import SkewRestorationClock.Grid.FreeActionMirrorEnd
import SkewRestorationClock.Grid.CapIdentChart
import SkewRestorationClock.Compensation.Comp2PairMarkChoice
import SkewRestorationClock.Grid.FreeActionGriddedS
import SkewRestorationClock.Grid.FreeCutsSmall

/-!
# `lem:free-action` for a free head `a ∈ {1, t}`, with the induction hypothesis of `thm:pitch`

Formalizes `shields-2026-skew-restoration-clock.tex`, «Compensated inputs and the last column»
(`lem:free-action`: "In either read, if `J_a` is free with `a = 1` or `a = t`, its principal projection
agrees on `R_0` with a native neutral projection").

`lem_free_action_ind` has the form of the consumers `FreeHeadDevFree` and `FreeHeadIsNative`: the area `n` of
the chart source `F`, the hypothesis `∀ m < n, ThmPitchAt m`, any connected Schur mate `H` of `F`, any profile
`PH` of `H`, and a head `a` outside every large interval of the mate.  It concludes

* `FreeHeadAction PH p M a w`: the first sentence (`lem_free_action_all`), and
* `FreeNative` of `a` for the mark `χ.ω` or its half-turn with the windows of the mate
  (`lem_free_action_native_closed`).

The three inputs that are statements of the paper proved elsewhere are the hypotheses `hMC`
(`MateMarkChoiceInd`, `lem:windows`), `hT` (`CoveredTurnedDevInd`) and `hZ` (`FreeZeroCornerDevInd`); the
vanishing of the row-deleted deviation `Cell.headDev` of the head is `freeHeadDevFree_of_inputs_final_ind`.  `a`
is `1` or the span of a large component of the mate; the paper's `t`, the greatest large span, is a special
case.  The source profile has the charts of the induction hypothesis (`hIH_of_thmPitch`).

Sorry-free.
-/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows
  SkewRestorationClock.Ribbon SkewRestorationClock.Words SkewRestorationClock.Strip
  SkewRestorationClock.Cell SkewRestorationClock.Compensation SkewRestorationClock.Domino
  SkewRestorationClock.Probes PowerSeries Matrix

set_option maxHeartbeats 3200000

theorem lem_free_action_ind (hMC : Compensation.MateMarkChoiceInd)
    (hT : Compensation.CoveredTurnedDevInd) (hZ : Compensation.FreeZeroCornerDevInd) :
    ∀ n : ℕ, (∀ m < n, Ribbon.ThmPitchAt m) →
    ∀ (F : Diagram) (χ : Chart) (p : ℕ), IsProperLegalOfPitch χ p → χ.IsChartOf F →
      F.card = n → ¬ IsRibbon χ.D → ∀ H : Diagram, IsConnectedSkew H → cellSchur H = cellSchur F →
      ∀ {r : ℕ} (PH : Profile (r + 1)) (v : ℤ × ℤ), H = translate v PH.cells →
      (∃ a₀ l, LargeComp PH p χ.ω.width a₀ l) →
      ∀ a : ℕ, (a = 1 ∨ ∃ a₀, LargeComp PH p χ.ω.width a₀ a) →
        (∀ a₀ l, LargeMateComp H p χ.ω.width a₀ l → ¬ (a₀ ≤ a ∧ a ≤ a₀ + l)) →
        FreeHeadAction PH p (span χ.D) a χ.ω.width ∧
        ((WindowsAgree p χ.ω.E PH.cells ∧ FreeNative PH χ.ω p (span χ.D) a) ∨
          (WindowsAgree p χ.ω.rotate.E PH.cells ∧ FreeNative PH χ.ω.rotate p (span χ.D) a)) := by
  classical
  intro n ih F χ p hχ hF hcardn hD H hH hS r PH v hHv hlarge a ha hfreeM
  have hMCn := hMC n ih F χ p hχ hF hcardn hD H hH hS
  have hDevF : FreeHeadDevFree :=
    freeHeadDevFree_of_inputs_final_ind hMC hT hZ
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
  have hdev := hDevF n ih F χ p hχ hF hcardn hD H hH hS a ha1 haM hfreeM PH v hHv hspP cs s t R C
    hb hI hT' c1 c2
  exact lem_free_action_native_closed hS' hχ.1 hch hper rfl rfl h0 hl ha' hIH' hwin hfree hdev

/-- **`lem:free-action`, second sentence, with the induction hypothesis.**  For a mate with a large
component, a mark `ωK` (the mark of the chart or its half-turn) with the windows of the mate, and `t` the
greatest large span: if `J_t` is covered in one read and the other read has a native free head `t` for the
half-turned mark, or conversely, or `J_t` is covered in both reads, both calibration ratios of the trial are
gridded through `S = t p + w`.  The native free head of the other read is a hypothesis of the implication
(`lem_free_action_gridded`). -/
theorem lem_free_action_gridded_ind (hMC : Compensation.MateMarkChoiceInd) :
    ∀ n : ℕ, (∀ m < n, Ribbon.ThmPitchAt m) →
    ∀ (F : Diagram) (χ : Chart) (p : ℕ), IsProperLegalOfPitch χ p → χ.IsChartOf F →
      F.card = n → ¬ IsRibbon χ.D → ∀ H : Diagram, IsConnectedSkew H → cellSchur H = cellSchur F →
      ∀ {r : ℕ} (PH : Profile (r + 1)) (v : ℤ × ℤ), H = translate v PH.cells →
      (∃ a₀ l, LargeComp PH p χ.ω.width a₀ l) →
      ∃ ωK : MarkedInner, ωK.IsLegal ∧ ωK.period = p ∧ span ωK.E = p + χ.ω.width ∧
        WindowsAgree p ωK.E PH.cells ∧
        ∃ t : ℕ, 1 ≤ t ∧ (∃ a, LargeComp PH p χ.ω.width a t) ∧
          (∀ a l, LargeComp PH p χ.ω.width a l → l ≤ t) ∧
          ∃ (r' : ℕ) (a : ℕ → ℕ) (Dk : ℕ → Diagram), TrialLayout r' (span χ.D) a Dk ∧
            ((∃ a l, LargeComp PH p χ.ω.width a l ∧ 0 < a ∧ a ≤ t ∧ t ≤ a + l) →
              FreeNative PH.rotate ωK.rotate p (span χ.D) t →
              GriddedBelow p (t * p + χ.ω.width + 1)
                (ratioP PH (ωK.compose (trialOuter r' (span χ.D) a Dk))) ∧
              GriddedBelow p (t * p + χ.ω.width + 1)
                (ratioM PH (ωK.compose (trialOuter r' (span χ.D) a Dk)))) ∧
            ((∃ a l, LargeComp PH.rotate p χ.ω.width a l ∧ 0 < a ∧ a ≤ t ∧ t ≤ a + l) →
              FreeNative PH ωK p (span χ.D) t →
              GriddedBelow p (t * p + χ.ω.width + 1)
                (ratioP PH (ωK.compose (trialOuter r' (span χ.D) a Dk))) ∧
              GriddedBelow p (t * p + χ.ω.width + 1)
                (ratioM PH (ωK.compose (trialOuter r' (span χ.D) a Dk)))) ∧
            ((∃ a l, LargeComp PH p χ.ω.width a l ∧ 0 < a ∧ a ≤ t ∧ t ≤ a + l) →
              (∃ a l, LargeComp PH.rotate p χ.ω.width a l ∧ 0 < a ∧ a ≤ t ∧ t ≤ a + l) →
              GriddedBelow p (t * p + χ.ω.width + 1)
                (ratioP PH (ωK.compose (trialOuter r' (span χ.D) a Dk))) ∧
              GriddedBelow p (t * p + χ.ω.width + 1)
                (ratioM PH (ωK.compose (trialOuter r' (span χ.D) a Dk)))) := by
  classical
  intro n ih F χ p hχ hF hcardn hD H hH hS r PH v hHv hlarge
  have hMCn := hMC n ih F χ p hχ hF hcardn hD H hH hS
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
  have hspP₁ : Prof.span PF = span χ.D * p + χ.ω.width :=
    (Prof.span_cells (P := PF)).symm.trans hspF
  have hspP : Prof.span PH = span χ.D * p + χ.ω.width :=
    (span_eq_of_schur_eq' PH PF hS'.symm).trans hspP₁
  have hwinH : WindowsAgree p χ.ω.E PH.cells ∨ WindowsAgree p χ.ω.rotate.E PH.cells := by
    have hne : H.Nonempty := hH.2.1
    have tr : ∀ {Y : Diagram}, WindowsAgree p Y H → WindowsAgree p Y PH.cells := by
      intro Y hY
      have := windowsAgree_translate_right (Y := Y) hne (-v) hY
      rw [hHv, translate_translate_eq, neg_add_cancel, SkewGluing.translate_zero] at this
      exact this
    exact hMCn.imp tr tr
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
  obtain ⟨a₁, l₁, A, B, h0, hl, -, -⟩ := hlarge
  have hfc := freeHeadCuts_chart_source hS' hχ.1 hch hper rfl rfl ⟨A, B, h0, hl⟩ hIH' hωK hperK
    hKsp hKwin
  have hSmall := noSmallCrossing_of_freeHeadCuts hwp hspP hfc
  exact ⟨ωK, hωK, hperK, hKsp, hKwin,
    lem_free_action_gridded hS' hχ.1 hch hper rfl rfl ⟨A, B, h0, hl⟩ hIH' hωK hperK hKsp hKwin
      hSmall⟩

/-- **`lem:free-action`, first sentence and `FreeNative`, in the turned read of the mate**: the forward
statement for the half-turn of the mate. -/
theorem lem_free_action_ind_turned (hMC : Compensation.MateMarkChoiceInd)
    (hT : Compensation.CoveredTurnedDevInd) (hZ : Compensation.FreeZeroCornerDevInd) :
    ∀ n : ℕ, (∀ m < n, Ribbon.ThmPitchAt m) →
    ∀ (F : Diagram) (χ : Chart) (p : ℕ), IsProperLegalOfPitch χ p → χ.IsChartOf F →
      F.card = n → ¬ IsRibbon χ.D → ∀ H : Diagram, IsConnectedSkew H → cellSchur H = cellSchur F →
      ∀ {r : ℕ} (PH : Profile (r + 1)) (v : ℤ × ℤ), SkewGluing.rotate H = translate v PH.cells →
      (∃ a₀ l, LargeComp PH p χ.ω.width a₀ l) →
      ∀ a : ℕ, (a = 1 ∨ ∃ a₀, LargeComp PH p χ.ω.width a₀ a) →
        (∀ a₀ l, LargeMateComp (SkewGluing.rotate H) p χ.ω.width a₀ l → ¬ (a₀ ≤ a ∧ a ≤ a₀ + l)) →
        FreeHeadAction PH p (span χ.D) a χ.ω.width ∧
        ((WindowsAgree p χ.ω.E PH.cells ∧ FreeNative PH χ.ω p (span χ.D) a) ∨
          (WindowsAgree p χ.ω.rotate.E PH.cells ∧ FreeNative PH χ.ω.rotate p (span χ.D) a)) := by
  intro n ih F χ p hχ hF hcardn hD H hH hS r PH v hHv
  exact lem_free_action_ind hMC hT hZ n ih F χ p hχ hF hcardn hD (SkewGluing.rotate H)
    (SkewGluing.isConnectedSkew_rotate hH) (by rw [cellSchur_rotate]; exact hS) PH v hHv

end SkewRestorationClock.Grid
