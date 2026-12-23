/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Grid/TwoMarkInd.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Grid.TwoMarkAll
import SkewRestorationClock.Grid.CoveredTurnedFinalK
import SkewRestorationClock.Grid.FreeActionIndLarge
import SkewRestorationClock.Grid.LargeMateUnique

/-!
# Two-mark `lem:free-action` in induction form and `TurnedGreatestNativeK`

Formalizes `shields-2026-skew-restoration-clock.tex`, «Compensated inputs and the last column»
(\Cref{lem:free-action}, \Cref{lem:native-pair}) with no `MateMarkChoice` or `MateMarkExists`
Schur-composition shortcut: the source keeps its chart `χ` and the mate carries an independent
legal mark `ωK` of pitch `p` and width `χ.ω.width` with `WindowsAgree p ωK.E H`.

* `FreeHeadDevFreeLargeK`, `FreeZeroCornerDevIndLargeK`, `NativePairResidueIndLargeK`,
  `NativePairResidueIndK`: two-mark (`ωK`-parameterized) counterparts of the deviation inputs at
  `j = 1` and large spans;
* `freeHeadDevFreeLargeK_of_inputs`: `FreeHeadDevFreeLargeK` from `NativePairResidueIndLargeK` and
  `FreeZeroCornerDevIndLargeK`;
* `lem_free_action_twoMark_ind_large`, `lem_free_action_twoMark_ind_turned_large`: `FreeHeadAction`
  and `FreeNative PH ωK` for `a = 1` or a large span, from `FreeHeadDevFreeLargeK` alone;
* `turnedGreatestNativeK_of_devLarge`, `turnedGreatestNativeK_of_zeroCorner`:
  `Grid.TurnedGreatestNativeK` (`CoveredTurnedFinalK.lean`) from `FreeHeadDevFreeLargeK` (hence
  from `NativePairResidueIndLargeK` + `FreeZeroCornerDevIndLargeK`), closing
  `coveredTurnedDevIndK_of_tgnK`.
-/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows
  SkewRestorationClock.Ribbon SkewRestorationClock.Words SkewRestorationClock.Strip
  SkewRestorationClock.Cell SkewRestorationClock.Compensation SkewRestorationClock.Domino
  SkewRestorationClock.Probes PowerSeries Matrix

set_option maxHeartbeats 3200000

/-- **`FreeHeadDevFreeLarge` with an independent legal mark `ωK` on the mate.** -/
def FreeHeadDevFreeLargeK : Prop :=
  ∀ n : ℕ, (∀ m < n, Ribbon.ThmPitchAt m) →
    ∀ (F : Diagram) (χ : Chart) (p : ℕ), IsProperLegalOfPitch χ p → χ.IsChartOf F →
      F.card = n → ¬ IsRibbon χ.D → ∀ H : Diagram, IsConnectedSkew H → cellSchur H = cellSchur F →
      ∀ (ωK : MarkedInner), ωK.IsLegal → ωK.period = p → ωK.width = χ.ω.width →
        WindowsAgree p ωK.E H →
      ∀ j, 1 ≤ j → j < span χ.D →
        (∀ a l, LargeMateComp H p χ.ω.width a l → ¬ (a ≤ j ∧ j ≤ a + l)) →
        ∀ {r : ℕ} (PH : Profile (r + 1)) (v : ℤ × ℤ), H = translate v PH.cells →
          (j = 1 ∨ ∃ a₁, LargeComp PH p χ.ω.width a₁ j) →
          Prof.span PH = span χ.D * p + χ.ω.width →
          ∀ (cs : AttachCase) (s t : ℕ) (R C : Finset ℕ), IsBase cs s t R C →
            headLists (wordX PH.cells) (wordY PH.cells) p χ.ω.width 0 = slotHead cs s t R C 0 1 →
            headLists (wordX PH.cells) (wordY PH.cells) p χ.ω.width (span χ.D) =
              slotHead cs s t R C 1 0 →
            IsCut (Prof.properPaddedInverse PH) (j * p) →
            IsCut (Prof.properPaddedInverse PH) (j * p + (χ.ω.width + 1)) →
            Cell.headDev (Prof.properPaddedInverse PH) p χ.ω.width j = 0

/-- **`FreeZeroCornerDevIndLarge` with an independent legal mark `ωK` on the mate.** -/
def FreeZeroCornerDevIndLargeK : Prop :=
  ∀ n : ℕ, (∀ m < n, Ribbon.ThmPitchAt m) →
  ∀ (F : Diagram) (χ : Chart) (p : ℕ), IsProperLegalOfPitch χ p → χ.IsChartOf F →
      F.card = n → ¬ IsRibbon χ.D →
    ∀ (H : Diagram), IsConnectedSkew H → cellSchur H = cellSchur F →
    ∀ (ωK : MarkedInner), ωK.IsLegal → ωK.period = p → ωK.width = χ.ω.width →
      WindowsAgree p ωK.E H →
    ∀ {r : ℕ} (PH : Profile (r + 1)) (v : ℤ × ℤ), H = translate v PH.cells →
    ∀ {M' : ℕ}, span χ.D = M' + 1 → ∀ j, 1 ≤ j → j < M' + 1 →
      (j = 1 ∨ ∃ a₁, LargeComp PH p χ.ω.width a₁ j) →
      (∀ a l, Domino.LargeMateComp H p χ.ω.width a l → ¬ (a ≤ j ∧ j ≤ a + l)) →
      IsCut (Prof.properPaddedInverse PH) (j * p) →
      IsCut (Prof.properPaddedInverse PH) (j * p + (χ.ω.width + 1)) →
      Operators.blk (projOp (Prof.span PH) (Prof.properPaddedInverse PH) jtSeries)
          (j * p) (j * p) (χ.ω.width + 1) 0 (Fin.last χ.ω.width) = 0 →
      Operators.blk (projOp (Prof.span PH) (antiT (Prof.properPaddedInverse PH)) jtSeries)
          ((M' + 1 - j) * p) ((M' + 1 - j) * p) (χ.ω.width + 1) 0 (Fin.last χ.ω.width) = 0 →
      Cell.headDev (Prof.properPaddedInverse PH) p χ.ω.width j = 0

/-- **The plain residue conclusion of `lem:native-pair` with an independent legal mark `ωK`, at
`j = 1` and large spans.** -/
def NativePairResidueIndLargeK : Prop :=
  ∀ n : ℕ, (∀ m < n, Ribbon.ThmPitchAt m) →
  ∀ (F : Diagram) (χ : Chart) (p : ℕ), IsProperLegalOfPitch χ p → χ.IsChartOf F →
      F.card = n → ¬ IsRibbon χ.D →
    ∀ (H : Diagram), IsConnectedSkew H → cellSchur H = cellSchur F →
    ∀ (ωK : MarkedInner), ωK.IsLegal → ωK.period = p → ωK.width = χ.ω.width →
      WindowsAgree p ωK.E H →
    ∀ {r : ℕ} (PH : Profile (r + 1)) (v : ℤ × ℤ), H = translate v PH.cells →
    ∀ {M' : ℕ}, span χ.D = M' + 1 →
    ∀ j, 1 ≤ j → j < M' + 1 →
      (j = 1 ∨ ∃ a₁, LargeComp PH p χ.ω.width a₁ j) →
      (IsCut (Prof.properPaddedInverse PH) (j * p) ∧
        IsCut (Prof.properPaddedInverse PH) (j * p + (χ.ω.width + 1)) ∧
        IsCut (antiT (Prof.properPaddedInverse PH)) ((M' + 1 - j) * p) ∧
        IsCut (antiT (Prof.properPaddedInverse PH)) ((M' + 1 - j) * p + (χ.ω.width + 1))) →
      (Operators.blk (projOp (Prof.span PH) (Prof.properPaddedInverse PH) jtSeries)
          (j * p) (j * p) (χ.ω.width + 1) 0 (Fin.last χ.ω.width) ≠ 0 ∨
        Operators.blk (projOp (Prof.span PH) (antiT (Prof.properPaddedInverse PH)) jtSeries)
          ((M' + 1 - j) * p) ((M' + 1 - j) * p) (χ.ω.width + 1) 0 (Fin.last χ.ω.width) ≠ 0) →
      Cell.headDev (Prof.properPaddedInverse PH) p χ.ω.width j = 0

/-- **The plain residue conclusion of `lem:native-pair` with an independent legal mark `ωK`, for
all free heads `1 ≤ j < M' + 1`.** -/
def NativePairResidueIndK : Prop :=
  ∀ n : ℕ, (∀ m < n, Ribbon.ThmPitchAt m) →
  ∀ (F : Diagram) (χ : Chart) (p : ℕ), IsProperLegalOfPitch χ p → χ.IsChartOf F →
      F.card = n → ¬ IsRibbon χ.D →
    ∀ (H : Diagram), IsConnectedSkew H → cellSchur H = cellSchur F →
    ∀ (ωK : MarkedInner), ωK.IsLegal → ωK.period = p → ωK.width = χ.ω.width →
      WindowsAgree p ωK.E H →
    ∀ {r : ℕ} (PH : Profile (r + 1)) (v : ℤ × ℤ), H = translate v PH.cells →
    ∀ {M' : ℕ}, span χ.D = M' + 1 →
    ∀ j, 1 ≤ j → j < M' + 1 →
      (IsCut (Prof.properPaddedInverse PH) (j * p) ∧
        IsCut (Prof.properPaddedInverse PH) (j * p + (χ.ω.width + 1)) ∧
        IsCut (antiT (Prof.properPaddedInverse PH)) ((M' + 1 - j) * p) ∧
        IsCut (antiT (Prof.properPaddedInverse PH)) ((M' + 1 - j) * p + (χ.ω.width + 1))) →
      (Operators.blk (projOp (Prof.span PH) (Prof.properPaddedInverse PH) jtSeries)
          (j * p) (j * p) (χ.ω.width + 1) 0 (Fin.last χ.ω.width) ≠ 0 ∨
        Operators.blk (projOp (Prof.span PH) (antiT (Prof.properPaddedInverse PH)) jtSeries)
          ((M' + 1 - j) * p) ((M' + 1 - j) * p) (χ.ω.width + 1) 0 (Fin.last χ.ω.width) ≠ 0) →
      Cell.headDev (Prof.properPaddedInverse PH) p χ.ω.width j = 0

theorem nativePairResidueIndLargeK_of_all (h : NativePairResidueIndK) :
    NativePairResidueIndLargeK := by
  intro n ih F χ p hχ hF hn hD H hH hS ωK hωK hperK hwK hwin r PH v hHv M' hM' j hj1 hjM _
  exact h n ih F χ p hχ hF hn hD H hH hS ωK hωK hperK hwK hwin PH v hHv hM' j hj1 hjM

theorem freeZeroCornerDevIndLargeK_of_all (h : FreeZeroCornerDevInd) :
    FreeZeroCornerDevIndLargeK := by
  intro n ih F χ p hχ hF hn hD H hH hS _ _ _ _ _ r PH v hHv M' hM' j hj1 hjM _ hfree c1 c2 hz1 hz2
  exact h n ih F χ p hχ hF hn hD H hH hS PH v hHv hM' j hj1 hjM hfree c1 c2 hz1 hz2

theorem freeHeadDevFreeLargeK_of_inputs (hNPR : NativePairResidueIndLargeK)
    (hZ : FreeZeroCornerDevIndLargeK) : FreeHeadDevFreeLargeK := by
  intro n ih F χ p hχ hF hn hD H hH hS ωK hωK hperK hwK hwin j hj1 hjM hfree r PH v hHv hL hspP
    cs s t R C hb hI hT c1 c2
  obtain ⟨-, -, hM2, hp2, hwp⟩ := IsProperLegalOfPitch.span_data hχ hF
  obtain ⟨M', hM'⟩ : ∃ M', span χ.D = M' + 1 := ⟨span χ.D - 1, by omega⟩
  by_cases hc : Operators.blk (projOp (Prof.span PH) (Prof.properPaddedInverse PH) jtSeries)
      (j * p) (j * p) (χ.ω.width + 1) 0 (Fin.last χ.ω.width) = 0 ∧
    Operators.blk (projOp (Prof.span PH) (antiT (Prof.properPaddedInverse PH)) jtSeries)
      ((M' + 1 - j) * p) ((M' + 1 - j) * p) (χ.ω.width + 1) 0 (Fin.last χ.ω.width) = 0
  · exact hZ n ih F χ p hχ hF hn hD H hH hS ωK hωK hperK hwK hwin PH v hHv hM' j hj1 (by omega)
      hL hfree c1 c2 hc.1 hc.2
  · have hsp' : Prof.span PH = (M' + 1) * p + χ.ω.width := by rw [hspP, hM']
    obtain ⟨t1, t2⟩ := antiT_cuts_of_free_cuts PH hsp' (by omega) c1 c2
    refine hNPR n ih F χ p hχ hF hn hD H hH hS ωK hωK hperK hwK hwin PH v hHv hM' j hj1
      (by omega) hL ⟨c1, c2, t1, t2⟩ ?_
    by_contra hcon
    exact hc (by simpa only [not_or, not_not] using hcon)

/-- **Two-mark `lem:free-action` in induction form (`a = 1` or a large span).**  Takes `ωK` on
the mate (`WindowsAgree p ωK.E H`) with no `MateMarkChoice` or `cellSchur (ωK ∘ χ.D) = cellSchur F`,
and produces `FreeHeadAction` and `FreeNative PH ωK p (span χ.D) a`. -/
theorem lem_free_action_twoMark_ind_large (hDevL : FreeHeadDevFreeLargeK) :
    ∀ n : ℕ, (∀ m < n, Ribbon.ThmPitchAt m) →
    ∀ (F : Diagram) (χ : Chart) (p : ℕ), IsProperLegalOfPitch χ p → χ.IsChartOf F →
      F.card = n → ¬ IsRibbon χ.D → ∀ H : Diagram, IsConnectedSkew H → cellSchur H = cellSchur F →
      ∀ (ωK : MarkedInner), ωK.IsLegal → ωK.period = p → ωK.width = χ.ω.width →
        WindowsAgree p ωK.E H →
      ∀ {r : ℕ} (PH : Profile (r + 1)) (v : ℤ × ℤ), H = translate v PH.cells →
      (∃ a₀ l, LargeComp PH p χ.ω.width a₀ l) →
      ∀ a : ℕ, (a = 1 ∨ ∃ a₀, LargeComp PH p χ.ω.width a₀ a) →
        (∀ a₀ l, LargeMateComp H p χ.ω.width a₀ l → ¬ (a₀ ≤ a ∧ a ≤ a₀ + l)) →
        FreeHeadAction PH p (span χ.D) a χ.ω.width ∧
          FreeNative PH ωK p (span χ.D) a := by
  classical
  intro n ih F χ p hχ hF hcardn hD H hH hS ωK hωK hperK hwK hwin r PH v hHv hlarge a ha hfreeM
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
  have hspP₁ : Prof.span PF = span χ.D * p + χ.ω.width :=
    (Prof.span_cells (P := PF)).symm.trans hspF
  have hspP : Prof.span PH = span χ.D * p + χ.ω.width :=
    (span_eq_of_schur_eq' PH PF hS'.symm).trans hspP₁
  have hKwin : WindowsAgree p ωK.E PH.cells := by
    have hne : H.Nonempty := hH.2.1
    have := windowsAgree_translate_right (Y := ωK.E) hne (-v) hwin
    rwa [hHv, translate_translate_eq, neg_add_cancel, SkewGluing.translate_zero] at this
  have hKsp : span ωK.E = p + χ.ω.width := by
    have hspE : (span ωK.E : ℤ) = ωK.period + ωK.width := hωK.1.span_eq
    rw [hperK, hwK] at hspE
    exact_mod_cast hspE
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
  refine ⟨lem_free_action_all_K hS' hχ.1 hch hper rfl rfl h0 hl ha' hIH' ωK hωK hperK hwK hKwin
      hfree, ?_⟩
  have hcuts := freeHeadCuts_chart_source hS' hχ.1 hch hper rfl rfl ⟨A, B, h0, hl⟩ hIH' hωK hperK
    hKsp hKwin
  have hnc : ¬ ∃ a₁ l, LargeComp PH p χ.ω.width a₁ l ∧ a₁ ≤ a ∧ a ≤ a₁ + l := by
    rintro ⟨a₁, l, hl1, h3, h4⟩
    exact hfree a₁ l hl1 ⟨h3, h4⟩
  obtain ⟨c1, c2⟩ := hcuts a haM.le hnc
  obtain ⟨cs, s, t, R, C, hb, hI, hT'⟩ := capIdentification_of_mark (M := span χ.D) hωK hperK hKsp
    hp2 PH.isConnectedSkew_cells ((Prof.span_cells (P := PH)).trans hspP) (by omega) hKwin
  have hdev := hDevL n ih F χ p hχ hF hcardn hD H hH hS ωK hωK hperK hwK hwin a ha1 haM
    hfreeM PH v hHv ha hspP cs s t R C hb hI hT' c1 c2
  exact lem_free_action_native_closed_K hS' hχ.1 hch hper rfl rfl h0 hl ha' hIH' ωK hωK hperK hwK
    hKwin hfree hdev

/-- **Two-mark `lem:free-action` in the turned read of the mate.** -/
theorem lem_free_action_twoMark_ind_turned_large (hDevL : FreeHeadDevFreeLargeK) :
    ∀ n : ℕ, (∀ m < n, Ribbon.ThmPitchAt m) →
    ∀ (F : Diagram) (χ : Chart) (p : ℕ), IsProperLegalOfPitch χ p → χ.IsChartOf F →
      F.card = n → ¬ IsRibbon χ.D → ∀ H : Diagram, IsConnectedSkew H → cellSchur H = cellSchur F →
      ∀ (ωK : MarkedInner), ωK.IsLegal → ωK.period = p → ωK.width = χ.ω.width →
        WindowsAgree p ωK.E (SkewGluing.rotate H) →
      ∀ {r : ℕ} (PH : Profile (r + 1)) (v : ℤ × ℤ),
        SkewGluing.rotate H = translate v PH.cells →
      (∃ a₀ l, LargeComp PH p χ.ω.width a₀ l) →
      ∀ a : ℕ, (a = 1 ∨ ∃ a₀, LargeComp PH p χ.ω.width a₀ a) →
        (∀ a₀ l, LargeMateComp (SkewGluing.rotate H) p χ.ω.width a₀ l → ¬ (a₀ ≤ a ∧ a ≤ a₀ + l)) →
        FreeHeadAction PH p (span χ.D) a χ.ω.width ∧
          FreeNative PH ωK p (span χ.D) a := by
  intro n ih F χ p hχ hF hcardn hD H hH hS ωK hωK hperK hwK hwin r PH v hHv
  exact lem_free_action_twoMark_ind_large hDevL n ih F χ p hχ hF hcardn hD (SkewGluing.rotate H)
    (SkewGluing.isConnectedSkew_rotate hH) (by rw [cellSchur_rotate]; exact hS) ωK hωK hperK hwK
    hwin PH v hHv

/-- **`TurnedGreatestNativeK` of `CoveredTurnedFinalK.lean` from `FreeHeadDevFreeLargeK`.** -/
theorem turnedGreatestNativeK_of_devLarge (hDevL : FreeHeadDevFreeLargeK) :
    TurnedGreatestNativeK := by
  classical
  intro n ih F χ p hχ hF hcardn hD H hH hS ωK hωK hperK hwin r PH v hHv w hwid hwK M' hM' t
    ⟨a₁, hL1⟩ hall hnot
  subst hwid
  have hsp : Prof.span PH = (M' + 1) * p + χ.ω.width := by
    rw [span_mate_of_chart hχ hF hD hS PH v hHv, hM']
  obtain ⟨-, -, -, hp2, -⟩ := IsProperLegalOfPitch.span_data hχ hF
  obtain ⟨v', hHv'⟩ := rotate_mate_cells PH hHv
  obtain ⟨-, hR1⟩ := largeComp_rotate' hsp hL1
  have hfree : ∀ a₀ l, LargeMateComp (SkewGluing.rotate H) p χ.ω.width a₀ l →
      ¬ (a₀ ≤ t ∧ t ≤ a₀ + l) := by
    intro a₀ l hM ⟨h1, h2⟩
    have hc := (largeMateComp_iff PH.rotate hHv' p χ.ω.width a₀ l).1 hM
    exact hnot ⟨a₀, l, hc, hc.pos, h1, h2⟩
  have hwinR : WindowsAgree p ωK.rotate.E (SkewGluing.rotate H) :=
    windowsAgree_rotate hωK.1.1 hH hwin
  have key := lem_free_action_twoMark_ind_turned_large hDevL n ih F χ p hχ hF hcardn hD H hH hS
    ωK.rotate (MarkedInner.isLegal_rotate hωK) ((MarkedInner.period_rotate _).trans hperK)
    ((MarkedInner.width_rotate _).trans hwK) hwinR PH.rotate v' hHv' ⟨_, t, hR1⟩ t
    (Or.inr ⟨_, hR1⟩) hfree
  rw [hM'] at key
  exact key.2

/-- **`TurnedGreatestNativeK` from `NativePairResidueIndLargeK` and `FreeZeroCornerDevIndLargeK`.** -/
theorem turnedGreatestNativeK_of_zeroCorner (hNPR : NativePairResidueIndLargeK)
    (hZ : FreeZeroCornerDevIndLargeK) : TurnedGreatestNativeK :=
  turnedGreatestNativeK_of_devLarge (freeHeadDevFreeLargeK_of_inputs hNPR hZ)

/-- **`CoveredTurnedDevIndK` from `NativePairResidueIndLargeK` and `FreeZeroCornerDevIndLargeK`.** -/
theorem coveredTurnedDevIndK_of_zeroCorner (hNPR : NativePairResidueIndLargeK)
    (hZ : FreeZeroCornerDevIndLargeK) : CoveredTurnedDevIndK :=
  coveredTurnedDevIndK_of_tgnK (turnedGreatestNativeK_of_zeroCorner hNPR hZ)

end SkewRestorationClock.Grid
