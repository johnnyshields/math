/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Grid/CoveredTurnedStartK.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Grid.CoveredTurnedCovK
import SkewRestorationClock.Grid.CoveredTurnedStart

/-!
# The turned head at the last head of a covered interval, with the mark of the mate

Formalizes `shields-2026-skew-restoration-clock.tex`, «Compensated inputs and the last column»
(`lem:free-action`) with «Calibration on the pitch grid» (`lem:private-return`, `lem:calibration`).

`coveredTurnedDevIndStartK_gridded` is `coveredTurnedDevIndStart_gridded` with the mark of the mate a legal
mark `ωK` with the windows of the mate (`lem:windows`) in place of the mark `χ.ω` of the source; the source
keeps its chart `χ`.  The calibration, the trial `ωK ∘ T` and its board, and the whole-interval block formula
are those of the mark `ωK`.

Sorry-free.
-/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows
  SkewRestorationClock.Ribbon SkewRestorationClock.Words SkewRestorationClock.Strip
  SkewRestorationClock.Cell SkewRestorationClock.Compensation SkewRestorationClock.Domino
  SkewRestorationClock.Probes PowerSeries Matrix

set_option maxHeartbeats 3200000

theorem start_arithK {a₀ l M j : ℕ} (ha : a₀ = M - j) (hj : j < M) (hend : a₀ + l < M) :
    j = (M - a₀ - l) + l ∧ 1 ≤ M - a₀ - l ∧ (M - a₀ - l) + l < M ∧ M - a₀ - l < M := by
  omega

theorem coveredTurnedDevIndStartK_gridded :
    ∀ n : ℕ, (∀ m < n, Ribbon.ThmPitchAt m) →
    ∀ (F : Diagram) (χ : Chart) (p : ℕ), IsProperLegalOfPitch χ p → χ.IsChartOf F →
      F.card = n → ¬ IsRibbon χ.D →
    ∀ (H : Diagram), IsConnectedSkew H → cellSchur H = cellSchur F →
    ∀ (ωK : MarkedInner), ωK.IsLegal → ωK.period = p → WindowsAgree p ωK.E H →
    ∀ {r : ℕ} (PH : Profile (r + 1)) (v : ℤ × ℤ), H = translate v PH.cells →
    ∀ {w : ℕ}, χ.ω.width = w → ωK.width = w →
    ∀ {M' : ℕ}, span χ.D = M' + 1 → ∀ j, 1 ≤ j → j < M' + 1 →
      (∃ a₀ l, LargeComp PH p w a₀ l ∧ a₀ = M' + 1 - j ∧
        ((∃ a₁ l₁, LargeComp PH p w a₁ l₁ ∧ l < l₁) ∨
          (∃ a₂ l₂, LargeComp PH.rotate p w a₂ l₂ ∧ 0 < a₂ ∧ a₂ ≤ l ∧ l ≤ a₂ + l₂) ∨
          ((∀ a₁ l₁, LargeComp PH p w a₁ l₁ → l₁ ≤ l) ∧
            FreeNative PH.rotate ωK.rotate p (M' + 1) l))) →
      Cell.headDev (antiT (Prof.properPaddedInverse PH)) p w j = 0 := by
  classical
  intro n ih F χ p hχ hF hcardn hD H hH hS ωK hωK hperK hwin r PH v hHv w hwid hwK M' hM' j hj1 hjM hcov
  subst hwK
  obtain ⟨a₀, l, hLC, ha₀, hgrid⟩ := hcov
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
      ∀ (S : Setting p ωK.width (B - A) (compProfile h0).schur PF PH) (k : ℕ), 1 ≤ k →
      k ≤ S.O₂.r → p + ωK.width < span (S.cellOf k) →
      ∃ χ' : Chart, χ'.IsProperLegal ∧ χ'.period = p ∧ χ'.ω.width = ωK.width ∧
        χ'.IsChartOf (S.cellOf k) :=
    fun A B h0 hl S k hk1 hk2 hsp => hIH_of_thmPitch hS' hχ hv' hwid h0 hl (hcard ▸ ih) S k hk1
      hk2 hsp
  obtain ⟨hspF, -, hM2, hp2, hwp⟩ := IsProperLegalOfPitch.span_data hχ hch
  rw [hwid] at hspF hwp
  have hp0 : 0 < p := by omega
  have hspP₁ : Prof.span PF = span χ.D * p + ωK.width :=
    (Prof.span_cells (P := PF)).symm.trans hspF
  have hspP : Prof.span PH = (M' + 1) * p + ωK.width := by
    rw [span_eq_of_schur_eq' PH PF hS'.symm, hspP₁, hM']
  have hω : ωK.IsLegal := hωK
  have hωp : ωK.period = (p : ℤ) := hperK
  have hKspan : span ωK.E = p + ωK.width := by
    have hspE : (span ωK.E : ℤ) = ωK.period + ωK.width := hω.1.span_eq
    rw [hωp] at hspE
    exact_mod_cast hspE
  have hwin' : WindowsAgree p ωK.E PH.cells := by
    have hne : H.Nonempty := hH.2.1
    have := windowsAgree_translate_right (Y := ωK.E) hne (-v) hwin
    rw [hHv, translate_translate_eq, neg_add_cancel, SkewGluing.translate_zero] at this
    exact this
  -- the calibration
  have hlarge : ∃ A B, IsPosComp (profRows PH, profCols PH) A B ∧ p ≤ B - A := by
    obtain ⟨A, B, hc, hl, -, -⟩ := hLC
    exact ⟨A, B, hc, hl⟩
  obtain ⟨t, ht1, hmaxA, hmaxl, r', a, Dk, hlay, hchd, hchildren, hgP, hgM, hextP, hextM⟩ :=
    calibration_layout_nofree hS' hχ.1 hch hper hwid hM' hlarge hIH' hω hωp hKspan hwin'
  -- the trial board
  have hA := trialOuter_connected hlay
  have hTs := trialOuter_span hlay
  have hR := rowOuter_connected (M' + 1 + 1) (by omega)
  have hspR := span_rowOuter (M' + 1 + 1) (by omega)
  have hRrow : ∀ i, 1 ≤ i → i ≤ M' + 1 + 1 → wordY (rowOuter (M' + 1 + 1) (by omega)) i = 0 :=
    fun i hi _ => wordY_rowOuter (M' + 1 + 1) (by omega) i hi
  obtain ⟨lT, lT', -, hlT, hlT', sT, sT', -⟩ := lem_strip hω hωp hp2 hA hR hTs hspR
    (by omega) hRrow
  obtain ⟨s0, t0, hph⟩ := MarkedInner.IsLegal.exists_hasPhases hω
  obtain ⟨⟨hs0, -, ht0, -⟩, -⟩ := MarkedInner.HasPhases.facts hω hph
  lift s0 to ℕ using hs0
  lift t0 to ℕ using ht0
  obtain ⟨s1, t1, hph'⟩ := MarkedInner.IsLegal.exists_hasPhases (MarkedInner.isLegal_rotate hω)
  obtain ⟨⟨hs1, -, ht1', -⟩, -⟩ := MarkedInner.HasPhases.facts (MarkedInner.isLegal_rotate hω) hph'
  lift s1 to ℕ using hs1
  lift t1 to ℕ using ht1'
  obtain ⟨LT, CT, IT, hT, h0T, hlastT, hUT, hUT', hUe, hUe', hcutT, hselT, hSB, hRw, hPer, hKc,
    hRwT, hPerT, hDev⟩ :=
    trialBoardDev_of_mate PH hω hωp hp2 hph hph' hlay hspP (by omega)
      (fun i hi => (hchd i hi).1) hR hspR (by omega) hRrow hlT hlT' sT sT'
  clear hRrow hspR hR hlT hlT' sT sT'
  have hBT0 : constantCoeff (diagU (ωK.compose (trialOuter r' (M' + 1) a Dk))) = 1 :=
    constantCoeff_diagU _
  have hRrel' : unitU (Prof.span PH) (antiT (Prof.properPaddedInverse PH)) jtSeries =
      ratioM PH (ωK.compose (trialOuter r' (M' + 1) a Dk)) *
        unitU (Prof.span PH) (antiT LT) jtSeries := by
    unfold ratioM
    rw [hUe', mul_assoc, PowerSeries.inv_mul_cancel _ (by rw [← hUe']; exact hUT'), mul_one]
  have hM0 := ratio_m_const PH (ωK.compose (trialOuter r' (M' + 1) a Dk))
  have hc0' : constantCoeff (ratioM PH (ωK.compose (trialOuter r' (M' + 1) a Dk))) ≠ 0 := by
    unfold ratioM; rw [hM0]; exact one_ne_zero
  have hRc : coeff 0 (ratioM PH (ωK.compose (trialOuter r' (M' + 1) a Dk))) = 1 := by
    rw [coeff_zero_eq_constantCoeff_apply]
    unfold ratioM; rw [hM0]
  -- the gridding of the turned ratio through the interval
  have hlt := hmaxl a₀ l hLC
  have hgR : GriddedBelow p (l * p + ωK.width + 1)
      (ratioM PH (ωK.compose (trialOuter r' (M' + 1) a Dk))) := by
    rcases hgrid with ⟨a₁, l₁, hl₁, hll⟩ | ⟨a₂, l₂, hl₂, ha2, ha2l, hl2'⟩ | ⟨hall, hnat⟩
    · have h1 := hmaxl a₁ l₁ hl₁
      have h2 : (l + 1) * p ≤ t * p := Nat.mul_le_mul_right p (by omega)
      have h3 : (l + 1) * p = l * p + p := by ring
      exact hgM.mono (by omega)
    · have h2 : a₂ * p ≤ t * p := Nat.mul_le_mul_right p (by omega)
      have h4 := hextM a₂ l₂ hl₂ ha2 (hgM.mono (by omega))
      have h5 : l * p ≤ (a₂ + l₂) * p := Nat.mul_le_mul_right p (by omega)
      exact h4.mono (by omega)
    · obtain ⟨aT, hAT⟩ := hmaxA
      have htl : t = l := le_antisymm (hall aT t hAT) hlt
      have hlegR := MarkedInner.isLegal_rotate hω
      have hperR : ωK.rotate.period = (p : ℤ) := (MarkedInner.period_rotate _).trans hωp
      subst htl
      have h := extends_of_freeNative (P := PH.rotate) hlegR hperR hp2
        (SkewGluing.isConnectedSkew_rotate hA)
        (by rw [SkewGluing.span_rotate]; exact hTs) hnat
      rw [MarkedInner.rotate_compose hA.2.1 ωK,
        ratioM_eq_ratioP_rotate PH (hω.isConnectedSkew_compose hA), MarkedInner.width_rotate] at h
      exact gridded_through_of_free h ⟨rfl, rfl⟩ (by omega) hgM
  have hgRi := hgR.inv hp0.ne' hc0'
  -- the component against the trial
  obtain ⟨i0, hi0, hai, hsp⟩ := hchildren a₀ l hLC
  have hcd := hchd i0 hi0
  have hwc := windowsAgree_component_of_childData PH hω hωp (hlay.conn i0 hi0) hwin' hcd
  have hcutH := hcutH_of_largeComp PH p ωK.width a₀ l hLC
  have hcutL : IsCut LT (a₀ * p) ∧ IsCut LT (a₀ * p + (l * p + ωK.width + 1)) := by
    rw [← hai, ← hsp]
    exact hcutT i0 hi0
  have hselL : ∀ hw : a₀ * p + (l * p + ωK.width + 1) ≤ Prof.span PH + 1,
      winSel (a₀ * p) (l * p + ωK.width) hw (Finset.univ.image (Prof.properCol PH)) =
          winSel (a₀ * p) (l * p + ωK.width) hw CT ∧
        winSel (a₀ * p) (l * p + ωK.width) hw (Finset.univ.image (Prof.properRow PH)) =
          winSel (a₀ * p) (l * p + ωK.width) hw IT := by
    intro hw
    subst hai; subst hsp
    exact hselT i0 hi0 hw
  have hH0 := Prof.isPaddedInverse_properPaddedInverse (P := PH)
  have h0H := Prof.properPadded_zero_notMem PH
  have hlastH := Prof.properPadded_last_notMem PH
  have hpos := hLC.pos
  have hend := largeComp_end_lt hp0 hspP hLC
  have hcb := coveredBlock_turned_of_trial (Mt := M' + 1) (a := a₀) (l := l)
    (a' := M' + 1 - a₀ - l) hH0 hT h0H h0T hlastH hlastT hp0 (by omega) hspP
    (by omega) (by omega) hcutH.1 hcutH.2 hcutL.1 hcutL.2 hselL hRrel' hM0 (hgR.mono (by omega))
    (hgRi.mono (by omega)) hRwT hPerT
  -- the first head of the reflected interval
  obtain ⟨⟨-, cwT⟩, ⟨-, cpT⟩, -, -⟩ := chart_source_end_cuts_of_lt (M' := M') (P₁ := PF) (P₂ := PH)
    hS' hχ.1 hch hper hwid hp2 (by omega) hwp
    (by rw [← hM']; exact (Prof.span_cells (P := PF)).trans hspP₁)
  have hl1 : 1 ≤ l := by
    obtain ⟨A', B', hc', hl', hA', hB'⟩ := hLC
    by_contra hcon
    have : l = 0 := by omega
    subst this
    have hB'' : B' = a₀ * p + ωK.width := by rw [hB']; simp
    omega
  subst hai
  subst hsp
  have hys : (a i0 + span (Dk i0)) * p + ωK.width < Prof.span PH :=
    rows_lt_span PH (posComp_b hcd.2).1
  have hgp : a i0 * p + p ≤ (a i0 + span (Dk i0)) * p + ωK.width := by
    have e : (a i0 + span (Dk i0)) * p = a i0 * p + span (Dk i0) * p := by ring
    have : p ≤ span (Dk i0) * p := Nat.le_mul_of_pos_left p hl1
    omega
  obtain ⟨hC, hI, hCT, hIT⟩ := component_flags_of_windowsAgree PH hcd.2 hgp hwp hwc
  have hstart : Cell.headDev (antiT (Prof.properPaddedInverse PH)) p ωK.width
      (M' + 1 - a i0 - span (Dk i0)) = 0 := by
    refine headDev_turned_of_comp PH (g := a i0 * p)
      (y := (a i0 + span (Dk i0)) * p + ωK.width) (a := M' + 1 - a i0 - span (Dk i0))
      (by omega) hys.le hcd.2 hgp hwp ?_ cwT cpT hC hI hCT hIT
    rw [hspP]
    have h1 : (M' + 1) * p = (a i0 + span (Dk i0) + (M' + 1 - a i0 - span (Dk i0))) * p := by
      have : M' + 1 = a i0 + span (Dk i0) + (M' + 1 - a i0 - span (Dk i0)) := by omega
      rw [← this]
    have h2 : (a i0 + span (Dk i0) + (M' + 1 - a i0 - span (Dk i0))) * p =
        (a i0 + span (Dk i0)) * p + (M' + 1 - a i0 - span (Dk i0)) * p := by ring
    omega
  obtain ⟨hj', hb1, hb2, hb3⟩ := start_arithK ha₀ hjM hend
  have hfin := headDev_of_coveredBlock (Prof.properPaddedInverse PH) LT hcb hc0' hRc hgR hgRi hstart
    (hDev (M' + 1 - a i0 - span (Dk i0)) hb1 hb3).2
    (hDev ((M' + 1 - a i0 - span (Dk i0)) + span (Dk i0)) (by omega) hb2).2
  rw [← hj'] at hfin
  exact hfin


/-- **The start case of `CoveredTurnedDevInd` at a head that is the span of a large component** (the
paper's `a = t`): the component starting at the mirror ends before `M`, so it is shorter than `j`, and
the component of span `j` is longer. -/
theorem coveredTurnedDevIndStartK_of_span :
    ∀ n : ℕ, (∀ m < n, Ribbon.ThmPitchAt m) →
    ∀ (F : Diagram) (χ : Chart) (p : ℕ), IsProperLegalOfPitch χ p → χ.IsChartOf F →
      F.card = n → ¬ IsRibbon χ.D →
    ∀ (H : Diagram), IsConnectedSkew H → cellSchur H = cellSchur F →
    ∀ (ωK : MarkedInner), ωK.IsLegal → ωK.period = p → WindowsAgree p ωK.E H →
    ∀ {r : ℕ} (PH : Profile (r + 1)) (v : ℤ × ℤ), H = translate v PH.cells →
    ∀ {w : ℕ}, χ.ω.width = w → ωK.width = w →
    ∀ {M' : ℕ}, span χ.D = M' + 1 → ∀ j, 1 ≤ j → j < M' + 1 →
      (∃ a₁, LargeComp PH p w a₁ j) →
      (∃ a₀ l, LargeComp PH p w a₀ l ∧ a₀ = M' + 1 - j) →
      Cell.headDev (antiT (Prof.properPaddedInverse PH)) p w j = 0 := by
  intro n ih F χ p hχ hF hcardn hD H hH hS ωK hωK hperK hwin r PH v hHv w hwid hwK M' hM' j hj1 hjM ⟨a₁, hL1⟩
    ⟨a₀, l, hLC, ha₀⟩
  have hch0 : Prof.span PH = (M' + 1) * p + w := by
    obtain ⟨m, PF, u, hu⟩ := exists_profile_succ_of_chart hχ hF hD
    have hS' : PF.schur = PH.schur := by
      have h1 : cellSchur H = PH.schur := by rw [hHv, cellSchur_translate, cellSchur_cells]
      have h2 : cellSchur F = PF.schur := by rw [hu, cellSchur_translate, cellSchur_cells]
      rw [← h1, ← h2]; exact hS.symm
    have hm : m + 1 = r + 1 := profile_index_eq PF PH hS'
    obtain rfl : m = r := by omega
    have hch0 := Cell.isChartOf_cells hF PF u hu
    obtain ⟨hspF, -, hM2, hp2, hwp⟩ := IsProperLegalOfPitch.span_data hχ hch0
    have hspP₁ : Prof.span PF = span χ.D * p + χ.ω.width :=
      (Prof.span_cells (P := PF)).symm.trans hspF
    rw [span_eq_of_schur_eq' PH PF hS'.symm, hspP₁, hM', hwid]
  obtain ⟨-, -, -, hp2, -⟩ := IsProperLegalOfPitch.span_data hχ hF
  have hp0 : 0 < p := by omega
  have hend := largeComp_end_lt hp0 hch0 hLC
  exact coveredTurnedDevIndStartK_gridded n ih F χ p hχ hF hcardn hD H hH hS ωK hωK hperK hwin PH v hHv hwid hwK hM'
    j hj1 hjM ⟨a₀, l, hLC, ha₀, Or.inl ⟨a₁, j, hL1, by omega⟩⟩

end SkewRestorationClock.Grid
