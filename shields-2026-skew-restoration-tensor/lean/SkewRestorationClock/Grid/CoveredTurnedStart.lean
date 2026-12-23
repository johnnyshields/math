/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Grid/CoveredTurnedStart.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Grid.CoveredTurnedCases
import SkewRestorationClock.Grid.CoveredTurnedCov
import SkewRestorationClock.Grid.CoveredTurnedEnd
import SkewRestorationClock.Grid.FreeCutsCalibrated
import SkewRestorationClock.Grid.PrivateReturnChartSource
import SkewRestorationClock.Grid.TrialBoardDev
import SkewRestorationClock.Grid.LastHeadRows
import SkewRestorationClock.Grid.CoveredFromTrial
import SkewRestorationClock.Grid.RatioConst
import SkewRestorationClock.Grid.FreeActionGriddedS
import SkewRestorationClock.Grid.FreeActionGridThrough

/-!
# The turned head at the last head of a covered interval

Formalizes `shields-2026-skew-restoration-clock.tex`, «Compensated inputs and the last column»
(`lem:free-action`): "after both ratios are gridded through `S`, a free head opposite a covered one is
native: subtract the native positive rows of the covered one", with «Calibration on the pitch grid»
(`lem:private-return`, `lem:calibration`).

A free head `j` whose mirror `M - j` is the start of a large component `(a₀, l)` of the mate is, in the
turned read, the last head `a' + l` of the reflected interval, `a' = M - a₀ - l`.  The positive rows of
the first head `a'` of that interval are the initial ones (`headDev_turned_of_comp`).  The principal
blocks of the interval are those of the trial `ω ∘ T` conjugated by the turned ratio `R'` of the units
(`coveredBlock_turned_of_trial`), and the heads of the trial have the initial rows (`trialBoardDev_of_mate`);
if `R'` is gridded through `l p + w` the positive rows of the head `a' + l` are those of the head `a'`
(`headDev_of_coveredBlock`).  The ratio is gridded below `t p + 1` by `lem:calibration` and through the
interval by `lem:extension` when the head `l` is covered in the turned read.

`coveredTurnedDevIndStart_gridded`: the start case of `CoveredTurnedDevInd` when the component is shorter
than a greatest one (`l < l₁`) or the head `l` is covered in the turned read.  The remaining case, a
greatest component with the head `l` free in the turned read, is `CoveredTurnedDevIndStartMax`.

Sorry-free.
-/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows
  SkewRestorationClock.Ribbon SkewRestorationClock.Words SkewRestorationClock.Strip
  SkewRestorationClock.Cell SkewRestorationClock.Compensation SkewRestorationClock.Domino
  SkewRestorationClock.Probes PowerSeries Matrix

set_option maxHeartbeats 3200000

theorem start_arith {a₀ l M j : ℕ} (ha : a₀ = M - j) (hj : j < M) (hend : a₀ + l < M) :
    j = (M - a₀ - l) + l ∧ 1 ≤ M - a₀ - l ∧ (M - a₀ - l) + l < M ∧ M - a₀ - l < M := by
  omega

theorem coveredTurnedDevIndStart_gridded :
    ∀ n : ℕ, (∀ m < n, Ribbon.ThmPitchAt m) →
    ∀ (F : Diagram) (χ : Chart) (p : ℕ), IsProperLegalOfPitch χ p → χ.IsChartOf F →
      F.card = n → ¬ IsRibbon χ.D →
    ∀ (H : Diagram), IsConnectedSkew H → cellSchur H = cellSchur F →
    WindowsAgree p χ.ω.E H →
    ∀ {r : ℕ} (PH : Profile (r + 1)) (v : ℤ × ℤ), H = translate v PH.cells →
    ∀ {w : ℕ}, χ.ω.width = w →
    ∀ {M' : ℕ}, span χ.D = M' + 1 → ∀ j, 1 ≤ j → j < M' + 1 →
      (∃ a₀ l, LargeComp PH p w a₀ l ∧ a₀ = M' + 1 - j ∧
        ((∃ a₁ l₁, LargeComp PH p w a₁ l₁ ∧ l < l₁) ∨
          (∃ a₂ l₂, LargeComp PH.rotate p w a₂ l₂ ∧ 0 < a₂ ∧ a₂ ≤ l ∧ l ≤ a₂ + l₂) ∨
          ((∀ a₁ l₁, LargeComp PH p w a₁ l₁ → l₁ ≤ l) ∧
            FreeNative PH.rotate χ.ω.rotate p (M' + 1) l))) →
      Cell.headDev (antiT (Prof.properPaddedInverse PH)) p w j = 0 := by
  classical
  intro n ih F χ p hχ hF hcardn hD H hH hS hwin r PH v hHv w hwid M' hM' j hj1 hjM hcov
  subst hwid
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
  have hspP : Prof.span PH = (M' + 1) * p + χ.ω.width := by
    rw [span_eq_of_schur_eq' PH PF hS'.symm, hspP₁, hM']
  have hω : χ.ω.IsLegal := hχ.1.2.2.2
  have hωp : χ.ω.period = (p : ℤ) := hper
  have hKspan : span χ.ω.E = p + χ.ω.width := by
    have hspE : (span χ.ω.E : ℤ) = χ.ω.period + χ.ω.width := hω.1.span_eq
    rw [hωp] at hspE
    exact_mod_cast hspE
  have hwin' : WindowsAgree p χ.ω.E PH.cells := by
    have hne : H.Nonempty := hH.2.1
    have := windowsAgree_translate_right (Y := χ.ω.E) hne (-v) hwin
    rw [hHv, translate_translate_eq, neg_add_cancel, SkewGluing.translate_zero] at this
    exact this
  -- the calibration
  have hlarge : ∃ A B, IsPosComp (profRows PH, profCols PH) A B ∧ p ≤ B - A := by
    obtain ⟨A, B, hc, hl, -, -⟩ := hLC
    exact ⟨A, B, hc, hl⟩
  obtain ⟨t, ht1, hmaxA, hmaxl, r', a, Dk, hlay, hchd, hchildren, hgP, hgM, hextP, hextM⟩ :=
    calibration_layout_nofree hS' hχ.1 hch hper rfl hM' hlarge hIH' hω hωp hKspan hwin'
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
  have hBT0 : constantCoeff (diagU (χ.ω.compose (trialOuter r' (M' + 1) a Dk))) = 1 :=
    constantCoeff_diagU _
  have hRrel' : unitU (Prof.span PH) (antiT (Prof.properPaddedInverse PH)) jtSeries =
      ratioM PH (χ.ω.compose (trialOuter r' (M' + 1) a Dk)) *
        unitU (Prof.span PH) (antiT LT) jtSeries := by
    unfold ratioM
    rw [hUe', mul_assoc, PowerSeries.inv_mul_cancel _ (by rw [← hUe']; exact hUT'), mul_one]
  have hM0 := ratio_m_const PH (χ.ω.compose (trialOuter r' (M' + 1) a Dk))
  have hc0' : constantCoeff (ratioM PH (χ.ω.compose (trialOuter r' (M' + 1) a Dk))) ≠ 0 := by
    unfold ratioM; rw [hM0]; exact one_ne_zero
  have hRc : coeff 0 (ratioM PH (χ.ω.compose (trialOuter r' (M' + 1) a Dk))) = 1 := by
    rw [coeff_zero_eq_constantCoeff_apply]
    unfold ratioM; rw [hM0]
  -- the gridding of the turned ratio through the interval
  have hlt := hmaxl a₀ l hLC
  have hgR : GriddedBelow p (l * p + χ.ω.width + 1)
      (ratioM PH (χ.ω.compose (trialOuter r' (M' + 1) a Dk))) := by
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
      have hperR : χ.ω.rotate.period = (p : ℤ) := (MarkedInner.period_rotate _).trans hωp
      subst htl
      have h := extends_of_freeNative (P := PH.rotate) hlegR hperR hp2
        (SkewGluing.isConnectedSkew_rotate hA)
        (by rw [SkewGluing.span_rotate]; exact hTs) hnat
      rw [MarkedInner.rotate_compose hA.2.1 χ.ω,
        ratioM_eq_ratioP_rotate PH (hω.isConnectedSkew_compose hA), MarkedInner.width_rotate] at h
      exact gridded_through_of_free h ⟨rfl, rfl⟩ (by omega) hgM
  have hgRi := hgR.inv hp0.ne' hc0'
  -- the component against the trial
  obtain ⟨i0, hi0, hai, hsp⟩ := hchildren a₀ l hLC
  have hcd := hchd i0 hi0
  have hwc := windowsAgree_component_of_childData PH hω hωp (hlay.conn i0 hi0) hwin' hcd
  have hcutH := hcutH_of_largeComp PH p χ.ω.width a₀ l hLC
  have hcutL : IsCut LT (a₀ * p) ∧ IsCut LT (a₀ * p + (l * p + χ.ω.width + 1)) := by
    rw [← hai, ← hsp]
    exact hcutT i0 hi0
  have hselL : ∀ hw : a₀ * p + (l * p + χ.ω.width + 1) ≤ Prof.span PH + 1,
      winSel (a₀ * p) (l * p + χ.ω.width) hw (Finset.univ.image (Prof.properCol PH)) =
          winSel (a₀ * p) (l * p + χ.ω.width) hw CT ∧
        winSel (a₀ * p) (l * p + χ.ω.width) hw (Finset.univ.image (Prof.properRow PH)) =
          winSel (a₀ * p) (l * p + χ.ω.width) hw IT := by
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
    hS' hχ.1 hch hper rfl hp2 (by omega) hwp
    (by rw [← hM']; exact (Prof.span_cells (P := PF)).trans hspP₁)
  have hl1 : 1 ≤ l := by
    obtain ⟨A', B', hc', hl', hA', hB'⟩ := hLC
    by_contra hcon
    have : l = 0 := by omega
    subst this
    have hB'' : B' = a₀ * p + χ.ω.width := by rw [hB']; simp
    omega
  subst hai
  subst hsp
  have hys : (a i0 + span (Dk i0)) * p + χ.ω.width < Prof.span PH :=
    rows_lt_span PH (posComp_b hcd.2).1
  have hgp : a i0 * p + p ≤ (a i0 + span (Dk i0)) * p + χ.ω.width := by
    have e : (a i0 + span (Dk i0)) * p = a i0 * p + span (Dk i0) * p := by ring
    have : p ≤ span (Dk i0) * p := Nat.le_mul_of_pos_left p hl1
    omega
  obtain ⟨hC, hI, hCT, hIT⟩ := component_flags_of_windowsAgree PH hcd.2 hgp hwp hwc
  have hstart : Cell.headDev (antiT (Prof.properPaddedInverse PH)) p χ.ω.width
      (M' + 1 - a i0 - span (Dk i0)) = 0 := by
    refine headDev_turned_of_comp PH (g := a i0 * p)
      (y := (a i0 + span (Dk i0)) * p + χ.ω.width) (a := M' + 1 - a i0 - span (Dk i0))
      (by omega) hys.le hcd.2 hgp hwp ?_ cwT cpT hC hI hCT hIT
    rw [hspP]
    have h1 : (M' + 1) * p = (a i0 + span (Dk i0) + (M' + 1 - a i0 - span (Dk i0))) * p := by
      have : M' + 1 = a i0 + span (Dk i0) + (M' + 1 - a i0 - span (Dk i0)) := by omega
      rw [← this]
    have h2 : (a i0 + span (Dk i0) + (M' + 1 - a i0 - span (Dk i0))) * p =
        (a i0 + span (Dk i0)) * p + (M' + 1 - a i0 - span (Dk i0)) * p := by ring
    omega
  obtain ⟨hj', hb1, hb2, hb3⟩ := start_arith ha₀ hjM hend
  have hfin := headDev_of_coveredBlock (Prof.properPaddedInverse PH) LT hcb hc0' hRc hgR hgRi hstart
    (hDev (M' + 1 - a i0 - span (Dk i0)) hb1 hb3).2
    (hDev ((M' + 1 - a i0 - span (Dk i0)) + span (Dk i0)) (by omega) hb2).2
  rw [← hj'] at hfin
  exact hfin

/-- **The start case of `CoveredTurnedDevInd` at a head that is the span of a large component** (the
paper's `a = t`): the component starting at the mirror ends before `M`, so it is shorter than `j`, and
the component of span `j` is longer. -/
theorem coveredTurnedDevIndStart_of_span :
    ∀ n : ℕ, (∀ m < n, Ribbon.ThmPitchAt m) →
    ∀ (F : Diagram) (χ : Chart) (p : ℕ), IsProperLegalOfPitch χ p → χ.IsChartOf F →
      F.card = n → ¬ IsRibbon χ.D →
    ∀ (H : Diagram), IsConnectedSkew H → cellSchur H = cellSchur F →
    WindowsAgree p χ.ω.E H →
    ∀ {r : ℕ} (PH : Profile (r + 1)) (v : ℤ × ℤ), H = translate v PH.cells →
    ∀ {w : ℕ}, χ.ω.width = w →
    ∀ {M' : ℕ}, span χ.D = M' + 1 → ∀ j, 1 ≤ j → j < M' + 1 →
      (∃ a₁, LargeComp PH p w a₁ j) →
      (∃ a₀ l, LargeComp PH p w a₀ l ∧ a₀ = M' + 1 - j) →
      Cell.headDev (antiT (Prof.properPaddedInverse PH)) p w j = 0 := by
  intro n ih F χ p hχ hF hcardn hD H hH hS hwin r PH v hHv w hwid M' hM' j hj1 hjM ⟨a₁, hL1⟩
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
  exact coveredTurnedDevIndStart_gridded n ih F χ p hχ hF hcardn hD H hH hS hwin PH v hHv hwid hM'
    j hj1 hjM ⟨a₀, l, hLC, ha₀, Or.inl ⟨a₁, j, hL1, by omega⟩⟩

/-- **The start case of `CoveredTurnedDevInd` that is left**: the component starting at the mirror is a
greatest one and the head `l` is free in the turned read, so the ratio is gridded only below `t p + 1`. -/
def CoveredTurnedDevIndStartMax : Prop :=
  ∀ n : ℕ, (∀ m < n, Ribbon.ThmPitchAt m) →
  ∀ (F : Diagram) (χ : Chart) (p : ℕ), IsProperLegalOfPitch χ p → χ.IsChartOf F →
      F.card = n → ¬ IsRibbon χ.D →
    ∀ (H : Diagram), IsConnectedSkew H → cellSchur H = cellSchur F →
    WindowsAgree p χ.ω.E H →
    ∀ {r : ℕ} (PH : Profile (r + 1)) (v : ℤ × ℤ), H = translate v PH.cells →
    ∀ {w : ℕ}, χ.ω.width = w →
    ∀ {M' : ℕ}, span χ.D = M' + 1 → ∀ j, 1 ≤ j → j < M' + 1 →
      IsCut (Prof.properPaddedInverse PH) (j * p) →
      IsCut (Prof.properPaddedInverse PH) (j * p + (w + 1)) →
      ¬ (IsCut (Prof.properPaddedInverse PH) ((M' + 1 - j) * p) ∧
        IsCut (Prof.properPaddedInverse PH) ((M' + 1 - j) * p + (w + 1))) →
      (∃ a₀ l, LargeComp PH p w a₀ l ∧ a₀ = M' + 1 - j ∧
        ¬ ((∃ a₁ l₁, LargeComp PH p w a₁ l₁ ∧ l < l₁) ∨
          (∃ a₂ l₂, LargeComp PH.rotate p w a₂ l₂ ∧ 0 < a₂ ∧ a₂ ≤ l ∧ l ≤ a₂ + l₂) ∨
          ((∀ a₁ l₁, LargeComp PH p w a₁ l₁ → l₁ ≤ l) ∧
            FreeNative PH.rotate χ.ω.rotate p (M' + 1) l))) →
      Cell.headDev (antiT (Prof.properPaddedInverse PH)) p w j = 0

theorem coveredTurnedDevIndStart_of_max (hM : CoveredTurnedDevIndStartMax) :
    CoveredTurnedDevIndStart := by
  intro n ih F χ p hχ hF hcardn hD H hH hS hwin r PH v hHv w hwid M' hM' j hj1 hjM c1 c2 hmir
    ⟨a₀, l, hLC, ha₀⟩
  by_cases hg : (∃ a₁ l₁, LargeComp PH p w a₁ l₁ ∧ l < l₁) ∨
      (∃ a₂ l₂, LargeComp PH.rotate p w a₂ l₂ ∧ 0 < a₂ ∧ a₂ ≤ l ∧ l ≤ a₂ + l₂) ∨
      ((∀ a₁ l₁, LargeComp PH p w a₁ l₁ → l₁ ≤ l) ∧
        FreeNative PH.rotate χ.ω.rotate p (M' + 1) l)
  · exact coveredTurnedDevIndStart_gridded n ih F χ p hχ hF hcardn hD H hH hS hwin PH v hHv hwid hM'
      j hj1 hjM ⟨a₀, l, hLC, ha₀, hg⟩
  · exact hM n ih F χ p hχ hF hcardn hD H hH hS hwin PH v hHv hwid hM' j hj1 hjM c1 c2 hmir
      ⟨a₀, l, hLC, ha₀, hg⟩

theorem coveredTurnedDevInd_of_startMax (hM : CoveredTurnedDevIndStartMax) :
    Compensation.CoveredTurnedDevInd :=
  coveredTurnedDevInd_of_start (coveredTurnedDevIndStart_of_max hM)

/-- **`CoveredTurnedDevInd` at the heads `j = 1` and `j` the span of a large component** (the free heads
`a = 1`, `a = t` of `lem:free-action`): a theorem, with no input.  The mirror `M - j` is covered by a
large component, or the mate has none and every head is free; a covered mirror is an end head
(`coveredTurnedDevInd_end`), an interior head (`coveredTurnedDevInd_interior`) or a start
(`coveredTurnedDevIndStart_of_span`; the start of a component at `M - 1` does not occur). -/
theorem coveredTurnedDevInd_at :
    ∀ n : ℕ, (∀ m < n, Ribbon.ThmPitchAt m) →
    ∀ (F : Diagram) (χ : Chart) (p : ℕ), IsProperLegalOfPitch χ p → χ.IsChartOf F →
      F.card = n → ¬ IsRibbon χ.D →
    ∀ (H : Diagram), IsConnectedSkew H → cellSchur H = cellSchur F →
    WindowsAgree p χ.ω.E H →
    ∀ {r : ℕ} (PH : Profile (r + 1)) (v : ℤ × ℤ), H = translate v PH.cells →
    ∀ {w : ℕ}, χ.ω.width = w →
    ∀ {M' : ℕ}, span χ.D = M' + 1 → ∀ j, 1 ≤ j → j < M' + 1 →
      (j = 1 ∨ ∃ a₁, LargeComp PH p w a₁ j) →
      IsCut (Prof.properPaddedInverse PH) (j * p) →
      IsCut (Prof.properPaddedInverse PH) (j * p + (w + 1)) →
      ¬ (IsCut (Prof.properPaddedInverse PH) ((M' + 1 - j) * p) ∧
        IsCut (Prof.properPaddedInverse PH) ((M' + 1 - j) * p + (w + 1))) →
      Cell.headDev (antiT (Prof.properPaddedInverse PH)) p w j = 0 := by
  classical
  intro n ih F χ p hχ hF hcardn hD H hH hS hwin r PH v hHv w hwid M' hM' j hj1 hjM hjs c1 c2 hmir
  have hcov : ∃ a₀ l, LargeComp PH p w a₀ l ∧ a₀ ≤ M' + 1 - j ∧ M' + 1 - j ≤ a₀ + l := by
    subst hwid
    obtain ⟨m, PF, u, hu⟩ := exists_profile_succ_of_chart hχ hF hD
    have hS' : PF.schur = PH.schur := by
      have h1 : cellSchur H = PH.schur := by rw [hHv, cellSchur_translate, cellSchur_cells]
      have h2 : cellSchur F = PF.schur := by rw [hu, cellSchur_translate, cellSchur_cells]
      rw [← h1, ← h2]; exact hS.symm
    have hm : m + 1 = r + 1 := profile_index_eq PF PH hS'
    obtain rfl : m = r := by omega
    have hch0 := Cell.isChartOf_cells hF PF u hu
    have hω : χ.ω.IsLegal := hχ.1.2.2.2
    have hωp : χ.ω.period = (p : ℤ) := hχ.2
    have hwin' : WindowsAgree p χ.ω.E PH.cells := by
      have hne : H.Nonempty := hH.2.1
      have := windowsAgree_translate_right (Y := χ.ω.E) hne (-v) hwin
      rw [hHv, translate_translate_eq, neg_add_cancel, SkewGluing.translate_zero] at this
      exact this
    have hcard : PF.cells.card = n := by rw [← hcardn, hu, card_translate]
    obtain ⟨v', hv'⟩ := hch0
    have hIH' : ∀ (A B : ℕ) (h0 : IsPosComp (profRows PH, profCols PH) A B), p ≤ B - A →
        ∀ (S : Setting p χ.ω.width (B - A) (compProfile h0).schur PF PH) (k : ℕ), 1 ≤ k →
        k ≤ S.O₂.r → p + χ.ω.width < span (S.cellOf k) →
        ∃ χ' : Chart, χ'.IsProperLegal ∧ χ'.period = p ∧ χ'.ω.width = χ.ω.width ∧
          χ'.IsChartOf (S.cellOf k) :=
      fun A B h0 hl S k hk1 hk2 hsp => hIH_of_thmPitch hS' hχ hv' rfl h0 hl (hcard ▸ ih) S k hk1
        hk2 hsp
    have hch : χ.IsChartOf PF.cells := ⟨v', hv'⟩
    by_cases hex : ∃ a l, LargeComp PH p χ.ω.width a l
    · obtain ⟨a, l, A, B, h0, hl, -, -⟩ := hex
      exact mirror_covered hS' hχ.1 hch hχ.2 rfl hM' h0 hl hIH' hwin' (by omega) hmir
    · exfalso
      exact hmir (cuts_of_no_large hS' hχ.1 hch hχ.2 rfl hM' hIH' hwin' hex (M' + 1 - j) (by omega))
  obtain ⟨a₀, l, hc1, hlo, hhi⟩ := hcov
  have hp0 : 0 < p := by
    obtain ⟨-, -, -, hp2, -⟩ := IsProperLegalOfPitch.span_data hχ hF
    omega
  rcases Nat.lt_or_ge a₀ (M' + 1 - j) with h1 | h1
  · rcases Nat.lt_or_ge (M' + 1 - j) (a₀ + l) with h2 | h2
    · exact coveredTurnedDevInd_interior n ih F χ p hχ hF hcardn hD H hH hS hwin PH v hHv hwid hM'
        j hj1 hjM c1 c2 hmir ⟨a₀, l, hc1, h1, h2⟩
    · exact coveredTurnedDevInd_end n ih F χ p hχ hF hcardn hD H hH hS hwin PH v hHv hwid hM' j hj1
        hjM c1 c2 hmir ⟨a₀, l, hc1, by omega⟩
  · -- the mirror is the start of the component
    have ha₀ : a₀ = M' + 1 - j := by omega
    rcases hjs with rfl | hjs
    · exfalso
      have hsp : Prof.span PH = (M' + 1) * p + w := by
        subst hwid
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
        rw [span_eq_of_schur_eq' PH PF hS'.symm, hspP₁, hM']
      have h3 := largeComp_end_lt hp0 hsp hc1
      obtain ⟨-, -, -, -, hwp⟩ := IsProperLegalOfPitch.span_data hχ hF
      have hl1 : 1 ≤ l := by
        obtain ⟨A', B', hc', hl', hA', hB'⟩ := hc1
        by_contra hcon
        have : l = 0 := by omega
        subst this
        have hB'' : B' = a₀ * p + w := by rw [hB']; simp
        omega
      omega
    · exact coveredTurnedDevIndStart_of_span n ih F χ p hχ hF hcardn hD H hH hS hwin PH v hHv hwid hM'
        j hj1 hjM hjs ⟨a₀, l, hc1, ha₀⟩

/-- **The first sentence of `lem:free-action` at `a = t` in the turned read** (`FreeNative` of the head `t`
for the half-turned mark): the greatest large span `t` of the mate, the head `t` not covered in the turned
read.  This is the input that replaces `CoveredTurnedDevIndStartMax`. -/
def TurnedGreatestNative : Prop :=
  ∀ n : ℕ, (∀ m < n, Ribbon.ThmPitchAt m) →
  ∀ (F : Diagram) (χ : Chart) (p : ℕ), IsProperLegalOfPitch χ p → χ.IsChartOf F →
      F.card = n → ¬ IsRibbon χ.D →
    ∀ (H : Diagram), IsConnectedSkew H → cellSchur H = cellSchur F →
    WindowsAgree p χ.ω.E H →
    ∀ {r : ℕ} (PH : Profile (r + 1)) (v : ℤ × ℤ), H = translate v PH.cells →
    ∀ {w : ℕ}, χ.ω.width = w →
    ∀ {M' : ℕ}, span χ.D = M' + 1 → ∀ t,
      (∃ a₁, LargeComp PH p w a₁ t) → (∀ a₁ l₁, LargeComp PH p w a₁ l₁ → l₁ ≤ t) →
      ¬ (∃ a₂ l₂, LargeComp PH.rotate p w a₂ l₂ ∧ 0 < a₂ ∧ a₂ ≤ t ∧ t ≤ a₂ + l₂) →
      FreeNative PH.rotate χ.ω.rotate p (M' + 1) t

theorem coveredTurnedDevIndStart_of_tgn (hN : TurnedGreatestNative) : CoveredTurnedDevIndStart := by
  intro n ih F χ p hχ hF hcardn hD H hH hS hwin r PH v hHv w hwid M' hM' j hj1 hjM c1 c2 hmir
    ⟨a₀, l, hLC, ha₀⟩
  by_cases hg : (∃ a₁ l₁, LargeComp PH p w a₁ l₁ ∧ l < l₁) ∨
      (∃ a₂ l₂, LargeComp PH.rotate p w a₂ l₂ ∧ 0 < a₂ ∧ a₂ ≤ l ∧ l ≤ a₂ + l₂)
  · exact coveredTurnedDevIndStart_gridded n ih F χ p hχ hF hcardn hD H hH hS hwin PH v hHv hwid hM'
      j hj1 hjM ⟨a₀, l, hLC, ha₀, hg.elim Or.inl (fun h => Or.inr (Or.inl h))⟩
  · have hall : ∀ a₁ l₁, LargeComp PH p w a₁ l₁ → l₁ ≤ l := by
      intro a₁ l₁ h1
      by_contra hcon
      exact hg (Or.inl ⟨a₁, l₁, h1, by omega⟩)
    have h2 : ¬ ∃ a₂ l₂, LargeComp PH.rotate p w a₂ l₂ ∧ 0 < a₂ ∧ a₂ ≤ l ∧ l ≤ a₂ + l₂ :=
      fun h => hg (Or.inr h)
    have hnat := hN n ih F χ p hχ hF hcardn hD H hH hS hwin PH v hHv hwid hM' l ⟨a₀, hLC⟩ hall h2
    exact coveredTurnedDevIndStart_gridded n ih F χ p hχ hF hcardn hD H hH hS hwin PH v hHv hwid hM'
      j hj1 hjM ⟨a₀, l, hLC, ha₀, Or.inr (Or.inr ⟨hall, hnat⟩)⟩

theorem coveredTurnedDevInd_of_tgn (hN : TurnedGreatestNative) : Compensation.CoveredTurnedDevInd :=
  coveredTurnedDevInd_of_start (coveredTurnedDevIndStart_of_tgn hN)

end SkewRestorationClock.Grid
