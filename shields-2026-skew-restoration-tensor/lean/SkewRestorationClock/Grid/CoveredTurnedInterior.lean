/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Grid/CoveredTurnedInterior.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Grid.CoveredTurnedInd
import SkewRestorationClock.Grid.FreeActionTurnedFinal
import SkewRestorationClock.Grid.FreeCutsCalibrated
import SkewRestorationClock.Grid.FreeActionGriddedS
import SkewRestorationClock.Grid.FreeCutsSmall

/-!
# `CoveredTurnedDevInd` at an interior head of a large component

Formalizes `shields-2026-skew-restoration-clock.tex`, «Compensated inputs and the last column»
(the clause "a free head opposite a covered one is native") with `lem:calibration`, `lem:strip`.

`CoveredTurnedDevIndInt` is `Compensation.CoveredTurnedDevInd` with one extra hypothesis: a large
component `LargeComp PH p w a₀ l` with `a₀ < M' + 1 - j < a₀ + l` (the mirror is interior to it).
`coveredTurnedDevInd_interior` proves it: the child data and the windows of the component come from
the induction hypothesis (`chart_source_children`), the child `⟨D, ω⟩` is a proper legal chart whose
profile is that of the component (equal words, `eq_translate_of_bits`), the ratio is the calibrated
trial ratio (`lem_calibration_chart_source_ext`, gridded below `t p + 1`), and
`headDev_turned_interior_of_trial` applies.

Sorry-free.
-/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows
  SkewRestorationClock.Ribbon SkewRestorationClock.Words SkewRestorationClock.Strip
  SkewRestorationClock.Cell SkewRestorationClock.Compensation SkewRestorationClock.Domino
  SkewRestorationClock.Probes PowerSeries Matrix

set_option maxHeartbeats 3200000

def CoveredTurnedDevIndInt : Prop :=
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
      (∃ a₀ l, LargeComp PH p w a₀ l ∧ a₀ < M' + 1 - j ∧ M' + 1 - j < a₀ + l) →
      Cell.headDev (antiT (Prof.properPaddedInverse PH)) p w j = 0

theorem eq_translate_of_words {B₁ B₂ : Diagram} (h₁ : IsConnectedSkew B₁) (h₂ : IsConnectedSkew B₂)
    (hN : span B₁ = span B₂)
    (hw : ∀ k, 1 ≤ k → k < span B₁ → wordX B₁ k = wordX B₂ k ∧ wordY B₁ k = wordY B₂ k) :
    ∃ v, B₂ = translate v B₁ := by
  refine eq_translate_of_bits h₁ h₂ hN (fun k hk1 hk2 => ?_) (fun k hk1 hk2 => ?_)
  · have := (hw k hk1 hk2).2
    simp only [wordY, if_neg (by omega : ¬ k = 0), if_pos hk2, if_pos (by omega : k < span B₂)] at this
    exact this
  · have := (hw k hk1 hk2).1
    simp only [wordX, if_neg (by omega : ¬ k = 0), if_pos hk2, if_pos (by omega : k < span B₂)] at this
    exact this

theorem coveredTurnedDevInd_interior : CoveredTurnedDevIndInt := by
  classical
  intro n ih F χ p hχ hF hcardn hD H hH hS hwin r PH v hHv w hwid M' hM' j hj1 hjM c1 c2 hmir hint
  subst hwid
  obtain ⟨a₀, l, hc1, hlo, hhi⟩ := hint
  obtain ⟨m, PF, u, hu⟩ := exists_profile_succ_of_chart hχ hF hD
  have hS' : PF.schur = PH.schur := by
    have h1 : cellSchur H = PH.schur := by rw [hHv, cellSchur_translate, cellSchur_cells]
    have h2 : cellSchur F = PF.schur := by rw [hu, cellSchur_translate, cellSchur_cells]
    rw [← h1, ← h2]; exact hS.symm
  have hm : m + 1 = r + 1 := profile_index_eq PF PH hS'
  obtain rfl : m = r := by omega
  have hch : χ.IsChartOf PF.cells := Cell.isChartOf_cells hF PF u hu
  have hω : χ.ω.IsLegal := hχ.1.2.2.2
  have hωp : χ.ω.period = (p : ℤ) := hχ.2
  obtain ⟨hspF, -, hM2, hp2, hwp⟩ := IsProperLegalOfPitch.span_data hχ hF
  have hKspan : span χ.ω.E = p + χ.ω.width := by
    have hspE : (span χ.ω.E : ℤ) = χ.ω.period + χ.ω.width := hω.1.span_eq
    rw [hωp] at hspE
    exact_mod_cast hspE
  have hwin' : WindowsAgree p χ.ω.E PH.cells := by
    have hne : H.Nonempty := hH.2.1
    have := windowsAgree_translate_right (Y := χ.ω.E) hne (-v) hwin
    rw [hHv, translate_translate_eq, neg_add_cancel, translate_zero] at this
    exact this
  have hcard : PF.cells.card = n := by rw [← hcardn, hu, card_translate]
  obtain ⟨v', hv'⟩ := hch
  have hIH' : ∀ (A B : ℕ) (h0 : IsPosComp (profRows PH, profCols PH) A B), p ≤ B - A →
      ∀ (S : Setting p χ.ω.width (B - A) (compProfile h0).schur PF PH) (k : ℕ), 1 ≤ k →
      k ≤ S.O₂.r → p + χ.ω.width < span (S.cellOf k) →
      ∃ χ' : Chart, χ'.IsProperLegal ∧ χ'.period = p ∧ χ'.ω.width = χ.ω.width ∧
        χ'.IsChartOf (S.cellOf k) :=
    fun A B h0 hl S k hk1 hk2 hsp => hIH_of_thmPitch hS' hχ hv' rfl h0 hl (hcard ▸ ih) S k hk1 hk2 hsp
  have hch : χ.IsChartOf PF.cells := ⟨v', hv'⟩
  obtain ⟨-, hkids⟩ := chart_source_children hS' hχ.1 hch hχ.2 rfl hM' hIH' hω hωp hKspan hwin'
  obtain ⟨D, hD', hsD, hcd⟩ := hkids_of_charts (ω := χ.ω) (p := p) (w := χ.ω.width) hω hωp hkids
    a₀ l hc1
  have hflags := component_flags_of_childData PH hω hωp hD' hwin' hcd
  rw [hsD] at hflags
  have hspPH : Prof.span PH = (M' + 1) * p + χ.ω.width := by
    have hspP₁ : Prof.span PF = span χ.D * p + χ.ω.width := by
      have : span PF.cells = span F := by rw [hu, SkewGluing.span_translate]
      exact (Prof.span_cells (P := PF)).symm.trans (this.trans hspF)
    rw [span_eq_of_schur_eq' PH PF hS'.symm, hspP₁, hM']
  have hlt := largeComp_end_lt (by omega) hspPH hc1
  have hl2 : 2 ≤ l := by omega
  obtain ⟨hpc0, hpcb⟩ := hcd
  rw [hsD] at hpcb
  have hsDl : span D = l := hsD
  -- the chart of the component
  have hDcard : 2 ≤ D.card := le_trans (by omega) (span_le_card' D)
  have hχY : IsProperLegalOfPitch (⟨D, χ.ω⟩ : Chart) p :=
    ⟨⟨hD', hDcard, hχ.1.2.2.1, hω⟩, hχ.2⟩
  -- the profile of the component is that of `ω ∘ D`
  have hB : IsConnectedSkew (χ.ω.compose D) := hω.isConnectedSkew_compose hD'
  have hspB : span (χ.ω.compose D) = l * p + χ.ω.width := by
    rw [span_compose_nat hω hωp hD', hsDl]
  have hYc : IsConnectedSkew (compProfile hpcb).cells := isConnectedSkew_compProfile hpcb
  have hsplit : (a₀ + l) * p = a₀ * p + l * p := by ring
  have hspY : span (compProfile hpcb).cells = l * p + χ.ω.width := by
    have h1 : span (compProfile hpcb).cells = Prof.span (compProfile hpcb) := Prof.span_cells
    rw [h1, span_compProfile (h := hpcb)]
    omega
  obtain ⟨v₀, hv₀⟩ := eq_translate_of_words hB hYc (by rw [hspB, hspY]) (fun k hk1 hk2 => by
    rw [hspB] at hk2
    have t := trailing_window_words PH hpcb (j := k) (by omega)
    have c := hpc0 k (by rw [hsDl]; omega)
    exact ⟨by rw [← t.1, c.1], by rw [← t.2, c.2]⟩)
  have hchY : (⟨D, χ.ω⟩ : Chart).IsChartOf (compProfile hpcb).cells := ⟨v₀, hv₀⟩
  have e : cellProfile (χ.ω.compose D) = ⟨_, compProfile hpcb⟩ := by
    have e1 := cellProfile_translate hB v₀
    have e2 := cellProfile_translate_cells (compProfile hpcb) 0
    rw [SkewGluing.translate_zero] at e2
    rw [← e1, ← hv₀]
    exact e2
  -- the calibrated trial
  have hlarge : ∃ A B, IsPosComp (profRows PH, profCols PH) A B ∧ p ≤ B - A :=
    ⟨a₀ * p, (a₀ + l) * p + χ.ω.width, hpcb, by
      have : p ≤ l * p := Nat.le_mul_of_pos_left p (by omega)
      omega⟩
  have hfree := freeHeadCuts_chart_source hS' hχ.1 hch hχ.2 rfl hM' hlarge hIH' hω hωp hKspan hwin'
  have hSmall : NoSmallCrossing PH p χ.ω.width := noSmallCrossing_of_freeHeadCuts hwp hspPH hfree
  obtain ⟨t, ht1, hmA, hmax, r', a', Dk, hlay, hextp, hextm, hgp, hgm⟩ :=
    lem_calibration_chart_source_ext hS' hχ.1 hch hχ.2 rfl hM' hlarge hIH' hω hωp hKspan hwin'
      hSmall
  have hlt' := hmax a₀ l hc1
  have hTc := trialOuter_connected hlay
  have hTs := trialOuter_span hlay
  have hMpos : 0 < M' + 1 + 1 := by omega
  -- the cuts of the turned board
  obtain ⟨⟨-, cwT⟩, ⟨-, cpT⟩, -, -⟩ := chart_source_end_cuts_of_lt (M' := M') (P₁ := PF)
    (P₂ := PH) hS' hχ.1 (⟨v', hv'⟩ : χ.IsChartOf PF.cells) hχ.2 rfl hp2 (by omega) hwp
    (by
      have hspP₁ : Prof.span PF = span χ.D * p + χ.ω.width := by
        have : span PF.cells = span F := by rw [hu, SkewGluing.span_translate]
        exact (Prof.span_cells (P := PF)).symm.trans (this.trans hspF)
      rw [hM'] at hspP₁
      exact (Prof.span_cells (P := PF)).trans hspP₁)
  -- the head and its position in the reflected component
  obtain ⟨hC, hI, hCT, hIT⟩ := hflags
  set k := a₀ + l + j - (M' + 1) with hkdef
  have hk1 : 1 ≤ k := by omega
  have hkl : k + 1 ≤ l := by omega
  have hd : M' + 1 = a₀ + l + (j - k) := by omega
  have hjk : j = (j - k) + k := by omega
  have hMp : (M' + 1) * p = (a₀ + l) * p + (j - k) * p := by rw [hd]; ring
  have hjp : j * p = (j - k) * p + k * p := by
    conv_lhs => rw [hjk]
    ring
  have hys : (a₀ + l) * p + χ.ω.width < Prof.span PH := rows_lt_span PH (posComp_b hpcb).1
  have hkp : (k + 1) * p ≤ l * p := Nat.mul_le_mul_right p hkl
  have hkp' : (k + 1) * p = k * p + p := by ring
  have hlp : l * p ≤ (M' + 1) * p := Nat.mul_le_mul_right p (by omega)
  have htp : l ≤ t := hlt'
  have htp' : (k + 1) * p ≤ t * p := Nat.mul_le_mul_right p (by omega)
  have hgp0 : a₀ * p + p ≤ (a₀ + l) * p + χ.ω.width := by
    have : p ≤ l * p := Nat.le_mul_of_pos_left p (by omega)
    omega
  refine headDev_turned_interior_of_trial PH (g := a₀ * p) (y := (a₀ + l) * p + χ.ω.width)
    (a := j) (k := k) (by omega) hys.le hpcb hgp0 hwp cwT cpT hC hI hCT hIT ?_ ?_
    ⟨D, χ.ω⟩ hχY hchY rfl hk1 (by simp only []; omega) hω hωp hp2 hD' hTc
    (rowOuter_connected (M' + 1 + 1) hMpos) hsDl hTs (span_rowOuter (M' + 1 + 1) hMpos)
    (by omega) (by omega) (fun i h1 _ => wordY_rowOuter (M' + 1 + 1) hMpos i h1) e ?_ ?_ ?_
  · rw [hspPH]; omega
  · omega
  · omega
  · omega
  · exact (hgm).mono (by omega)

end SkewRestorationClock.Grid
