/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Grid/CoveredTurnedIndK.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Grid.CoveredTurnedInd

/-!
# The turned head at the end of a covered component, with the mark of the mate

Formalizes `shields-2026-skew-restoration-clock.tex`, «Compensated inputs and the last column»
(`lem:free-action`) and «Private return» (`lem:windows`).

The statements of `CoveredTurnedInd` take the windows of the mark `χ.ω` of the source against the mate.  Here the
mark of the mate is a legal mark `ωK` of pitch `p` on a diagram `K` of span `p + w` with the windows of the
mate (`lem:windows`: `K` is the mate's own inner); the source keeps its chart `χ`.

Sorry-free.
-/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows
  SkewRestorationClock.Ribbon SkewRestorationClock.Words SkewRestorationClock.Strip
  SkewRestorationClock.Cell SkewRestorationClock.Compensation SkewRestorationClock.Domino
  SkewRestorationClock.Probes PowerSeries Matrix

set_option maxHeartbeats 1600000

def CoveredTurnedDevEndK : Prop :=
  ∀ (F : Diagram) (χ : Chart) (p : ℕ), IsProperLegalOfPitch χ p → χ.IsChartOf F → ¬ IsRibbon χ.D →
    ∀ (H : Diagram), IsConnectedSkew H → cellSchur H = cellSchur F →
    ∀ (ωK : MarkedInner), ωK.IsLegal → ωK.period = p → WindowsAgree p ωK.E H →
    ∀ {r : ℕ} (PH : Profile (r + 1)) (v : ℤ × ℤ), H = translate v PH.cells →
    ∀ {w : ℕ}, χ.ω.width = w → ωK.width = w →
    ∀ {M' : ℕ}, span χ.D = M' + 1 → ∀ j, 1 ≤ j → j < M' + 1 →
      IsCut (Prof.properPaddedInverse PH) (j * p) →
      IsCut (Prof.properPaddedInverse PH) (j * p + (w + 1)) →
      ¬ (IsCut (Prof.properPaddedInverse PH) ((M' + 1 - j) * p) ∧
        IsCut (Prof.properPaddedInverse PH) ((M' + 1 - j) * p + (w + 1))) →
      (∃ (a₀ l : ℕ) (hc : IsPosComp (profRows PH, profCols PH) (a₀ * p) ((a₀ + l) * p + w)),
        1 ≤ l ∧ a₀ + l = M' + 1 - j ∧ WindowsAgree p (compProfile hc).cells PH.cells) →
      Cell.headDev (antiT (Prof.properPaddedInverse PH)) p w j = 0

theorem coveredTurnedDevEndK : CoveredTurnedDevEndK := by
  classical
  intro F χ p hχ hF hD H hH hS ωK hωK hperK hwin r PH v hHv w hwid hwK M' hM' j hj1 hjM c1 c2 hmir hend
  subst hwid
  obtain ⟨a₀, l, hc, hl1, hmj, hwinc⟩ := hend
  obtain ⟨m, PF, u, hu⟩ := exists_profile_succ_of_chart hχ hF hD
  have hS' : PF.schur = PH.schur := by
    have h1 : cellSchur H = PH.schur := by rw [hHv, cellSchur_translate, cellSchur_cells]
    have h2 : cellSchur F = PF.schur := by rw [hu, cellSchur_translate, cellSchur_cells]
    rw [← h1, ← h2]; exact hS.symm
  have hm : m + 1 = r + 1 := profile_index_eq PF PH hS'
  obtain rfl : m = r := by omega
  have hch : χ.IsChartOf PF.cells := Cell.isChartOf_cells hF PF u hu
  obtain ⟨hspF, -, hM2, hp2, hwp⟩ := IsProperLegalOfPitch.span_data hχ hF
  have hspP₁ : Prof.span PF = span χ.D * p + χ.ω.width := by
    have : span PF.cells = span F := by rw [hu, SkewGluing.span_translate]
    exact (Prof.span_cells (P := PF)).symm.trans (this.trans hspF)
  have hspPH : Prof.span PH = (M' + 1) * p + χ.ω.width := by
    rw [span_eq_of_schur_eq' PH PF hS'.symm, hspP₁, hM']
  obtain ⟨⟨-, cwT⟩, ⟨-, cpT⟩, -, -⟩ := chart_source_end_cuts_of_lt (M' := M') (P₁ := PF) (P₂ := PH)
    hS' hχ.1 hch hχ.2 rfl hp2 (by omega) hwp
    (by rw [← hM']; exact (Prof.span_cells (P := PF)).trans hspP₁)
  have hys : (a₀ + l) * p + χ.ω.width < Prof.span PH := rows_lt_span PH (posComp_b hc).1
  have hgp : a₀ * p + p ≤ (a₀ + l) * p + χ.ω.width := by
    have e : (a₀ + l) * p = a₀ * p + l * p := by ring
    have : p ≤ l * p := Nat.le_mul_of_pos_left p hl1
    omega
  obtain ⟨hC, hI, hCT, hIT⟩ := component_flags_of_windowsAgree PH hc hgp hwp hwinc
  refine headDev_turned_of_comp PH (g := a₀ * p) (y := (a₀ + l) * p + χ.ω.width) (a := j)
    (by omega) hys.le hc hgp hwp ?_ cwT cpT hC hI hCT hIT
  rw [hspPH]
  have h1 : (M' + 1) * p = (a₀ + l + j) * p := by
    have : M' + 1 = a₀ + l + j := by omega
    rw [this]
  have h2 : (a₀ + l + j) * p = (a₀ + l) * p + j * p := by ring
  omega


def CoveredTurnedDevIndEndK : Prop :=
  ∀ n : ℕ, (∀ m < n, Ribbon.ThmPitchAt m) →
  ∀ (F : Diagram) (χ : Chart) (p : ℕ), IsProperLegalOfPitch χ p → χ.IsChartOf F →
      F.card = n → ¬ IsRibbon χ.D →
    ∀ (H : Diagram), IsConnectedSkew H → cellSchur H = cellSchur F →
    ∀ (ωK : MarkedInner), ωK.IsLegal → ωK.period = p → WindowsAgree p ωK.E H →
    ∀ {r : ℕ} (PH : Profile (r + 1)) (v : ℤ × ℤ), H = translate v PH.cells →
    ∀ {w : ℕ}, χ.ω.width = w → ωK.width = w →
    ∀ {M' : ℕ}, span χ.D = M' + 1 → ∀ j, 1 ≤ j → j < M' + 1 →
      IsCut (Prof.properPaddedInverse PH) (j * p) →
      IsCut (Prof.properPaddedInverse PH) (j * p + (w + 1)) →
      ¬ (IsCut (Prof.properPaddedInverse PH) ((M' + 1 - j) * p) ∧
        IsCut (Prof.properPaddedInverse PH) ((M' + 1 - j) * p + (w + 1))) →
      (∃ a₀ l, LargeComp PH p w a₀ l ∧ a₀ + l = M' + 1 - j) →
      Cell.headDev (antiT (Prof.properPaddedInverse PH)) p w j = 0

theorem coveredTurnedDevIndK_end : CoveredTurnedDevIndEndK := by
  classical
  intro n ih F χ p hχ hF hcardn hD H hH hS ωK hωK hperK hwin r PH v hHv w hwid hwK M' hM' j hj1 hjM c1 c2 hmir hend
  subst hwK
  obtain ⟨a₀, l, hc1, hmj⟩ := hend
  obtain ⟨m, PF, u, hu⟩ := exists_profile_succ_of_chart hχ hF hD
  have hS' : PF.schur = PH.schur := by
    have h1 : cellSchur H = PH.schur := by rw [hHv, cellSchur_translate, cellSchur_cells]
    have h2 : cellSchur F = PF.schur := by rw [hu, cellSchur_translate, cellSchur_cells]
    rw [← h1, ← h2]; exact hS.symm
  have hm : m + 1 = r + 1 := profile_index_eq PF PH hS'
  obtain rfl : m = r := by omega
  have hch : χ.IsChartOf PF.cells := Cell.isChartOf_cells hF PF u hu
  have hω : ωK.IsLegal := hωK
  have hωp : ωK.period = (p : ℤ) := hperK
  obtain ⟨-, -, hM2, hp2, hwp⟩ := IsProperLegalOfPitch.span_data hχ hF
  have hKspan : span ωK.E = p + ωK.width := by
    have hspE : (span ωK.E : ℤ) = ωK.period + ωK.width := hω.1.span_eq
    rw [hωp] at hspE
    exact_mod_cast hspE
  have hwin' : WindowsAgree p ωK.E PH.cells := by
    have hne : H.Nonempty := hH.2.1
    have := windowsAgree_translate_right (Y := ωK.E) hne (-v) hwin
    rw [hHv, translate_translate_eq, neg_add_cancel, translate_zero] at this
    exact this
  have hcard : PF.cells.card = n := by rw [← hcardn, hu, card_translate]
  obtain ⟨v', hv'⟩ := hch
  have hIH' : ∀ (A B : ℕ) (h0 : IsPosComp (profRows PH, profCols PH) A B), p ≤ B - A →
      ∀ (S : Setting p ωK.width (B - A) (compProfile h0).schur PF PH) (k : ℕ), 1 ≤ k →
      k ≤ S.O₂.r → p + ωK.width < span (S.cellOf k) →
      ∃ χ' : Chart, χ'.IsProperLegal ∧ χ'.period = p ∧ χ'.ω.width = ωK.width ∧
        χ'.IsChartOf (S.cellOf k) :=
    fun A B h0 hl S k hk1 hk2 hsp => hIH_of_thmPitch hS' hχ hv' hwid h0 hl (hcard ▸ ih) S k hk1 hk2 hsp
  have hch : χ.IsChartOf PF.cells := ⟨v', hv'⟩
  obtain ⟨-, hkids⟩ := chart_source_children hS' hχ.1 hch hχ.2 hwid hM' hIH' hω hωp hKspan hwin'
  obtain ⟨D, hD', hsD, hcd⟩ := hkids_of_charts (ω := ωK) (p := p) (w := ωK.width) hω hωp hkids
    a₀ l hc1
  have hwc := windowsAgree_component_of_childData PH hω hωp hD' hwin' hcd
  have hl1 : 1 ≤ l := by
    obtain ⟨A', B', hc', hl', hA', hB'⟩ := hc1
    by_contra hcon
    have : l = 0 := by omega
    subst this
    have hB'' : B' = a₀ * p + ωK.width := by rw [hB']; simp
    omega
  subst hsD
  exact coveredTurnedDevEndK F χ p hχ hF hD H hH hS ωK hωK hperK hwin PH v hHv hwid rfl hM' j hj1 hjM c1 c2 hmir
    ⟨a₀, span D, hcd.2, hl1, hmj, hwc⟩



end SkewRestorationClock.Grid
