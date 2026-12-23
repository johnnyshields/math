/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Grid/CoveredTurnedCov.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Grid.CoveredTurnedCases
import SkewRestorationClock.Grid.FreeActionCoveredOpp
import SkewRestorationClock.Cell.CrossFree

/-!
# A mirror that is not a free square is covered by a large component

Formalizes `shields-2026-skew-restoration-clock.tex`, «The whole cell and the first internal head»
(`lem:cell-blocks`: "Free heads have their two actual cuts") for a mate with no large component.

`cuts_of_no_large`: on a chart source with a Schur mate with no large component, every head `i ≤ M`
has both cuts: the hypotheses `hcells` and `hKwin` of `freeHeadCuts_of_cells` are vacuous
(`LargeOnGrid` turns a component of span at least `p` into a large component), and the words of the
first and last windows of the mate are those of the profile of the inner (`words_of_windowsAgree`,
`wordX_cellProfile`).  `coveredTurnedDevInd_of_cov`: `CoveredTurnedDevInd` follows from
`CoveredTurnedDevIndCov`: a non-square mirror is covered by a large component (`mirror_covered` if
some large component exists, `cuts_of_no_large` otherwise).

Sorry-free.
-/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows
  SkewRestorationClock.Ribbon SkewRestorationClock.Words SkewRestorationClock.Strip
  SkewRestorationClock.Cell SkewRestorationClock.Compensation SkewRestorationClock.Domino
  SkewRestorationClock.Probes PowerSeries Matrix

set_option maxHeartbeats 3200000

theorem cuts_of_no_large {r p w M : ℕ} {P₁ P₂ : Profile (r + 1)}
    (hS : P₁.schur = P₂.schur) {χ : Chart} (hχ : χ.IsProperLegal) (hch : χ.IsChartOf P₁.cells)
    (hper : χ.period = p) (hwid : χ.ω.width = w) (hspD : span χ.D = M)
    (hIH : ∀ (A B : ℕ) (h0 : IsPosComp (profRows P₂, profCols P₂) A B), p ≤ B - A →
      ∀ (S : Setting p w (B - A) (compProfile h0).schur P₁ P₂) (k : ℕ), 1 ≤ k →
      k ≤ S.O₂.r → p + w < span (S.cellOf k) →
      ∃ χ' : Chart, χ'.IsProperLegal ∧ χ'.period = p ∧ χ'.ω.width = w ∧
        χ'.IsChartOf (S.cellOf k))
    (hKwin : WindowsAgree p χ.ω.E P₂.cells)
    (hnoL : ¬ ∃ a l, LargeComp P₂ p w a l) :
    ∀ i ≤ M, IsCut (Prof.properPaddedInverse P₂) (i * p) ∧
      IsCut (Prof.properPaddedInverse P₂) (i * p + (w + 1)) := by
  classical
  have hω : χ.ω.IsLegal := hχ.2.2.2
  have hωp : χ.ω.period = (p : ℤ) := by rw [← hper]; rfl
  obtain ⟨hspF, -, hM2, hp2, hwp⟩ := IsProperLegalOfPitch.span_data ⟨hχ, hper⟩ hch
  rw [hspD, hwid] at hspF
  rw [hwid] at hwp
  rw [hspD] at hM2
  have hKspan : span χ.ω.E = p + w := by
    have hspE : (span χ.ω.E : ℤ) = χ.ω.period + χ.ω.width := hω.1.span_eq
    rw [hωp, hwid] at hspE
    exact_mod_cast hspE
  have hp0 : 0 < p := by omega
  obtain ⟨hgrid, -⟩ := chart_source_children hS hχ hch hper hwid hspD hIH hω hωp hKspan hKwin
  have hnolarge : ∀ A B, IsPosComp (profRows P₂, profCols P₂) A B → p ≤ B - A → False := by
    intro A B h hl
    obtain ⟨a, l, hA, hB⟩ := hgrid A B h hl
    exact hnoL ⟨a, l, A, B, h, hl, hA, hB⟩
  have hspP₂ : Prof.span P₂ = M * p + w := by
    rw [span_eq_of_schur_eq' P₂ P₁ hS.symm]
    exact (Prof.span_cells (P := P₁)).symm.trans hspF
  -- the profile of the inner
  have hE : IsConnectedSkew χ.ω.E := hω.1.1
  have hPc := P₂.isConnectedSkew_cells
  have hspPc : span P₂.cells = Prof.span P₂ := Prof.span_cells
  have hpP : p ≤ span P₂.cells := by
    rw [hspPc, hspP₂]
    have : p ≤ M * p := Nat.le_mul_of_pos_left p (by omega)
    omega
  obtain ⟨e1, e2⟩ := words_of_windowsAgree hE hPc hp0 (by omega) hpP hKwin
  have hsK : Prof.span (cellProfile χ.ω.E).2 = p + w := by
    rw [span_cellProfile hE]; exact hKspan
  have hKc : IsConnectedSkew (cellProfile χ.ω.E).2.cells := (cellProfile χ.ω.E).2.isConnectedSkew_cells
  have hini : ∀ j, j < p → wordX P₂.cells j = wordX (cellProfile χ.ω.E).2.cells j ∧
      wordY P₂.cells j = wordY (cellProfile χ.ω.E).2.cells j := by
    intro j hj
    rw [← wordX_cellProfile hE, ← wordY_cellProfile hE]
    rcases Nat.eq_zero_or_pos j with rfl | hj1
    · rw [wordX_zero, wordX_zero, wordY_zero, wordY_zero]; exact ⟨rfl, rfl⟩
    · exact ⟨(e1 j hj1 hj).1.symm, (e1 j hj1 hj).2.symm⟩
  have hterm : ∀ c, c < p → wordX P₂.cells (Prof.span P₂ - c) =
        wordX (cellProfile χ.ω.E).2.cells (p + w - c) ∧
      wordY P₂.cells (Prof.span P₂ - c) = wordY (cellProfile χ.ω.E).2.cells (p + w - c) := by
    intro c hc
    rw [← wordX_cellProfile hE, ← wordY_cellProfile hE]
    rcases Nat.eq_zero_or_pos c with rfl | hc1
    · rw [Nat.sub_zero, Nat.sub_zero, ← hspPc, wordX_span hPc, wordY_span hPc, ← hKspan,
        wordX_span hE, wordY_span hE]
      exact ⟨rfl, rfl⟩
    · have h := e2 c hc1 hc
      rw [hKspan, hspPc] at h
      exact ⟨h.1.symm, h.2.symm⟩
  have hfc := freeHeadCuts_of_cells (cellProfile χ.ω.E).2 hS hχ hch hper hwid hspD hsK hini hterm
    (fun A B h hl => absurd (hnolarge A B h hl) id)
    (fun g h => absurd (hnolarge g (g + (p + w)) h (by omega)) id)
  intro i hi
  exact hfc i hi (fun ⟨a, l, h, _⟩ => hnoL ⟨a, l, h⟩)

theorem coveredTurnedDevInd_of_cov (hC : CoveredTurnedDevIndCov) : Compensation.CoveredTurnedDevInd := by
  classical
  intro n ih F χ p hχ hF hcardn hD H hH hS hwin r PH v hHv w hwid M' hM' j hj1 hjM c1 c2 hmir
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
      rw [hHv, translate_translate_eq, neg_add_cancel, translate_zero] at this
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
  exact hC n ih F χ p hχ hF hcardn hD H hH hS hwin PH v hHv hwid hM' j hj1 hjM c1 c2 hmir hcov

/-- **`CoveredTurnedDevInd` from the start case alone.** -/
theorem coveredTurnedDevInd_of_start (hS : CoveredTurnedDevIndStart) :
    Compensation.CoveredTurnedDevInd :=
  coveredTurnedDevInd_of_cov (coveredTurnedDevIndCov_of_start hS)

end SkewRestorationClock.Grid
