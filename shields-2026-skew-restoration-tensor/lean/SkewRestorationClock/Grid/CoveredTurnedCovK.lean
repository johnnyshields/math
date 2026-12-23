/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Grid/CoveredTurnedCovK.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Grid.CoveredTurnedCov
import SkewRestorationClock.Grid.CoveredTurnedInteriorK

/-!
# A mirror that is not a free square is covered, with the mark of the mate

Formalizes `shields-2026-skew-restoration-clock.tex`, «The whole cell and the first internal head»
(`lem:cell-blocks`: "Free heads have their two actual cuts").

`CoveredTurnedDevIndK` is `Compensation.CoveredTurnedDevInd` with the mark of the mate a legal mark `ωK` of
pitch `p` with the windows of the mate (`lem:windows`), not the mark `χ.ω` of the source.  `mirror_coveredK`,
`cuts_of_no_largeK`, `coveredTurnedDevIndK_of_cov`: the cases of a covered mirror (end, interior; the start
case `CoveredTurnedDevIndStartK` is the input) and of a mirror covered by no large component.

Sorry-free.
-/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows
  SkewRestorationClock.Ribbon SkewRestorationClock.Words SkewRestorationClock.Strip
  SkewRestorationClock.Cell SkewRestorationClock.Compensation SkewRestorationClock.Domino
  SkewRestorationClock.Probes PowerSeries Matrix

set_option maxHeartbeats 3200000

def CoveredTurnedDevIndK : Prop :=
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
      Cell.headDev (antiT (Prof.properPaddedInverse PH)) p w j = 0

def CoveredTurnedDevIndCovK : Prop :=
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
      (∃ a₀ l, LargeComp PH p w a₀ l ∧ a₀ ≤ M' + 1 - j ∧ M' + 1 - j ≤ a₀ + l) →
      Cell.headDev (antiT (Prof.properPaddedInverse PH)) p w j = 0

def CoveredTurnedDevIndStartK : Prop :=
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
      (∃ a₀ l, LargeComp PH p w a₀ l ∧ a₀ = M' + 1 - j) →
      Cell.headDev (antiT (Prof.properPaddedInverse PH)) p w j = 0


theorem mirror_coveredK {r p w M j : ℕ} {P₁ P₂ : Profile (r + 1)}
    (hS : P₁.schur = P₂.schur) {χ : Chart} (hχ : χ.IsProperLegal) (hch : χ.IsChartOf P₁.cells)
    (hper : χ.period = p) (hwid : χ.ω.width = w) (hspD : span χ.D = M)
    {A B : ℕ} (h0 : IsPosComp (profRows P₂, profCols P₂) A B) (hl : p ≤ B - A)
    (hIH : ∀ (A B : ℕ) (h0 : IsPosComp (profRows P₂, profCols P₂) A B), p ≤ B - A →
      ∀ (S : Setting p w (B - A) (compProfile h0).schur P₁ P₂) (k : ℕ), 1 ≤ k →
      k ≤ S.O₂.r → p + w < span (S.cellOf k) →
      ∃ χ' : Chart, χ'.IsProperLegal ∧ χ'.period = p ∧ χ'.ω.width = w ∧
        χ'.IsChartOf (S.cellOf k))
    {ωK : MarkedInner} (hωK : ωK.IsLegal) (hperK : ωK.period = p) (hwK : ωK.width = w)
    (hKwin : WindowsAgree p ωK.E P₂.cells) (hjM : j ≤ M)
    (hnot : ¬ (IsCut (Prof.properPaddedInverse P₂) (j * p) ∧
      IsCut (Prof.properPaddedInverse P₂) (j * p + (w + 1)))) :
    ∃ a₀ l, LargeComp P₂ p w a₀ l ∧ a₀ ≤ j ∧ j ≤ a₀ + l := by
  have hKspan : span ωK.E = p + w := by
    have hspE : (span ωK.E : ℤ) = ωK.period + ωK.width := hωK.1.span_eq
    rw [hperK, hwK] at hspE
    exact_mod_cast hspE
  have hcuts := freeHeadCuts_chart_source hS hχ hch hper hwid hspD ⟨A, B, h0, hl⟩ hIH hωK hperK
    hKspan hKwin
  by_contra hcon
  exact hnot (hcuts j hjM (fun h => hcon h))

theorem cuts_of_no_largeK {r p w M : ℕ} {P₁ P₂ : Profile (r + 1)}
    (hS : P₁.schur = P₂.schur) {χ : Chart} (hχ : χ.IsProperLegal) (hch : χ.IsChartOf P₁.cells)
    (hper : χ.period = p) (hwid : χ.ω.width = w) (hspD : span χ.D = M)
    (hIH : ∀ (A B : ℕ) (h0 : IsPosComp (profRows P₂, profCols P₂) A B), p ≤ B - A →
      ∀ (S : Setting p w (B - A) (compProfile h0).schur P₁ P₂) (k : ℕ), 1 ≤ k →
      k ≤ S.O₂.r → p + w < span (S.cellOf k) →
      ∃ χ' : Chart, χ'.IsProperLegal ∧ χ'.period = p ∧ χ'.ω.width = w ∧
        χ'.IsChartOf (S.cellOf k))
    {ωK : MarkedInner} (hωK : ωK.IsLegal) (hperK : ωK.period = p) (hwK : ωK.width = w)
    (hKwin : WindowsAgree p ωK.E P₂.cells)
    (hnoL : ¬ ∃ a l, LargeComp P₂ p w a l) :
    ∀ i ≤ M, IsCut (Prof.properPaddedInverse P₂) (i * p) ∧
      IsCut (Prof.properPaddedInverse P₂) (i * p + (w + 1)) := by
  classical
  have hω : ωK.IsLegal := hωK
  have hωp : ωK.period = (p : ℤ) := hperK
  obtain ⟨hspF, -, hM2, hp2, hwp⟩ := IsProperLegalOfPitch.span_data ⟨hχ, hper⟩ hch
  rw [hspD, hwid] at hspF
  rw [hwid] at hwp
  rw [hspD] at hM2
  have hKspan : span ωK.E = p + w := by
    have hspE : (span ωK.E : ℤ) = ωK.period + ωK.width := hω.1.span_eq
    rw [hωp, hwK] at hspE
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
  have hE : IsConnectedSkew ωK.E := hω.1.1
  have hPc := P₂.isConnectedSkew_cells
  have hspPc : span P₂.cells = Prof.span P₂ := Prof.span_cells
  have hpP : p ≤ span P₂.cells := by
    rw [hspPc, hspP₂]
    have : p ≤ M * p := Nat.le_mul_of_pos_left p (by omega)
    omega
  obtain ⟨e1, e2⟩ := words_of_windowsAgree hE hPc hp0 (by omega) hpP hKwin
  have hsK : Prof.span (cellProfile ωK.E).2 = p + w := by
    rw [span_cellProfile hE]; exact hKspan
  have hKc : IsConnectedSkew (cellProfile ωK.E).2.cells := (cellProfile ωK.E).2.isConnectedSkew_cells
  have hini : ∀ j, j < p → wordX P₂.cells j = wordX (cellProfile ωK.E).2.cells j ∧
      wordY P₂.cells j = wordY (cellProfile ωK.E).2.cells j := by
    intro j hj
    rw [← wordX_cellProfile hE, ← wordY_cellProfile hE]
    rcases Nat.eq_zero_or_pos j with rfl | hj1
    · rw [wordX_zero, wordX_zero, wordY_zero, wordY_zero]; exact ⟨rfl, rfl⟩
    · exact ⟨(e1 j hj1 hj).1.symm, (e1 j hj1 hj).2.symm⟩
  have hterm : ∀ c, c < p → wordX P₂.cells (Prof.span P₂ - c) =
        wordX (cellProfile ωK.E).2.cells (p + w - c) ∧
      wordY P₂.cells (Prof.span P₂ - c) = wordY (cellProfile ωK.E).2.cells (p + w - c) := by
    intro c hc
    rw [← wordX_cellProfile hE, ← wordY_cellProfile hE]
    rcases Nat.eq_zero_or_pos c with rfl | hc1
    · rw [Nat.sub_zero, Nat.sub_zero, ← hspPc, wordX_span hPc, wordY_span hPc, ← hKspan,
        wordX_span hE, wordY_span hE]
      exact ⟨rfl, rfl⟩
    · have h := e2 c hc1 hc
      rw [hKspan, hspPc] at h
      exact ⟨h.1.symm, h.2.symm⟩
  have hfc := freeHeadCuts_of_cells (cellProfile ωK.E).2 hS hχ hch hper hwid hspD hsK hini hterm
    (fun A B h hl => absurd (hnolarge A B h hl) id)
    (fun g h => absurd (hnolarge g (g + (p + w)) h (by omega)) id)
  intro i hi
  exact hfc i hi (fun ⟨a, l, h, _⟩ => hnoL ⟨a, l, h⟩)

theorem coveredTurnedDevIndK_of_cov (hC : CoveredTurnedDevIndCovK) : CoveredTurnedDevIndK := by
  classical
  intro n ih F χ p hχ hF hcardn hD H hH hS ωK hωK hperK hwin r PH v hHv w hwid hwK M' hM' j hj1 hjM c1 c2 hmir
  have hcov : ∃ a₀ l, LargeComp PH p w a₀ l ∧ a₀ ≤ M' + 1 - j ∧ M' + 1 - j ≤ a₀ + l := by
    subst hwK
    obtain ⟨m, PF, u, hu⟩ := exists_profile_succ_of_chart hχ hF hD
    have hS' : PF.schur = PH.schur := by
      have h1 : cellSchur H = PH.schur := by rw [hHv, cellSchur_translate, cellSchur_cells]
      have h2 : cellSchur F = PF.schur := by rw [hu, cellSchur_translate, cellSchur_cells]
      rw [← h1, ← h2]; exact hS.symm
    have hm : m + 1 = r + 1 := profile_index_eq PF PH hS'
    obtain rfl : m = r := by omega
    have hch0 := Cell.isChartOf_cells hF PF u hu
    have hω : ωK.IsLegal := hωK
    have hωp : ωK.period = (p : ℤ) := hperK
    have hwin' : WindowsAgree p ωK.E PH.cells := by
      have hne : H.Nonempty := hH.2.1
      have := windowsAgree_translate_right (Y := ωK.E) hne (-v) hwin
      rw [hHv, translate_translate_eq, neg_add_cancel, SkewGluing.translate_zero] at this
      exact this
    have hcard : PF.cells.card = n := by rw [← hcardn, hu, card_translate]
    obtain ⟨v', hv'⟩ := hch0
    have hIH' : ∀ (A B : ℕ) (h0 : IsPosComp (profRows PH, profCols PH) A B), p ≤ B - A →
        ∀ (S : Setting p ωK.width (B - A) (compProfile h0).schur PF PH) (k : ℕ), 1 ≤ k →
        k ≤ S.O₂.r → p + ωK.width < span (S.cellOf k) →
        ∃ χ' : Chart, χ'.IsProperLegal ∧ χ'.period = p ∧ χ'.ω.width = ωK.width ∧
          χ'.IsChartOf (S.cellOf k) :=
      fun A B h0 hl S k hk1 hk2 hsp => hIH_of_thmPitch hS' hχ hv' hwid h0 hl (hcard ▸ ih) S k hk1
        hk2 hsp
    have hch : χ.IsChartOf PF.cells := ⟨v', hv'⟩
    by_cases hex : ∃ a l, LargeComp PH p ωK.width a l
    · obtain ⟨a, l, A, B, h0, hl, -, -⟩ := hex
      exact mirror_coveredK hS' hχ.1 hch hχ.2 hwid hM' h0 hl hIH' hω hperK rfl hwin' (by omega) hmir
    · exfalso
      exact hmir (cuts_of_no_largeK hS' hχ.1 hch hχ.2 hwid hM' hIH' hω hperK rfl hwin' hex (M' + 1 - j) (by omega))
  exact hC n ih F χ p hχ hF hcardn hD H hH hS ωK hωK hperK hwin PH v hHv hwid hwK hM' j hj1 hjM c1 c2 hmir hcov

/-- **`CoveredTurnedDevInd` from the start case alone.** -/
theorem coveredTurnedDevIndCovK_of_start (hS : CoveredTurnedDevIndStartK) : CoveredTurnedDevIndCovK := by
  intro n ih F χ p hχ hF hcardn hD H hH hS' ωK hωK hperK hwin r PH v hHv w hwid hwK M' hM' j hj1 hjM c1 c2 hmir hcov
  obtain ⟨a₀, l, hc1, hlo, hhi⟩ := hcov
  rcases Nat.lt_or_ge a₀ (M' + 1 - j) with h1 | h1
  · rcases Nat.lt_or_ge (M' + 1 - j) (a₀ + l) with h2 | h2
    · exact coveredTurnedDevIndK_interior n ih F χ p hχ hF hcardn hD H hH hS' ωK hωK hperK hwin PH v hHv hwid hwK hM'
        j hj1 hjM c1 c2 hmir ⟨a₀, l, hc1, h1, h2⟩
    · exact coveredTurnedDevIndK_end n ih F χ p hχ hF hcardn hD H hH hS' ωK hωK hperK hwin PH v hHv hwid hwK hM' j hj1
        hjM c1 c2 hmir ⟨a₀, l, hc1, by omega⟩
  · exact hS n ih F χ p hχ hF hcardn hD H hH hS' ωK hωK hperK hwin PH v hHv hwid hwK hM' j hj1 hjM c1 c2 hmir
      ⟨a₀, l, hc1, by omega⟩


end SkewRestorationClock.Grid
