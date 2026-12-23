/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Grid/FreeActionCoveredOpp.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Grid.FreeActionNativeClosed
import SkewRestorationClock.Compensation.Comp2PairResidue
import SkewRestorationClock.Grid.FreeActionCellN20
import SkewRestorationClock.Grid.FreeCutsSmall
import SkewRestorationClock.Compensation.Comp2HeadDev
import SkewRestorationClock.Cell.Pair20MateGram

/-!
# The native head of a free head opposite a covered one

Formalizes `shields-2026-skew-restoration-clock.tex`, «Compensated inputs and the last column»
(`lem:free-action`, second sentence: "the covered principal `P`-block has native positive rows [...]
Subtract in the paired sum [...] The free member has native positive rows as well as the action just
proved, so it is native").

* `freeHead_bound_cuts`: on a chart source with a Schur mate and the windows of the mark, the head `a`
  (`a = 1` or `a = t`) that is not covered by a large component satisfies `a < M` and has the two cuts
  at `a p` and `a p + w + 1`.
* `mirror_covered`: if the mirror window `M - j` of the plain board is not a free square, a large
  component of the mate covers the head `M - j`.  This is the hypothesis of
  `Compensation.CoveredOppositeDev` read as a covering statement.
* `lem_free_action_native_of_coveredOpp`: `FreeNative` of the head `a` from `CoveredOppositeDev`.
* `n20_head1_opposite_covered`: at the `N = 20` pair the head `1` is free (cut at `3`, `6`) and the
  mirror window `5` of the plain board is not a free square (the component `[12, 17]` straddles `15`),
  so the head `1` is the free-opposite-covered configuration; `pairMate_headDev_one` is the conclusion
  of `CoveredOppositeDev` there.

Sorry-free.
-/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows
  SkewRestorationClock.Ribbon SkewRestorationClock.Words SkewRestorationClock.Strip
  SkewRestorationClock.Cell SkewRestorationClock.Compensation

/-- **A mirror window that is not a free square is covered by a large component.** -/
theorem mirror_covered {r p w M j : ℕ} {P₁ P₂ : Profile (r + 1)}
    (hS : P₁.schur = P₂.schur) {χ : Chart} (hχ : χ.IsProperLegal) (hch : χ.IsChartOf P₁.cells)
    (hper : χ.period = p) (hwid : χ.ω.width = w) (hspD : span χ.D = M)
    {A B : ℕ} (h0 : IsPosComp (profRows P₂, profCols P₂) A B) (hl : p ≤ B - A)
    (hIH : ∀ (A B : ℕ) (h0 : IsPosComp (profRows P₂, profCols P₂) A B), p ≤ B - A →
      ∀ (S : Setting p w (B - A) (compProfile h0).schur P₁ P₂) (k : ℕ), 1 ≤ k →
      k ≤ S.O₂.r → p + w < span (S.cellOf k) →
      ∃ χ' : Chart, χ'.IsProperLegal ∧ χ'.period = p ∧ χ'.ω.width = w ∧
        χ'.IsChartOf (S.cellOf k))
    (hKwin : WindowsAgree p χ.ω.E P₂.cells) (hjM : j ≤ M)
    (hnot : ¬ (IsCut (Prof.properPaddedInverse P₂) (j * p) ∧
      IsCut (Prof.properPaddedInverse P₂) (j * p + (w + 1)))) :
    ∃ a₀ l, LargeComp P₂ p w a₀ l ∧ a₀ ≤ j ∧ j ≤ a₀ + l := by
  obtain ⟨-, -, hM2, hp2, hwp⟩ := IsProperLegalOfPitch.span_data ⟨hχ, hper⟩ hch
  have hω : χ.ω.IsLegal := hχ.2.2.2
  have hωp : χ.ω.period = (p : ℤ) := by rw [← hper]; rfl
  have hKspan : span χ.ω.E = p + w := by
    have hspE : (span χ.ω.E : ℤ) = χ.ω.period + χ.ω.width := hω.1.span_eq
    rw [hωp, hwid] at hspE
    exact_mod_cast hspE
  have hcuts := freeHeadCuts_chart_source hS hχ hch hper hwid hspD ⟨A, B, h0, hl⟩ hIH hω hωp hKspan
    hKwin
  by_contra hcon
  exact hnot (hcuts j hjM (fun h => hcon h))

/-- **`a < M` and the two cuts of a free head `a ∈ {1, t}`.** -/
theorem freeHead_bound_cuts {r p w M a : ℕ} {P₁ P₂ : Profile (r + 1)}
    (hS : P₁.schur = P₂.schur) {χ : Chart} (hχ : χ.IsProperLegal) (hch : χ.IsChartOf P₁.cells)
    (hper : χ.period = p) (hwid : χ.ω.width = w) (hspD : span χ.D = M)
    {A B : ℕ} (h0 : IsPosComp (profRows P₂, profCols P₂) A B) (hl : p ≤ B - A)
    (ha : a = 1 ∨ a * p + w = B - A)
    (hIH : ∀ (A B : ℕ) (h0 : IsPosComp (profRows P₂, profCols P₂) A B), p ≤ B - A →
      ∀ (S : Setting p w (B - A) (compProfile h0).schur P₁ P₂) (k : ℕ), 1 ≤ k →
      k ≤ S.O₂.r → p + w < span (S.cellOf k) →
      ∃ χ' : Chart, χ'.IsProperLegal ∧ χ'.period = p ∧ χ'.ω.width = w ∧
        χ'.IsChartOf (S.cellOf k))
    (hKwin : WindowsAgree p χ.ω.E P₂.cells)
    (hfree : ∀ a₀ l, LargeComp P₂ p w a₀ l → ¬ (a₀ ≤ a ∧ a ≤ a₀ + l)) :
    a < M ∧ IsCut (Prof.properPaddedInverse P₂) (a * p) ∧
      IsCut (Prof.properPaddedInverse P₂) (a * p + (w + 1)) := by
  have hω : χ.ω.IsLegal := hχ.2.2.2
  have hωp : χ.ω.period = (p : ℤ) := by rw [← hper]; rfl
  have hKspan : span χ.ω.E = p + w := by
    have hspE : (span χ.ω.E : ℤ) = χ.ω.period + χ.ω.width := hω.1.span_eq
    rw [hωp, hwid] at hspE
    exact_mod_cast hspE
  obtain ⟨S, i, DL, DR, -, -, -, -, -, AK, t, -, -, ht1, -, -, -, -, ⟨a₀, h1, h2⟩, -⟩ :=
    normalBorder_loc_chart_source hS hχ hch hper hwid hspD h0 hl hIH hω hωp hKspan hKwin ha hfree
  have haM : a < M := by omega
  have hcuts := freeHeadCuts_chart_source hS hχ hch hper hwid hspD ⟨A, B, h0, hl⟩ hIH hω hωp
    hKspan hKwin
  obtain ⟨c1, c2⟩ := hcuts a haM.le (fun ⟨a₁, l, hl1, h3, h4⟩ => hfree a₁ l hl1 ⟨h3, h4⟩)
  exact ⟨haM, c1, c2⟩

/-- **`lem_free_action_native` for the forward windows of the mark.** -/
theorem lem_free_action_native_fwd {r p w M a : ℕ} {P₁ P₂ : Profile (r + 1)}
    (hS : P₁.schur = P₂.schur) {χ : Chart} (hχ : χ.IsProperLegal) (hch : χ.IsChartOf P₁.cells)
    (hper : χ.period = p) (hwid : χ.ω.width = w) (hspD : span χ.D = M)
    {A B : ℕ} (h0 : IsPosComp (profRows P₂, profCols P₂) A B) (hl : p ≤ B - A)
    (ha : a = 1 ∨ a * p + w = B - A)
    (hIH : ∀ (A B : ℕ) (h0 : IsPosComp (profRows P₂, profCols P₂) A B), p ≤ B - A →
      ∀ (S : Setting p w (B - A) (compProfile h0).schur P₁ P₂) (k : ℕ), 1 ≤ k →
      k ≤ S.O₂.r → p + w < span (S.cellOf k) →
      ∃ χ' : Chart, χ'.IsProperLegal ∧ χ'.period = p ∧ χ'.ω.width = w ∧
        χ'.IsChartOf (S.cellOf k))
    (hKwin : WindowsAgree p χ.ω.E P₂.cells)
    (hfree : ∀ a₀ l, LargeComp P₂ p w a₀ l → ¬ (a₀ ≤ a ∧ a ≤ a₀ + l))
    (hcell : B - A = p + w → FreeHeadActionTied P₂ p M a w) (haM : a < M)
    (c1 : IsCut (Prof.properPaddedInverse P₂) (a * p))
    (c2 : IsCut (Prof.properPaddedInverse P₂) (a * p + (w + 1)))
    (hdev : Cell.headDev (Prof.properPaddedInverse P₂) p w a = 0) :
    FreeNative P₂ χ.ω p M a := by
  have hT := lem_free_action_tied hS hχ hch hper hwid hspD h0 hl ha hIH (Or.inl hKwin) hfree hcell
  obtain ⟨cs, s, t, R, C, ⟨hb, hI, hTT, hs, ht, hR, hC⟩, hact⟩ := hT
  have hω : χ.ω.IsLegal := hχ.2.2.2
  have hωp : χ.ω.period = (p : ℤ) := by rw [← hper]; rfl
  obtain ⟨hspF, -, hM2, hp2, hwp⟩ := IsProperLegalOfPitch.span_data ⟨hχ, hper⟩ hch
  rw [hspD, hwid] at hspF
  rw [hwid] at hwp
  rw [hspD] at hM2
  have hspP₂ : Prof.span P₂ = M * p + w :=
    (span_eq_of_schur_eq' P₂ P₁ hS.symm).trans ((Prof.span_cells (P := P₁)).symm.trans hspF)
  have ha1 : 1 ≤ a := by
    rcases ha with rfl | hat
    · exact le_rfl
    · by_contra h
      have : a = 0 := by omega
      subst this
      omega
  obtain ⟨M', rfl⟩ : ∃ M', M = M' + 1 := ⟨M - 1, by omega⟩
  obtain ⟨⟨e1, -⟩, -, -, ⟨e4, -⟩⟩ := chart_source_end_cuts_of_lt (M' := M') (P₁ := P₁) (P₂ := P₂) hS
    hχ hch hper hwid hp2 (by omega) hwp hspF
  exact freeNative_of_action_dev_w hwid hω hωp hp2 hspP₂ hKwin ha1 haM e1 e4 c1 c2 hb hs
    ht hR hC hI hTT hact hdev

/-- **`FreeNative` of the free head `a ∈ {1, t}` from `CoveredOppositeDev`.**  The mirror window
`M - a` of the plain board is not a free square (the head `a` of the other reading is covered) and the
plain corner of the head `a` is nonzero (a hypothesis of `CoveredOppositeDev`). -/
theorem lem_free_action_native_of_coveredOpp (hC : CoveredOppositeDev)
    {r p w M a : ℕ} {P₁ P₂ : Profile (r + 1)}
    (hS : P₁.schur = P₂.schur) {χ : Chart} (hχ : χ.IsProperLegal) (hD : ¬ IsRibbon χ.D)
    (hch : χ.IsChartOf P₁.cells)
    (hper : χ.period = p) (hwid : χ.ω.width = w) (hspD : span χ.D = M)
    {A B : ℕ} (h0 : IsPosComp (profRows P₂, profCols P₂) A B) (hl : p ≤ B - A)
    (ha : a = 1 ∨ a * p + w = B - A)
    (hIH : ∀ (A B : ℕ) (h0 : IsPosComp (profRows P₂, profCols P₂) A B), p ≤ B - A →
      ∀ (S : Setting p w (B - A) (compProfile h0).schur P₁ P₂) (k : ℕ), 1 ≤ k →
      k ≤ S.O₂.r → p + w < span (S.cellOf k) →
      ∃ χ' : Chart, χ'.IsProperLegal ∧ χ'.period = p ∧ χ'.ω.width = w ∧
        χ'.IsChartOf (S.cellOf k))
    (hKwin : WindowsAgree p χ.ω.E P₂.cells)
    (hfree : ∀ a₀ l, LargeComp P₂ p w a₀ l → ¬ (a₀ ≤ a ∧ a ≤ a₀ + l))
    (hcell : B - A = p + w → FreeHeadActionTied P₂ p M a w)
    (hmir : ¬ (IsCut (Prof.properPaddedInverse P₂) ((M - a) * p) ∧
      IsCut (Prof.properPaddedInverse P₂) ((M - a) * p + (w + 1))))
    (hcorner : blk (Prof.properPaddedInverse P₂) (a * p) (a * p) (w + 1) 0 (Fin.last w) ≠ 0) :
    FreeNative P₂ χ.ω p M a := by
  obtain ⟨haM, c1, c2⟩ := freeHead_bound_cuts hS hχ hch hper hwid hspD h0 hl ha hIH hKwin hfree
  obtain ⟨-, -, hM2, hp2, hwp⟩ := IsProperLegalOfPitch.span_data ⟨hχ, hper⟩ hch
  have ha1 : 1 ≤ a := by
    rcases ha with rfl | hat
    · exact le_rfl
    · by_contra h
      have : a = 0 := by omega
      subst this
      omega
  rw [hspD] at hM2
  obtain ⟨M', rfl⟩ : ∃ M', M = M' + 1 := ⟨M - 1, by omega⟩
  have hdev : Cell.headDev (Prof.properPaddedInverse P₂) p w a = 0 :=
    hC (F := P₁.cells) χ p ⟨hχ, hper⟩ hch hD P₂.cells P₂.isConnectedSkew_cells
      (by rw [cellSchur_cells, cellSchur_cells]; exact hS.symm) hKwin P₂ 0
      (by rw [SkewGluing.translate_zero]) hwid hspD a ha1 haM c1 c2 hmir hcorner
  exact lem_free_action_native_fwd hS hχ hch hper hwid hspD h0 hl ha hIH hKwin hfree hcell haM c1 c2
    hdev

theorem n20_head1_opposite_covered :
    IsCut (Prof.properPaddedInverse pairMate) (1 * 3) ∧
      IsCut (Prof.properPaddedInverse pairMate) (1 * 3 + (2 + 1)) ∧
      ¬ (IsCut (Prof.properPaddedInverse pairMate) ((6 - 1) * 3) ∧
        IsCut (Prof.properPaddedInverse pairMate) ((6 - 1) * 3 + (2 + 1))) ∧
      (∃ a₀ l, LargeComp pairMate 3 2 a₀ l ∧ a₀ ≤ 6 - 1 ∧ 6 - 1 ≤ a₀ + l) ∧
      Cell.headDev (Prof.properPaddedInverse pairMate) 3 2 1 = 0 := by
  refine ⟨by simpa using pairMate_cut3, by simpa using pairG_cut6, ?_, ?_, pairMate_headDev_one⟩
  · rintro ⟨h15, -⟩
    exact not_straddle_of_isCut h15 pairMate_comp2 ⟨by norm_num, by norm_num⟩
  · exact ⟨4, 1, pairMate_largeComp_iff.2 (Or.inr ⟨rfl, rfl⟩), by norm_num, by norm_num⟩

end SkewRestorationClock.Grid
