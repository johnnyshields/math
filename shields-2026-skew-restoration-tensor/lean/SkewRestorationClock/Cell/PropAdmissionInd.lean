/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/PropAdmissionInd.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Cell.PropAdmissionNoRow
import SkewRestorationClock.Compensation.Comp2PairInd
import SkewRestorationClock.Grid.NonribbonPrivateInduction

/-!
# `PropAdmission` from the fixed-mark choice

Formalizes `shields-2026-skew-restoration-clock.tex`, «Admitting a mark on a single copy»
(`prop:admission`) and «Whole components and the two end windows» (`lem:windows`).

`wordsEither_of_windows`: if the windows of the mate are those of the inner `ω.E` or of the half-turned
inner, the mate begins and ends as the source or as the half-turned source (`WordsFL`): the source is a
translate of `ω ∘ D`, whose windows are those of `E` (`windowsAgree_composite_inner`), and `WindowsAgree`
composes.  `propAdmission_of_markChoice` and `propAdmissionInd_of_markChoiceInd` follow from
`propAdmission_at`; the second carries the induction hypothesis of `thm:pitch` below the area of the source.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon SkewRestorationClock.Grid
  SkewRestorationClock.Words SkewRestorationClock.Strip SkewRestorationClock.Domino
  SkewRestorationClock.Windows SkewRestorationClock.Compensation PowerSeries Matrix

/-- **The first and last `w + 1` words from `WindowsAgree`.** -/
theorem wordsFL_of_windowsAgree {Y H : Diagram} (hY : IsConnectedSkew Y) (hH : IsConnectedSkew H)
    {p w : ℕ} (hw : w < p) (hpY : p ≤ span Y) (hpH : p ≤ span H) (h : WindowsAgree p Y H) :
    (∀ j, j ≤ w → wordX Y j = wordX H j ∧ wordY Y j = wordY H j) ∧
    (∀ j, j ≤ w → wordX Y (span Y - j) = wordX H (span H - j) ∧
      wordY Y (span Y - j) = wordY H (span H - j)) := by
  obtain ⟨h1, h2⟩ := words_of_windowsAgree hY hH (by omega) hpY hpH h
  constructor
  · intro j hj
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · rw [wordX_zero, wordX_zero, wordY_zero, wordY_zero]; exact ⟨rfl, rfl⟩
    · exact h1 j hj0 (by omega)
  · intro j hj
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · simp only [Nat.sub_zero]
      rw [wordX_span hY, wordY_span hY, wordX_span hH, wordY_span hH]; exact ⟨rfl, rfl⟩
    · exact h2 j hj0 (by omega)

/-- **The mate begins and ends as the source or as the half-turned source, from the windows of the mate.** -/
theorem wordsEither_of_windows {F : Diagram} {χ : Chart} {p : ℕ} (hχp : IsProperLegalOfPitch χ p)
    (hF : χ.IsChartOf F) {m : ℕ} {P₁ P₂ : Profile (m + 1)} {u : ℤ × ℤ}
    (hFu : F = translate u P₁.cells) (hS : P₂.schur = P₁.schur)
    (hE : WindowsAgree p χ.ω.E P₂.cells ∨ WindowsAgree p χ.ω.rotate.E P₂.cells) :
    WordsFL χ.ω.width P₁ P₂ ∨ WordsFL χ.ω.width P₁.rotate P₂ := by
  obtain ⟨hχ, hper⟩ := hχp
  have hch : χ.IsChartOf P₁.cells := isChartOf_cells hF P₁ u hFu
  obtain ⟨hspF, -, hM2, hp2, hwp⟩ := IsProperLegalOfPitch.span_data ⟨hχ, hper⟩ hch
  have hω : χ.ω.IsLegal := hχ.2.2.2
  have hωp : χ.ω.period = (p : ℤ) := hper
  have hspan : Prof.span P₂ = Prof.span P₁ := span_eq_of_schur_eq' P₂ P₁ hS
  have hsP₁ : p ≤ span P₁.cells := by
    rw [hspF]
    have := Nat.mul_le_mul_right p (show 1 ≤ span χ.D by omega)
    rw [one_mul] at this
    omega
  have hsP₂ : p ≤ span P₂.cells := by
    have e : span P₂.cells = span P₁.cells :=
      (Prof.span_cells (P := P₂)).trans (hspan.trans (Prof.span_cells (P := P₁)).symm)
    rw [e]; exact hsP₁
  have hsr : span P₁.rotate.cells = span P₁.cells :=
    (Prof.span_cells (P := P₁.rotate)).trans ((span_rotate_eq (P := P₁)).trans
      (Prof.span_cells (P := P₁)).symm)
  rcases hE with h | h
  · left
    obtain ⟨t, ht⟩ := hch
    have hY := windowsAgree_composite_inner (p := p) hω hχ.1 hωp ht
    obtain ⟨a, b⟩ := wordsFL_of_windowsAgree (Profile.isConnectedSkew_cells P₁)
      (Profile.isConnectedSkew_cells P₂) hwp hsP₁ hsP₂ (hY.trans h)
    refine ⟨a, fun j hj => ?_⟩
    have := b j hj
    rwa [Prof.span_cells (P := P₁), Prof.span_cells (P := P₂)] at this
  · right
    obtain ⟨t, ht⟩ := SkewRibbonPeriod.Chart.isChartOf_rotate hχ hch
    have hchR : χ.rotate.IsChartOf P₁.rotate.cells :=
      ⟨(((m + 1 : ℕ) : ℤ), P₁.xi 0 + ((m + 1 : ℕ) : ℤ) - 1) + t, by
        rw [Profile.cells_rotate, ht, translate_translate_eq]⟩
    obtain ⟨t', ht'⟩ := hchR
    have hY := windowsAgree_composite_inner (ω := χ.rotate.ω) (p := p) hχ.rotate.2.2.2 hχ.rotate.1
      hper ht'
    obtain ⟨a, b⟩ := wordsFL_of_windowsAgree (Profile.isConnectedSkew_cells P₁.rotate)
      (Profile.isConnectedSkew_cells P₂) hwp (by omega) hsP₂ (hY.trans h)
    refine ⟨a, fun j hj => ?_⟩
    have := b j hj
    rwa [Prof.span_cells (P := P₁.rotate), Prof.span_cells (P := P₂)] at this

theorem propAdmission_at {F : Diagram} {χ : Chart} {p : ℕ} (hχp : IsProperLegalOfPitch χ p)
    (hF : χ.IsChartOf F) (hpos : 0 < χ.ω.width) {m : ℕ} {P₁ P₂ : Profile (m + 1)} {u : ℤ × ℤ}
    (hFu : F = translate u P₁.cells) (hS : P₂.schur = P₁.schur)
    (hlarge : ∀ (A B : ℕ) (_ : IsPosComp (profRows P₂, profCols P₂) A B), p ≤ B - A →
      B - A = p + χ.ω.width)
    (hwd : WordsFL χ.ω.width P₁ P₂ ∨ WordsFL χ.ω.width P₁.rotate P₂)
    {A B : ℕ} (h0 : IsPosComp (profRows P₂, profCols P₂) A B) (hl : p ≤ B - A)
    (S : Setting p χ.ω.width (B - A) (compProfile h0).schur P₁ P₂) (k : ℕ) (hk1 : 1 ≤ k)
    (hk2 : k ≤ S.O₂.r) : AdmitsLegalMark p χ.ω.width (S.cellOf k) := by
  classical
  obtain ⟨hχ, hper⟩ := hχp
  have hS' : P₁.schur = P₂.schur := hS.symm
  have hch : χ.IsChartOf P₁.cells := isChartOf_cells hF P₁ u hFu
  have hcells : ∀ A B, IsPosComp (profRows P₂, profCols P₂) A B → p ≤ B - A →
      B = A + (p + χ.ω.width) := fun A B h hl' => by
    have := hlarge A B h hl'; have := h.1; omega
  have hsB : B - A = p + χ.ω.width := hlarge A B h0 hl
  obtain ⟨i, rfl⟩ : ∃ i, k = i + 1 := ⟨k - 1, by omega⟩
  have hi : i < S.O₂.r := by omega
  have hKc := S.O₂.flags.comp i hi
  have hKe : S.O₂.e i = S.O₂.a (i + 1) + (B - A) := S.O₂.e_eq i hi
  have hKcell : S.cellOf (i + 1) = (compProfile hKc).cells := by
    simp only [Setting.cellOf, dif_pos hi]
  rw [hKcell]
  have hKl : p ≤ S.O₂.e i - S.O₂.a (i + 1) := by omega
  by_cases hKk : 1 ≤ (compSet (profCols P₂) (S.O₂.a (i + 1)) (S.O₂.e i)).card - 1
  swap
  · have hz : (compSet (profCols P₂) (S.O₂.a (i + 1)) (S.O₂.e i)).card - 1 = 0 := by omega
    have key : ∀ (s : ℕ), s = p + χ.ω.width →
        ∀ (S' : Setting p χ.ω.width s (compProfile h0).schur P₁ P₂) (i : ℕ) (hi : i < S'.O₂.r),
        (compSet (profCols P₂) (S'.O₂.a (i + 1)) (S'.O₂.e i)).card - 1 = 0 →
        AdmitsLegalMark p χ.ω.width (compProfile (S'.O₂.flags.comp i hi)).cells := by
      intro s hs S' i hi hz'
      subst hs
      exact admits_row_cell hχ hper rfl hch S' hi hz'
    exact key (B - A) hsB S i hi hz
  rcases hwd with hw | hw
  · exact admits_comp_of_chart hχ hper rfl rfl hch hS' hpos hcells hw hKc hKl hKk
  · -- the half-turned source
    obtain ⟨t, ht⟩ := SkewRibbonPeriod.Chart.isChartOf_rotate hχ hch
    have hchR : χ.rotate.IsChartOf P₁.rotate.cells :=
      ⟨(((m + 1 : ℕ) : ℤ), P₁.xi 0 + ((m + 1 : ℕ) : ℤ) - 1) + t, by
        rw [Profile.cells_rotate, ht, translate_translate_eq]⟩
    have hSR : P₁.rotate.schur = P₂.schur := by rw [Profile.schur_rotate]; exact hS'
    have hMR : span χ.rotate.D = span χ.D := by
      show span (SkewGluing.rotate χ.D) = span χ.D
      rw [span_rotate]
    exact admits_comp_of_chart (P₁ := P₁.rotate) (χ := χ.rotate) hχ.rotate hper
      (MarkedInner.width_rotate χ.ω) hMR hchR hSR hpos hcells hw hKc hKl hKk


/-- **`PropAdmission` from the fixed-mark choice.** -/
theorem propAdmission_of_markChoice (hMC : MateMarkChoice) : Grid.PropAdmission := by
  intro F χ p hχp hF hD hpos m P₁ P₂ u hFu hS hlarge A B h0 hl S k hk1 hk2
  have hH : IsConnectedSkew P₂.cells := Profile.isConnectedSkew_cells P₂
  have hSc : cellSchur P₂.cells = cellSchur F := by
    rw [hFu, cellSchur_translate, cellSchur_cells, cellSchur_cells]; exact hS
  exact propAdmission_at hχp hF hpos hFu hS hlarge
    (wordsEither_of_windows hχp hF hFu hS (hMC F χ p hχp hF hD P₂.cells hH hSc)) h0 hl S k hk1 hk2

/-- `PropAdmission` with the induction hypothesis of `thm:pitch` below the area of the source. -/
def PropAdmissionInd : Prop :=
  ∀ n : ℕ, (∀ m < n, Ribbon.ThmPitchAt m) →
  ∀ (F : Diagram) (χ : Chart) (p : ℕ), IsProperLegalOfPitch χ p → χ.IsChartOf F → F.card = n →
    ¬ IsRibbon χ.D → 0 < χ.ω.width →
    ∀ (m : ℕ) (P₁ P₂ : Profile (m + 1)) (u : ℤ × ℤ),
      F = translate u P₁.cells → P₂.schur = P₁.schur →
      (∀ (A B : ℕ) (_ : IsPosComp (profRows P₂, profCols P₂) A B), p ≤ B - A →
        B - A = p + χ.ω.width) →
      ∀ (A B : ℕ) (h0 : IsPosComp (profRows P₂, profCols P₂) A B), p ≤ B - A →
        ∀ (S : Setting p χ.ω.width (B - A) (compProfile h0).schur P₁ P₂) (k : ℕ), 1 ≤ k →
          k ≤ S.O₂.r → AdmitsLegalMark p χ.ω.width (S.cellOf k)

/-- **`PropAdmissionInd` from the fixed-mark choice with the induction hypothesis.** -/
theorem propAdmissionInd_of_markChoiceInd (hMC : MateMarkChoiceInd) : PropAdmissionInd := by
  intro n ih F χ p hχp hF hn hD hpos m P₁ P₂ u hFu hS hlarge A B h0 hl S k hk1 hk2
  have hH : IsConnectedSkew P₂.cells := Profile.isConnectedSkew_cells P₂
  have hSc : cellSchur P₂.cells = cellSchur F := by
    rw [hFu, cellSchur_translate, cellSchur_cells, cellSchur_cells]; exact hS
  exact propAdmission_at hχp hF hpos hFu hS hlarge
    (wordsEither_of_windows hχp hF hFu hS (hMC n ih F χ p hχp hF hn hD P₂.cells hH hSc))
    h0 hl S k hk1 hk2

/-- **`NonribbonPrivate` from `PropAdmissionInd`**: the induction step of `thm:pitch` supplies the
induction hypothesis below the area of the source. -/
theorem nonribbonPrivate_of_propAdmissionInd (hadmit : PropAdmissionInd) :
    Ribbon.NonribbonPrivate := by
  refine nonribbonPrivate_of_calibration_inputs ?_
  intro n ih F χ p hχ hF hn hD H hH hS m P₁ P₂ u v hu hv hw2
  have hS' : P₁.schur = P₂.schur := by
    have h1 : cellSchur H = P₂.schur := by rw [hv, cellSchur_translate, cellSchur_cells]
    have h2 : cellSchur F = P₁.schur := by rw [hu, cellSchur_translate, cellSchur_cells]
    rw [← h1, ← h2]; exact hS.symm
  have hch : χ.IsChartOf P₁.cells := by
    obtain ⟨t, ht⟩ := hF
    refine ⟨-u + t, ?_⟩
    rw [eq_translate_symm hu, ht, SkewGluing.translate_translate]
  have hcard : P₁.cells.card = n := by rw [← hn, hu, card_translate]
  exact privateCalibrationInputs_of_induction hS' hχ.1 hch hχ.2 rfl hD (hcard ▸ ih)
    (fun hcells A B h0 hl S k hk1 hk2 => by
      rcases Nat.eq_zero_or_pos χ.ω.width with h0w | hpos
      · refine admitsLegalMark_of_width_zero h0w (connected_cellOf S hk1 hk2) ?_
        have e : span (S.cellOf k) = B - A := by
          obtain ⟨i, rfl⟩ : ∃ i, k = i + 1 := ⟨k - 1, by omega⟩
          rw [S.span_cellOf (i + 1) hk2, if_neg (by omega)]
        rw [e]; exact hcells A B h0 hl
      · exact hadmit n ih F χ p hχ hF hn hD hpos m P₁ P₂ u hu hS'.symm hcells A B h0 hl S k hk1
          hk2)

end SkewRestorationClock.Cell
