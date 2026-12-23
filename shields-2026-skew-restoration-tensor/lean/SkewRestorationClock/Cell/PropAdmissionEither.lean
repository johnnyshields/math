/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/PropAdmissionEither.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Cell.PropAdmissionOfFinal
import SkewRestorationClock.Cell.RotNrFinal

/-!
# `PropAdmission` from the final statement, for the source or its half-turn

Formalizes `shields-2026-skew-restoration-clock.tex`, «Admitting a mark on a single copy»
(`prop:admission`), in the form consumed by `thm:pitch` (`Grid.PropAdmission`).

`FirstLastWords` of `Cell/PropAdmissionOfFinal` is false for a mate that is the half-turn of the source
(`b20_rotate_words_ne`: the first `w + 1` words of `b20Partner` are not those of its half-turn).
`propAdmission_of_final_either` asks it of the source or of the half-turned source instead
(`WordsEither`); the components, the windows and the cell `K` are those of the mate in both cases.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon SkewRestorationClock.Grid
  SkewRestorationClock.Words SkewRestorationClock.Strip SkewRestorationClock.Domino
  SkewRestorationClock.Windows SkewRestorationClock.Compensation PowerSeries Matrix

private theorem xi_zero_eq_schur'' {r : ℕ} {Q R : Profile (r + 1)} (h : Q.schur = R.schur) :
    Q.xi 0 = R.xi 0 := by
  have h1 := span_eq_of_cellSchur_eq Q.isConnectedSkew_cells R.isConnectedSkew_cells
    (by rw [cellSchur_cells, cellSchur_cells]; exact h)
  rw [Prof.span_cells (P := Q), Prof.span_cells (P := R)] at h1
  have a1 := Q.xi_pos 0
  have a2 := R.xi_pos 0
  have : (Q.xi 0).toNat = (R.xi 0).toNat := h1
  omega

/-- **The first `w + 1` words of the source at the half-turn are not those of the source**, at the
`N = 20`b source: a mate that is the half-turn of this source (same Schur function, same large
component spans) does not satisfy `hwF`. -/
theorem b20_rotate_words_ne :
    ¬ (∀ j, j ≤ 2 → wordX b20Partner.cells j = wordX b20Partner.rotate.cells j ∧
      wordY b20Partner.cells j = wordY b20Partner.rotate.cells j) := by
  decide +kernel

/-- The first and last `w + 1` words of a source and a mate agree. -/
def WordsFL (w : ℕ) {n : ℕ} (P₁ P₂ : Profile n) : Prop :=
  (∀ j, j ≤ w → wordX P₁.cells j = wordX P₂.cells j ∧ wordY P₁.cells j = wordY P₂.cells j) ∧
  (∀ j, j ≤ w → wordX P₁.cells (Prof.span P₁ - j) = wordX P₂.cells (Prof.span P₂ - j) ∧
    wordY P₁.cells (Prof.span P₁ - j) = wordY P₂.cells (Prof.span P₂ - j))

/-- **`prop:admission` for a component `K` of the mate, from the final statement**, the first and last
words of the mate being those of the source of the chart (`WordsFL`). -/
theorem admits_comp_of_chart {m p w M : ℕ} {P₁ P₂ : Profile (m + 1)} {χ : Chart}
    (hχ : χ.IsProperLegal) (hper : χ.period = p) (hwid : χ.ω.width = w) (hM : span χ.D = M)
    (hch : χ.IsChartOf P₁.cells) (hS' : P₁.schur = P₂.schur) (hpos : 0 < w)
    (hcells : ∀ A B, IsPosComp (profRows P₂, profCols P₂) A B → p ≤ B - A → B = A + (p + w))
    (hwd : WordsFL w P₁ P₂) {A B : ℕ} (h0 : IsPosComp (profRows P₂, profCols P₂) A B)
    (hl : p ≤ B - A) (hKk : 1 ≤ (compSet (profCols P₂) A B).card - 1) :
    AdmitsLegalMark p w (compProfile h0).cells := by
  classical
  subst hwid
  obtain ⟨hspF, -, hM2, hp2, hwp⟩ := IsProperLegalOfPitch.span_data ⟨hχ, hper⟩ hch
  rw [hM] at hM2 hspF
  have hspan : Prof.span P₂ = Prof.span P₁ := span_eq_of_schur_eq' P₂ P₁ hS'.symm
  have hsp₁ : Prof.span P₁ = M * p + χ.ω.width := (Prof.span_cells (P := P₁)).symm.trans hspF
  have hsp₂ : Prof.span P₂ = M * p + χ.ω.width := hspan.trans hsp₁
  have hp0 : 0 < p := by omega
  have hmp : p ≤ M * p := Nat.le_mul_of_pos_left p (by omega)
  have hKc := h0
  have hKl := hl
  have hKsp : B - A = p + χ.ω.width := by have := hcells A B h0 hl; have := h0.1; omega
  have hwd1 := hwd.1
  have hwd2 := hwd.2
  -- windows
  have hWA := compWindows_of_chart hS' hχ hch hper rfl hM2 hp2 hwp hM
    hspF hKc hKl hKsp
  have hall : ∀ g (hC : IsPosComp (profRows P₂, profCols P₂) g (g + (p + χ.ω.width))),
      WindowsAgree p (compProfile hC).cells P₂.cells := fun g hC =>
    compWindows_of_chart hS' hχ hch hper rfl hM2 hp2 hwp hM hspF hC (by omega) (by omega)
  have hsK : Prof.span (compProfile hKc) = p + χ.ω.width := by
    rw [span_compProfile hKc]; omega
  have hKwin := kwin_of_windows P₂ (compProfile hKc) hwp hsK hWA hall
  -- the heights of the end windows
  obtain ⟨hini, hterm⟩ := words_of_WA P₂ (compProfile hKc) hwp hsK (by omega) hWA
  obtain ⟨M', rfl⟩ : ∃ M', M = M' + 1 := ⟨M - 1, by omega⟩
  obtain ⟨⟨c1, -⟩, ⟨c2, -⟩, -, -⟩ := chart_source_end_cuts_of_lt (M' := M') hS' hχ hch hper rfl hp2
    (by omega) hwp hspF
  have hh1 : heightB P₂.cells χ.ω.width = 1 := by
    have := Domino.heightB_of_isCut P₂ (d := χ.ω.width + 1) (by omega) (by omega) c1
    simpa using this
  have hh2 : heightB P₂.cells (p - 1) = 1 :=
    Domino.heightB_of_isCut P₂ (d := p) (by omega) (by omega) c2
  have hhK1 : heightB (compProfile hKc).cells χ.ω.width = 1 := by
    rw [heightB_congr_words (A := (compProfile hKc).cells) (B := P₂.cells) (k := χ.ω.width)
      (fun j hj => ⟨(hini j (by omega)).1.symm, (hini j (by omega)).2.symm⟩), hh1]
  have hhK2 : heightB (compProfile hKc).cells (p - 1) = 1 := by
    rw [heightB_congr_words (A := (compProfile hKc).cells) (B := P₂.cells) (k := p - 1)
      (fun j hj => ⟨(hini j (by omega)).1.symm, (hini j (by omega)).2.symm⟩), hh2]
  have hc1 : IsCut (Prof.properPaddedInverse (compProfile hKc)) (χ.ω.width + 1) :=
    isCut_properPadded_generic _ (by omega) (by omega) (by simpa using hhK1)
  have hcp : IsCut (Prof.properPaddedInverse (compProfile hKc)) p :=
    isCut_properPadded_generic _ (by omega) (by omega) hhK2
  -- the earliest start
  have hex : ∃ a l, LargeComp P₂ p χ.ω.width a l := by
    obtain ⟨t, ht⟩ := hch
    obtain ⟨a, l, hA, hB⟩ := largeOnGrid_of_chart ⟨hχ, hper⟩ ht rfl hS'
      (Cell.properDet_eq_of_schur_eq hS' (xi_zero_eq_schur'' hS')) A B h0 hl
    exact ⟨a, l, A, B, h0, hl, hA, hB⟩
  obtain ⟨k₀, hk₀1, hk₀M, hearlyP, hearlyT, hattain⟩ := earliest_start P₂ hp0 hsp₂ hex
  have := prop_admission_cell_either_final' (compProfile hKc) hS' hχ hch hper rfl hM hspan hk₀1 hk₀M
    hsK hKk (Profile.isConnectedSkew_cells _) hc1 hcp hWA hcells hKwin hearlyP hearlyT hattain
    hwd1 hwd2 hpos
  exact this


/-- **The mate begins and ends as the source or as the half-turned source**, for the data of
`PropAdmission`.  Not derived in this development. -/
def WordsEither : Prop :=
  ∀ (F : Diagram) (χ : Chart) (p : ℕ), IsProperLegalOfPitch χ p → χ.IsChartOf F →
    ¬ IsRibbon χ.D → 0 < χ.ω.width →
    ∀ (m : ℕ) (P₁ P₂ : Profile (m + 1)) (u : ℤ × ℤ),
      F = translate u P₁.cells → P₂.schur = P₁.schur →
      (∀ (A B : ℕ) (_ : IsPosComp (profRows P₂, profCols P₂) A B), p ≤ B - A →
        B - A = p + χ.ω.width) →
      WordsFL χ.ω.width P₁ P₂ ∨ WordsFL χ.ω.width P₁.rotate P₂

/-- **`PropAdmission` from `prop_admission_cell_either_final'`**, given that the mate begins and ends
as the source or as its half-turn (`WordsEither`) and that no large component is a single row
(`NoRowCells`). -/
theorem propAdmission_of_final_either (hwords : WordsEither) (hrow : NoRowCells) :
    Grid.PropAdmission := by
  intro F χ p hχp hF hD hpos m P₁ P₂ u hFu hS hlarge A B h0 hl S k hk1 hk2
  classical
  have hwd := hwords F χ p hχp hF hD hpos m P₁ P₂ u hFu hS hlarge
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
  have hKk : 1 ≤ (compSet (profCols P₂) (S.O₂.a (i + 1)) (S.O₂.e i)).card - 1 :=
    hrow F χ p ⟨hχ, hper⟩ hF hD hpos m P₁ P₂ u hFu hS hlarge _ _ hKc hKl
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

end SkewRestorationClock.Cell
