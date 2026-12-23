/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/AdmCompFirst.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Cell.AdmCellEitherFinalKFirst
import SkewRestorationClock.Cell.HiniChartFirst
import SkewRestorationClock.Cell.TotalsFor
import SkewRestorationClock.Cell.PropAdmissionEither
import SkewRestorationClock.Compensation.Comp2PairInitial

/-!
# `prop:admission` for a component `K` of the mate from the first `w + 1` words

Formalizes `shields-2026-skew-restoration-clock.tex`, «Admitting a mark on a single copy»
(`prop:admission`: "It suffices that the first internal head in one read lie between its actual caps")
and «Whole components and the two end windows» (`lem:windows`).

`admits_comp_of_chart_hib` is `admits_comp_of_chart` with
the words replaced by these blocks and the totals bundled (`TotalsBundle`), and
`admits_comp_of_chart_first` asks only
`FirstWords w P₁ P₂ ∨ FirstWords w P₁.rotate P₂`: the half-turned source with the half-turned chart is the
second case, and the blocks of the half-turned pair are those of the pair (`hiniBlocks_rotate`).

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon SkewRestorationClock.Grid
  SkewRestorationClock.Words SkewRestorationClock.Strip SkewRestorationClock.Domino
  SkewRestorationClock.Windows SkewRestorationClock.Compensation PowerSeries Matrix

private theorem xi_zero_eq_schur_ac {r : ℕ} {Q R : Profile (r + 1)} (h : Q.schur = R.schur) :
    Q.xi 0 = R.xi 0 := by
  have h1 := span_eq_of_cellSchur_eq Q.isConnectedSkew_cells R.isConnectedSkew_cells
    (by rw [cellSchur_cells, cellSchur_cells]; exact h)
  rw [Prof.span_cells (P := Q), Prof.span_cells (P := R)] at h1
  have a1 := Q.xi_pos 0
  have a2 := R.xi_pos 0
  have : (Q.xi 0).toNat = (R.xi 0).toNat := h1
  omega

/-- **The totals of the first-words chain for a source and a mate, and for their half-turns.** -/
def TotalsBundle {r : ℕ} (P₁ P₂ : Profile (r + 1)) (hspan : Prof.span P₂ = Prof.span P₁) (p w : ℕ) :
    Prop :=
  HTot P₁ P₂ hspan p w ∧ HTotU P₁ P₂ hspan p w ∧
    HTot P₁.rotate P₂.rotate (rot_hspan hspan) p w ∧ HTotU P₁.rotate P₂.rotate (rot_hspan hspan) p w

/-- **`prop:admission` for a component `K` of the mate, from the initial blocks of the two reads.** -/
theorem admits_comp_of_chart_hib {m p w M : ℕ} {P₁ P₂ : Profile (m + 1)} {χ : Chart}
    (hχ : χ.IsProperLegal) (hper : χ.period = p) (hwid : χ.ω.width = w) (hM : span χ.D = M)
    (hch : χ.IsChartOf P₁.cells) (hS' : P₁.schur = P₂.schur) (hpos : 0 < w)
    (hcells : ∀ A B, IsPosComp (profRows P₂, profCols P₂) A B → p ≤ B - A → B = A + (p + w))
    (hib : HiniBlocks P₁ P₂ (span_eq_of_schur_eq' P₂ P₁ hS'.symm) w)
    (hT : TotalsBundle P₁ P₂ (span_eq_of_schur_eq' P₂ P₁ hS'.symm) p w)
    {A B : ℕ} (h0 : IsPosComp (profRows P₂, profCols P₂) A B)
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
      (Cell.properDet_eq_of_schur_eq hS' (xi_zero_eq_schur_ac hS')) A B h0 hl
    exact ⟨a, l, A, B, h0, hl, hA, hB⟩
  obtain ⟨k₀, hk₀1, hk₀M, hearlyP, hearlyT, hattain⟩ := earliest_start P₂ hp0 hsp₂ hex
  have := prop_admission_cell_either_final_hini (compProfile hKc) hS' hχ hch hper rfl hM hspan hk₀1 hk₀M
    hsK hKk (Profile.isConnectedSkew_cells _) hc1 hcp hWA hcells hKwin hearlyP hearlyT hattain
    hib hT.1 hT.2.1 hT.2.2.1 hT.2.2.2 hpos
  exact this

/-- **`prop:admission` for a component `K` of the mate, from the first `w + 1` words of the source or
of the half-turned source.** -/
theorem admits_comp_of_chart_first {m p w M : ℕ} {P₁ P₂ : Profile (m + 1)} {χ : Chart}
    (hχ : χ.IsProperLegal) (hper : χ.period = p) (hwid : χ.ω.width = w) (hM : span χ.D = M)
    (hch : χ.IsChartOf P₁.cells) (hS' : P₁.schur = P₂.schur) (hpos : 0 < w)
    (hcells : ∀ A B, IsPosComp (profRows P₂, profCols P₂) A B → p ≤ B - A → B = A + (p + w))
    (hwd : FirstWords w P₁ P₂ ∨ FirstWords w P₁.rotate P₂)
    (hT₁ : FirstWords w P₁ P₂ → TotalsBundle P₁ P₂ (span_eq_of_schur_eq' P₂ P₁ hS'.symm) p w)
    (hT₂ : FirstWords w P₁.rotate P₂ → TotalsBundle P₁.rotate P₂ (span_eq_of_schur_eq' P₂ P₁.rotate (by rw [Profile.schur_rotate]; exact hS'.symm)) p w)
    {A B : ℕ}
    (h0 : IsPosComp (profRows P₂, profCols P₂) A B)
    (hl : p ≤ B - A) (hKk : 1 ≤ (compSet (profCols P₂) A B).card - 1) :
    AdmitsLegalMark p w (compProfile h0).cells := by
  rcases hwd with hw | hw
  · exact admits_comp_of_chart_hib hχ hper hwid hM hch hS' hpos hcells
      (hiniBlocks_of_chart_first hS' hχ hch hper hwid hw) (hT₁ hw) h0 hl hKk
  · obtain ⟨t, ht⟩ := SkewRibbonPeriod.Chart.isChartOf_rotate hχ hch
    have hchR : χ.rotate.IsChartOf P₁.rotate.cells :=
      ⟨(((m + 1 : ℕ) : ℤ), P₁.xi 0 + ((m + 1 : ℕ) : ℤ) - 1) + t, by
        rw [Profile.cells_rotate, ht, translate_translate_eq]⟩
    have hSR : P₁.rotate.schur = P₂.schur := by rw [Profile.schur_rotate]; exact hS'
    have hMR : span χ.rotate.D = M := by
      show span (SkewGluing.rotate χ.D) = M
      rw [span_rotate]; exact hM
    have hwidR : χ.rotate.ω.width = w := (MarkedInner.width_rotate χ.ω).trans hwid
    exact admits_comp_of_chart_hib (P₁ := P₁.rotate) (χ := χ.rotate) hχ.rotate hper hwidR hMR hchR
      hSR hpos hcells (hiniBlocks_of_chart_first hSR hχ.rotate hchR hper hwidR hw) (hT₂ hw) h0 hl
      hKk

end SkewRestorationClock.Cell
