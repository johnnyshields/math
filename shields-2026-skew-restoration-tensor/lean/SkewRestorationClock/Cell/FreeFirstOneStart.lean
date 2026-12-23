/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/FreeFirstOneStart.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Cell.FreeFirstBorderData
import SkewRestorationClock.Cell.CrossFree

/-!
# `eq:free-first` in the one-start case of the cell setting, from the border data

Formalizes `shields-2026-skew-restoration-clock.tex`, «The whole cell and the first internal head»
(`lem:cell-blocks`, `eq:free-first`) in the two patterns of «Admitting a mark on a single copy»
(`prop:admission`: "By the one-start argument and `lem:two-starts`, only the two free first heads
remain"):

* `hFreeP_of_border_data`: the first head is free in the plain read and the half-turn starts a cell
  there (a large component of the mate ends at `M - 1`);
* `hFreeT_of_border_data`: the plain read starts a cell at the first head and the first head of the
  half-turn is free.

The conclusions are the forms `hFreeP`, `hFreeT` of `prop_admission_cell_free`, on the board of the
mate.  The inputs are the setting of `lem:windows` (the diagram `K`, `hini`, `hterm`, `hcells`,
`hKwin`) and `SourceHeadSums` of the `Setting`s of the cell of the mate in the read and in the
half-turn (`hsrcP`, `hsrcM`), the head sums of the source borders acting on `R_0`.  The end cut of
the free head comes from `freeHeadCuts_of_cells`; no height condition on the outer is used.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon SkewRestorationClock.Grid
  SkewRestorationClock.Words SkewRestorationClock.Strip SkewRestorationClock.Domino
  SkewRestorationClock.Windows SkewRestorationClock.Compensation PowerSeries Matrix

private theorem xi_zero_eq_of_schur {r : ℕ} {Q R : Profile (r + 1)} (h : Q.schur = R.schur) :
    Q.xi 0 = R.xi 0 := by
  have h1 := span_eq_of_cellSchur_eq Q.isConnectedSkew_cells R.isConnectedSkew_cells
    (by rw [cellSchur_cells, cellSchur_cells]; exact h)
  rw [Prof.span_cells (P := Q), Prof.span_cells (P := R)] at h1
  have a1 := Q.xi_pos 0
  have a2 := R.xi_pos 0
  have : (Q.xi 0).toNat = (R.xi 0).toNat := h1
  omega

/-- **`hFreeP`**: the first head is free in the plain read and the half-turn starts a cell at it. -/
theorem hFreeP_of_border_data {r kK p w M : ℕ} {P₁ P₂ : Profile (r + 1)} (K : Profile kK)
    (hS : P₁.schur = P₂.schur) {χ : Chart} (hχ : χ.IsProperLegal) (hch : χ.IsChartOf P₁.cells)
    (hper : χ.period = p) (hwid : χ.ω.width = w) (hM : span χ.D = M)
    (hsK : Prof.span K = p + w)
    (hini : ∀ j, j < p → wordX P₂.cells j = wordX K.cells j ∧ wordY P₂.cells j = wordY K.cells j)
    (hterm : ∀ c, c < p → wordX P₂.cells (Prof.span P₂ - c) = wordX K.cells (p + w - c) ∧
      wordY P₂.cells (Prof.span P₂ - c) = wordY K.cells (p + w - c))
    (hcells : ∀ A B, IsPosComp (profRows P₂, profCols P₂) A B → p ≤ B - A → B = A + (p + w))
    (hKwin : ∀ g, IsPosComp (profRows P₂, profCols P₂) g (g + (p + w)) →
      (∀ x, 1 ≤ x → x ≤ p + w → (g + x ∈ profCols P₂ ↔ x ∈ profCols K)) ∧
        (∀ x, x < p + w → (g + x ∈ profRows P₂ ↔ x ∈ profRows K)))
    (hsrcP : ∀ {s : ℕ} {f : Lambda} (St : Setting p w s f P₁ P₂), s = p + w →
      SourceHeadSums St (boardW (Prof.span P₂) (Prof.properPaddedInverse P₂) jtSeries)
        (Operators.blk (projOp (Prof.span P₂) (Prof.properPaddedInverse P₂) jtSeries)
            (Prof.span P₂ - w) (Prof.span P₂ - w) (w + 1) +
          Operators.blk (projOp (Prof.span P₂) (antiT (Prof.properPaddedInverse P₂)) jtSeries)
            (Prof.span P₂ - w) (Prof.span P₂ - w) (w + 1))) :
    ((¬ ∃ l, LargeComp P₂ p w 1 l) ∧ ∃ a l, LargeComp P₂ p w a l ∧ a + l = M - 1) →
      ∀ x, rhoRow w (boardW (Prof.span P₂) (Prof.properPaddedInverse P₂) jtSeries) ⬝ᵥ x = 0 →
        Operators.blk (projOp (Prof.span P₂) (Prof.properPaddedInverse P₂) jtSeries) p p
            (w + 1) *ᵥ x =
          Operators.blk (projOp (Prof.span P₂) (Prof.properPaddedInverse P₂) jtSeries)
            (Prof.span P₂ - w) (Prof.span P₂ - w) (w + 1) *ᵥ x := by
  rintro ⟨hn1, a, l, hl, hal⟩
  obtain ⟨hspF, -, hM2, hp2, hwp⟩ := IsProperLegalOfPitch.span_data ⟨hχ, hper⟩ hch
  rw [hM] at hM2
  rw [hwid] at hwp
  have hp0 : 0 < p := by omega
  obtain ⟨M', rfl⟩ : ∃ M', M = M' + 1 := ⟨M - 1, by omega⟩
  have hch0 := hch
  obtain ⟨u, hu⟩ := hch
  obtain ⟨-, hpc⟩ := largeComp_cell hp0 hcells hl
  have hP := Cell.properDet_eq_of_schur_eq hS (xi_zero_eq_of_schur hS)
  obtain ⟨S, -, -⟩ := setting_of_component_of_chart ⟨hχ, hper⟩ hu hwid hS hP hpc
    (by omega : p ≤ a * p + (p + w) - a * p)
  have hnc : ¬ CoverHead P₂ p w 1 := by
    rintro ⟨a', l', hl', h1, h2⟩
    have := hl'.pos
    exact hn1 ⟨l', by obtain rfl : a' = 1 := by omega
                      exact hl'⟩
  have hfree : ¬ ∃ a l, LargeComp P₂ p w a l ∧ a ≤ 1 ∧ 1 ≤ a + l := fun ⟨a', l', hl', h1, h2⟩ =>
    hnc ⟨a', l', hl', h1, by omega⟩
  have cF2 := (freeHeadCuts_of_cells K hS hχ hch0 hper hwid hM hsK hini hterm hcells hKwin 1
    (by omega) hnc).2
  rw [one_mul] at cF2
  exact freeFirst_of_border_data hS hχ hch0 hper hwid hM (by omega) hwp S (by omega) hfree cF2
    (hsrcP S (by omega))

/-- **`hFreeT`**: the plain read starts a cell at the first head and the first head of the half-turn
is free. -/
theorem hFreeT_of_border_data {r kK p w M : ℕ} {P₁ P₂ : Profile (r + 1)} (K : Profile kK)
    (hS : P₁.schur = P₂.schur) {χ : Chart} (hχ : χ.IsProperLegal) (hch : χ.IsChartOf P₁.cells)
    (hper : χ.period = p) (hwid : χ.ω.width = w) (hM : span χ.D = M)
    (hsK : Prof.span K = p + w)
    (hini : ∀ j, j < p → wordX P₂.cells j = wordX K.cells j ∧ wordY P₂.cells j = wordY K.cells j)
    (hterm : ∀ c, c < p → wordX P₂.cells (Prof.span P₂ - c) = wordX K.cells (p + w - c) ∧
      wordY P₂.cells (Prof.span P₂ - c) = wordY K.cells (p + w - c))
    (hcells : ∀ A B, IsPosComp (profRows P₂, profCols P₂) A B → p ≤ B - A → B = A + (p + w))
    (hKwin : ∀ g, IsPosComp (profRows P₂, profCols P₂) g (g + (p + w)) →
      (∀ x, 1 ≤ x → x ≤ p + w → (g + x ∈ profCols P₂ ↔ x ∈ profCols K)) ∧
        (∀ x, x < p + w → (g + x ∈ profRows P₂ ↔ x ∈ profRows K)))
    (hsrcM : ∀ {s : ℕ} {f : Lambda} (St : Setting p w s f P₁.rotate P₂.rotate), s = p + w →
      SourceHeadSums St
        (boardW (Prof.span P₂.rotate) (Prof.properPaddedInverse P₂.rotate) jtSeries)
        (Operators.blk (projOp (Prof.span P₂.rotate) (Prof.properPaddedInverse P₂.rotate)
            jtSeries) (Prof.span P₂.rotate - w) (Prof.span P₂.rotate - w) (w + 1) +
          Operators.blk (projOp (Prof.span P₂.rotate)
            (antiT (Prof.properPaddedInverse P₂.rotate)) jtSeries)
            (Prof.span P₂.rotate - w) (Prof.span P₂.rotate - w) (w + 1))) :
    ((∃ l, LargeComp P₂ p w 1 l) ∧ ¬ ∃ a l, LargeComp P₂ p w a l ∧ a + l = M - 1) →
      ∀ x, rhoRow w (boardW (Prof.span P₂) (Prof.properPaddedInverse P₂) jtSeries) ⬝ᵥ x = 0 →
        Operators.blk (projOp (Prof.span P₂) (antiT (Prof.properPaddedInverse P₂)) jtSeries) p p
            (w + 1) *ᵥ x =
          Operators.blk (projOp (Prof.span P₂) (antiT (Prof.properPaddedInverse P₂)) jtSeries)
            (Prof.span P₂ - w) (Prof.span P₂ - w) (w + 1) *ᵥ x := by
  rintro ⟨⟨l, hl⟩, hno⟩
  obtain ⟨hspF, -, hM2, hp2, hwp⟩ := IsProperLegalOfPitch.span_data ⟨hχ, hper⟩ hch
  rw [hM, hwid] at hspF
  rw [hM] at hM2
  rw [hwid] at hwp
  have hp0 : 0 < p := by omega
  obtain ⟨M', rfl⟩ : ∃ M', M = M' + 1 := ⟨M - 1, by omega⟩
  have hsp1 : Prof.span P₁ = (M' + 1) * p + w := (Prof.span_cells (P := P₁)).symm.trans hspF
  have hspan : Prof.span P₂ = Prof.span P₁ := by
    have h1 := span_eq_of_cellSchur_eq P₁.isConnectedSkew_cells P₂.isConnectedSkew_cells
      (by rw [cellSchur_cells, cellSchur_cells]; exact hS)
    rw [Prof.span_cells (P := P₁), Prof.span_cells (P := P₂)] at h1
    exact h1.symm
  have hsp : Prof.span P₂ = (M' + 1) * p + w := hspan.trans hsp1
  have hch0 := hch
  obtain ⟨u, hu⟩ := hch
  obtain ⟨-, hpc⟩ := largeComp_cell hp0 hcells hl
  have hch' : χ.rotate.IsChartOf P₁.rotate.cells := by
    obtain ⟨t, ht⟩ := SkewRibbonPeriod.Chart.isChartOf_rotate hχ hch0
    exact ⟨(((r + 1 : ℕ) : ℤ), P₁.xi 0 + ((r + 1 : ℕ) : ℤ) - 1) + t, by
      rw [Profile.cells_rotate, ht, translate_translate_eq]⟩
  obtain ⟨t', ht'⟩ := hch'
  have hSR : P₁.rotate.schur = P₂.rotate.schur := by
    rw [Profile.schur_rotate, Profile.schur_rotate]; exact hS
  have hPR := Cell.properDet_eq_of_schur_eq hSR (xi_zero_eq_of_schur hSR)
  have hpcR := isPosComp_reflect P₂ hpc
  have hlt := rows_lt_span P₂ (posComp_b hpc).1
  have hMp : (M' + 1) * p = M' * p + p := by ring
  obtain ⟨S, -, -⟩ := setting_of_component_of_chart (χ := χ.rotate) ⟨hχ.rotate, hper⟩ ht'
    ((MarkedInner.width_rotate χ.ω).trans hwid) hSR hPR hpcR (by omega)
  have hnoC : ¬ CoverHead P₂ p w M' := by
    rintro ⟨a', l', hl', h1, h2⟩
    obtain ⟨A, B, hc, hlg, hA, hB⟩ := hl'
    have hbs := rows_lt_span P₂ (posComp_b hc).1
    have : (a' + l') * p < (M' + 1) * p := by omega
    have := Nat.lt_of_mul_lt_mul_right this
    exact hno ⟨a', l', ⟨A, B, hc, hlg, hA, hB⟩, by omega⟩
  have hfreeR : ¬ ∃ a l, LargeComp P₂.rotate p w a l ∧ a ≤ 1 ∧ 1 ≤ a + l := by
    rintro ⟨a', l', hl', h1, h2⟩
    obtain ⟨hle, hL'⟩ := largeComp_rotate hsp hl'
    have := hl'.pos
    exact hno ⟨M' + 1 - a' - l', l', hL', by omega⟩
  have cR := (freeHeadCuts_of_cells K hS hχ hch0 hper hwid hM hsK hini hterm hcells hKwin M'
    (by omega) hnoC).1
  have cF2 : IsCut (antiT (Prof.properPaddedInverse P₂)) (p + (w + 1)) :=
    Cell.isCut_antiT_of _ (by
      rw [show Prof.span P₂ + 1 - (p + (w + 1)) = M' * p by omega]; exact cR)
  exact freeFirst_of_border_data_antiT hS hχ hch0 hper hwid hM (by omega) hwp S (by omega)
    hfreeR cF2 (hsrcM S (by omega))

end SkewRestorationClock.Cell
