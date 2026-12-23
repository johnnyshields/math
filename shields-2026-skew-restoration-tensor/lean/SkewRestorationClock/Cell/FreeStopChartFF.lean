/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/FreeStopChartFF.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Cell.FreeStopFreeFirst

/-!
# `lem:free-stop` on a chart source with `eq:free-first` from lane-cell-n2's theorems

`lem_free_stop_chart_ff`: `lem_free_stop_chart_small` with `hfreeP`, `hfreeM` produced by
`hfree_of_setting`; the inputs of the two reads of `eq:free-first` left are the `SourceHeadSums` of
the `Setting`s of the cell (plain read) and of its reflection (rotated profiles), and `NoSmallCrossing`.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon SkewRestorationClock.Grid
  SkewRestorationClock.Words SkewRestorationClock.Strip SkewRestorationClock.Domino
  SkewRestorationClock.Windows SkewRestorationClock.Compensation PowerSeries Matrix

theorem lem_free_stop_chart_ff {r kk p w M k d c : ℕ} {P₁ P₂ : Profile (r + 1)} (K : Profile kk)
    (hS : P₁.schur = P₂.schur) {χ : Chart} (hχ : χ.IsProperLegal) (hch : χ.IsChartOf P₁.cells)
    (hper : χ.period = p) (hwid : χ.ω.width = w) (hM : span χ.D = M)
    (hspan : Prof.span P₂ = Prof.span P₁)
    (hcd : c + d = w) (hc : 1 ≤ c) (hk2 : 2 ≤ k) (hkM : k < M)
    (hsK : Prof.span K = p + w)
    (hini : ∀ j, j < p → wordX P₂.cells j = wordX K.cells j ∧ wordY P₂.cells j = wordY K.cells j)
    (hterm : ∀ c, c < p → wordX P₂.cells (Prof.span P₂ - c) = wordX K.cells (p + w - c) ∧
      wordY P₂.cells (Prof.span P₂ - c) = wordY K.cells (p + w - c))
    (hcells : ∀ A B, IsPosComp (profRows P₂, profCols P₂) A B → p ≤ B - A → B = A + (p + w))
    (hKwin : ∀ g, IsPosComp (profRows P₂, profCols P₂) g (g + (p + w)) →
      (∀ x, 1 ≤ x → x ≤ p + w → (g + x ∈ profCols P₂ ↔ x ∈ profCols K)) ∧
        (∀ x, x < p + w → (g + x ∈ profRows P₂ ↔ x ∈ profRows K)))
    (hSmall : NoSmallCrossing P₂ p w)
    (hearlyP : ∀ a l, LargeComp P₂ p w a l → k ≤ a)
    (hearlyT : ∀ a l, LargeComp P₂ p w a l → k ≤ M - (a + l))
    (hattain : (∃ l, LargeComp P₂ p w k l) ∨ ∃ a l, LargeComp P₂ p w a l ∧ a + l = M - k)
    (hlo : ∀ j, 1 ≤ j → j < k → LargestOnceAt (Prof.properPaddedInverse P₁)
      (antiT (Prof.properPaddedInverse P₁)) (j * p) w d)
    (hwF : ∀ j, j ≤ w → wordX P₁.cells j = wordX P₂.cells j ∧ wordY P₁.cells j = wordY P₂.cells j)
    (hwL : ∀ j, j ≤ w → wordX P₁.cells (Prof.span P₁ - j) = wordX P₂.cells (Prof.span P₂ - j) ∧
      wordY P₁.cells (Prof.span P₁ - j) = wordY P₂.cells (Prof.span P₂ - j))
    (hnsP : Operators.blk (projOp (Prof.span P₁) (castBoard P₂ hspan) jtSeries) (1 * p) (1 * p)
        (w + 1) 0 (Fin.last w) = 0)
    (hnsM : Operators.blk (projOp (Prof.span P₁) (antiT (castBoard P₂ hspan)) jtSeries) (1 * p)
        (1 * p) (w + 1) 0 (Fin.last w) = 0)
    (hsrcP : ∀ {s : ℕ} {f : Lambda} (St : Setting p w s f P₁ P₂), s = p + w →
      SourceHeadSums St (boardW (Prof.span P₂) (Prof.properPaddedInverse P₂) jtSeries)
        (Operators.blk (projOp (Prof.span P₂) (Prof.properPaddedInverse P₂) jtSeries)
            (Prof.span P₂ - w) (Prof.span P₂ - w) (w + 1) +
          Operators.blk (projOp (Prof.span P₂) (antiT (Prof.properPaddedInverse P₂)) jtSeries)
            (Prof.span P₂ - w) (Prof.span P₂ - w) (w + 1)))
    (hsrcM : ∀ {s : ℕ} {f : Lambda} (St : Setting p w s f P₁.rotate P₂.rotate), s = p + w →
      SourceHeadSums St (boardW (Prof.span P₂.rotate) (Prof.properPaddedInverse P₂.rotate) jtSeries)
        (Operators.blk (projOp (Prof.span P₂.rotate) (Prof.properPaddedInverse P₂.rotate) jtSeries)
            (Prof.span P₂.rotate - w) (Prof.span P₂.rotate - w) (w + 1) +
          Operators.blk (projOp (Prof.span P₂.rotate)
            (antiT (Prof.properPaddedInverse P₂.rotate)) jtSeries)
            (Prof.span P₂.rotate - w) (Prof.span P₂.rotate - w) (w + 1))) :
    (devOf (Operators.blk (projOp (Prof.span P₁) (castBoard P₂ hspan) jtSeries) 0 0 (w + 1))
      (Operators.blk (projOp (Prof.span P₁) (castBoard P₂ hspan) jtSeries) (1 * p) (1 * p)
        (w + 1)) *ᵥ mono w w) ⟨c, by omega⟩ = 0 := by
  classical
  obtain ⟨hspF, -, hM2, hp2, hwp⟩ := IsProperLegalOfPitch.span_data ⟨hχ, hper⟩ hch
  rw [hM, hwid] at hspF
  rw [hM] at hM2
  rw [hwid] at hwp
  have hp0 : 0 < p := by omega
  have hsp : Prof.span P₁ = M * p + w := (Prof.span_cells (P := P₁)).symm.trans hspF
  have hsp₂ : Prof.span P₂ = M * p + w := hspan.trans hsp
  obtain ⟨u, hu⟩ := hch
  have hxi : P₁.xi 0 = P₂.xi 0 := by
    have h1 := span_eq_of_cellSchur_eq P₁.isConnectedSkew_cells P₂.isConnectedSkew_cells
      (by rw [cellSchur_cells, cellSchur_cells]; exact hS)
    rw [Prof.span_cells (P := P₁), Prof.span_cells (P := P₂)] at h1
    have a1 := P₁.xi_pos 0
    have a2 := P₂.xi_pos 0
    have : (P₁.xi 0).toNat = (P₂.xi 0).toNat := h1
    omega
  have hP := Cell.properDet_eq_of_schur_eq hS hxi
  have hgrid : LargeOnGrid P₂ p w :=
    largeOnGrid_of_chart ⟨hχ, hper⟩ hu hwid hS hP
  have hfc0 := freeHeadCuts_of_posComp P₂ hp0 hwp hsp₂ hgrid hSmall
  have hfc : FreeHeadCuts (castBoard P₂ hspan) p w M (CoverHead P₂ p w) := fun i hi hnc =>
    ⟨n17_cast_cut P₂ hspan (hfc0 i hi hnc).1, n17_cast_cut P₂ hspan (hfc0 i hi hnc).2⟩
  have hcomp : ∀ a l, LargeComp P₂ p w a l → l = 1 ∧
      IsPosComp (profRows P₂, profCols P₂) (a * p) (a * p + (p + w)) :=
    fun a l h => largeComp_cell hp0 hcells h
  have hpc : ∃ g, IsPosComp (profRows P₂, profCols P₂) g (g + (p + w)) := by
    rcases hattain with ⟨l, hl⟩ | ⟨a, l, hl, -⟩
    · exact ⟨k * p, (hcomp k l hl).2⟩
    · exact ⟨a * p, (hcomp a l hl).2⟩
  obtain ⟨g, hg⟩ := hpc
  have hfr := free_before_start hearlyP hearlyT 1 le_rfl (by omega)
  have cR : IsCut (castBoard P₂ hspan) (p + (w + 1)) := by
    have := (hfc 1 (by omega) hfr.1).2
    rwa [one_mul] at this
  have cL : IsCut (castBoard P₂ hspan) ((M - 1) * p) := (hfc (M - 1) (by omega) hfr.2).1
  obtain ⟨hfP, hfM⟩ := hfree_of_setting hS hχ ⟨u, hu⟩ hper hwid hM (by omega) hspan hg cR cL hfr.1
    hfr.2 hsrcP hsrcM
  exact lem_free_stop_chart_small K hS hχ ⟨u, hu⟩ hper hwid hM hspan hcd hc hk2 hkM hsK hini hterm
    hcells hKwin hSmall hearlyP hearlyT hattain hlo hwF hwL hnsP hnsM hfP hfM

end SkewRestorationClock.Cell
