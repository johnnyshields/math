/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/FreeStopSettingSmallNW.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Cell.StopStartNW
import SkewRestorationClock.Cell.FreeStopChartStartRef
import SkewRestorationClock.Grid.FreeCutsHeights
import SkewRestorationClock.Cell.FreeStopSettingSmall
import SkewRestorationClock.Cell.UniqFirstInputs
import SkewRestorationClock.Cell.FreeStopSettingHpFirst
import SkewRestorationClock.Cell.FreeStopSettingHpNW
import SkewRestorationClock.Cell.FreeStopSettingSmallFirst

/-!
# `lem:free-stop` on a chart source: the free-head cuts as the crossing statement `NoSmallCrossing`

Formalizes `shields-2026-skew-restoration-clock.tex`, «The whole cell and the first internal head»
(`lem:cell-blocks`: "Free heads have their two actual cuts"; proof: "The bounded crossing assertion
of `lem:paired` with `d = p` gives the free cuts").

`lem_free_stop_chart_small_first`: `lem_free_stop_chart_setting_first` with `hfc` replaced by the crossing statement
`NoSmallCrossing P₂ p w` (no positive component of the flags of the mate of span below `p` contains a
grid position `i p` or `i p + w + 1` in `(A, B]`).  The large components lie on the grid by
`largeOnGrid_of_chart`, and `freeHeadCuts_of_posComp` gives `FreeHeadCuts`; conversely `NoSmallCrossing`
is equivalent to `FreeHeadCuts` for such a mate (`noSmallCrossing_iff_balanced`), so this is the exact
statement `hfc` asserts.

The comparison of the first and last words of the source and of the mate, and the identification of their initial blocks (`HiniBlocks`), are not used: the stop and the heads are computed from the paired sums (`stopAt_of_starts_nw`, `hsrc_hm_at_window_nw`, `lem_free_stop_chart_start_ref`) and the initial-triple sum (`initial_triple_sum_all`) stands in for the identification.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon SkewRestorationClock.Grid
  SkewRestorationClock.Words SkewRestorationClock.Strip SkewRestorationClock.Domino
  SkewRestorationClock.Windows SkewRestorationClock.Compensation PowerSeries Matrix

theorem lem_free_stop_chart_small_nw {r kk p w M k d c : ℕ} {P₁ P₂ : Profile (r + 1)} (K : Profile kk)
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
    (hnsP : Operators.blk (projOp (Prof.span P₁) (castBoard P₂ hspan) jtSeries) (1 * p) (1 * p)
        (w + 1) 0 (Fin.last w) = 0)
    (hnsM : Operators.blk (projOp (Prof.span P₁) (antiT (castBoard P₂ hspan)) jtSeries) (1 * p)
        (1 * p) (w + 1) 0 (Fin.last w) = 0)
    (hfreeP : ∀ x, rhoRow w (boardW (Prof.span P₁) (castBoard P₂ hspan) jtSeries) ⬝ᵥ x = 0 →
      Operators.blk (projOp (Prof.span P₁) (castBoard P₂ hspan) jtSeries) (1 * p) (1 * p) (w + 1) *ᵥ
        x = Operators.blk (projOp (Prof.span P₁) (castBoard P₂ hspan) jtSeries) (M * p) (M * p)
          (w + 1) *ᵥ x)
    (hfreeM : ∀ x, rhoRow w (boardW (Prof.span P₁) (castBoard P₂ hspan) jtSeries) ⬝ᵥ x = 0 →
      Operators.blk (projOp (Prof.span P₁) (antiT (castBoard P₂ hspan)) jtSeries) (1 * p) (1 * p)
          (w + 1) *ᵥ x =
        Operators.blk (projOp (Prof.span P₁) (antiT (castBoard P₂ hspan)) jtSeries) (M * p) (M * p)
          (w + 1) *ᵥ x) :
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
  exact lem_free_stop_chart_setting_nw K hS hχ ⟨u, hu⟩ hper hwid hM hspan hcd hc hk2 hkM hsK hini hterm
    hcells hKwin hfc hearlyP hearlyT hattain hlo hnsP hnsM hfreeP hfreeM


end SkewRestorationClock.Cell
