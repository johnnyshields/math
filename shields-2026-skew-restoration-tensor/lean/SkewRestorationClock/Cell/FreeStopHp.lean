/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/FreeStopHp.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Cell.FreeStopSetting
import SkewRestorationClock.Cell.FreeFirstChartPaired
import SkewRestorationClock.Cell.FreeStopHeights

/-!
# The paired end equality of the mate from the setting

Formalizes `shields-2026-skew-restoration-clock.tex`, «Admitting a mark on a single copy»
(`sec:cell`): "They agree with the corresponding proper heads of `K` by the two windows. [...] Apply
the paired end equalities".

`hp_of_component`: a large positive component `[g, g + p + w]` of the mate (a cell), the cuts of the
mate board after the head `1` and before the head `M - 1`, and the setting of a chart source give the
paired end equality of the mate board in the form of `lem_free_stop_on_chart_source`
(`chart_hpaired` for the `Setting` of the component, the heights of the outer at `1` and `M - 2` from
the two cuts by `free_heads_heights`, and the cast of the board and of its terminal window).

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon SkewRestorationClock.Grid
  SkewRestorationClock.Words SkewRestorationClock.Strip SkewRestorationClock.Domino
  SkewRestorationClock.Windows SkewRestorationClock.Compensation PowerSeries Matrix

theorem hp_of_component {r p w M g : ℕ} {P₁ P₂ : Profile (r + 1)}
    (hS : P₁.schur = P₂.schur) {χ : Chart} (hχ : χ.IsProperLegal) (hch : χ.IsChartOf P₁.cells)
    (hper : χ.period = p) (hwid : χ.ω.width = w) (hM : span χ.D = M) (hM3 : 3 ≤ M)
    (hspan : Prof.span P₂ = Prof.span P₁)
    (hpc : IsPosComp (profRows P₂, profCols P₂) g (g + (p + w)))
    (cR : IsCut (castBoard P₂ hspan) (p + (w + 1)))
    (cL : IsCut (castBoard P₂ hspan) ((M - 1) * p)) :
    ∀ x, rhoRow w (boardW (Prof.span P₁) (castBoard P₂ hspan) jtSeries) ⬝ᵥ x = 0 →
      InKe w (((Operators.blk (projOp (Prof.span P₁) (castBoard P₂ hspan) jtSeries) 0 0 (w + 1) -
          Operators.blk (projOp (Prof.span P₁) (castBoard P₂ hspan) jtSeries) (M * p) (M * p)
            (w + 1)) -
        adj (gram w (boardW (Prof.span P₁) (castBoard P₂ hspan) jtSeries))
          (Operators.blk (projOp (Prof.span P₁) (castBoard P₂ hspan) jtSeries) 0 0 (w + 1) -
            Operators.blk (projOp (Prof.span P₁) (castBoard P₂ hspan) jtSeries) (M * p) (M * p)
              (w + 1))) *ᵥ x) := by
  classical
  obtain ⟨hspF, -, hM2, hp2, hwp⟩ := IsProperLegalOfPitch.span_data ⟨hχ, hper⟩ hch
  rw [hM, hwid] at hspF
  rw [hwid] at hwp
  have hsp : Prof.span P₁ = M * p + w := (Prof.span_cells (P := P₁)).symm.trans hspF
  obtain ⟨hh1, hh⟩ := free_heads_heights ⟨hχ, hper⟩ hch P₁ P₂ 0
    (SkewGluing.translate_zero).symm hS hspan (by rw [hwid]; exact cR)
    (by rw [hM]; exact cL)
  rw [hM] at hh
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
  obtain ⟨S, -, -⟩ := setting_of_component_of_chart ⟨hχ, hper⟩ hu hwid hS hP hpc
    (by omega : p ≤ g + (p + w) - g)
  obtain ⟨M', rfl⟩ : ∃ M', M = M' + 1 := ⟨M - 1, by omega⟩
  have key := chart_hpaired hS hχ ⟨u, hu⟩ hper hwid hM (by omega) hwp
    (by simpa using hh1) (by have e : M' + 1 - 2 = M' - 1 := by omega
                             rw [e] at hh; exact hh) S (by omega)
  have hspan2 : Prof.span P₂ - w = (M' + 1) * p := by
    have := hspan.trans hsp; omega
  rw [hspan2] at key
  intro x hx
  rw [boardW_castBoard P₂ hspan] at hx ⊢
  have e1 : ∀ a, Operators.blk (projOp (Prof.span P₁) (castBoard P₂ hspan) jtSeries) a a (w + 1) =
      Operators.blk (projOp (Prof.span P₂) (Prof.properPaddedInverse P₂) jtSeries) a a (w + 1) :=
    fun a => blk_projOp_cast P₂ hspan a (w + 1)
  simp only [e1]
  exact key x hx

end SkewRestorationClock.Cell
