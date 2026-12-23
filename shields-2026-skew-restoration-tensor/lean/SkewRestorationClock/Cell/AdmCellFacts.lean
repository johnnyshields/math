/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/AdmCellFacts.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Cell.FreeStopChartFinal
import SkewRestorationClock.Cell.AdmCellSetup
import SkewRestorationClock.Cell.FreeStopHp

/-!
# The consequences of the cell setting at the earliest start

`cellSetting_facts`: in the setting of `lem:windows` and `sec:cell` (`K`, its windows and flags, every large
component a cell) with the earliest start `k ≥ 2`, the mate has the free-head cuts of `lem:cell-blocks`
(`FreeHeadCuts` from `noSmallCrossing_of_cells`), the cut at the terminal window `M p`, the paired end
equality of the mate board (`hp_of_component`) and `eq:free-first` in both reads
(`hfree_of_setting_closed`), all on `castBoard P₂ hspan` over `Prof.span P₁`.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon SkewRestorationClock.Grid
  SkewRestorationClock.Words SkewRestorationClock.Strip SkewRestorationClock.Domino
  SkewRestorationClock.Windows SkewRestorationClock.Compensation PowerSeries Matrix

theorem cellSetting_facts {r kk p w M k : ℕ} {P₁ P₂ : Profile (r + 1)} (K : Profile kk)
    (hS : P₁.schur = P₂.schur) {χ : Chart} (hχ : χ.IsProperLegal) (hch : χ.IsChartOf P₁.cells)
    (hper : χ.period = p) (hwid : χ.ω.width = w) (hM : span χ.D = M)
    (hspan : Prof.span P₂ = Prof.span P₁) (hk2 : 2 ≤ k) (hkM : k < M)
    (hsK : Prof.span K = p + w)
    (hini : ∀ j, j < p → wordX P₂.cells j = wordX K.cells j ∧ wordY P₂.cells j = wordY K.cells j)
    (hterm : ∀ c, c < p → wordX P₂.cells (Prof.span P₂ - c) = wordX K.cells (p + w - c) ∧
      wordY P₂.cells (Prof.span P₂ - c) = wordY K.cells (p + w - c))
    (hcells : ∀ A B, IsPosComp (profRows P₂, profCols P₂) A B → p ≤ B - A → B = A + (p + w))
    (hKwin : ∀ g, IsPosComp (profRows P₂, profCols P₂) g (g + (p + w)) →
      (∀ x, 1 ≤ x → x ≤ p + w → (g + x ∈ profCols P₂ ↔ x ∈ profCols K)) ∧
        (∀ x, x < p + w → (g + x ∈ profRows P₂ ↔ x ∈ profRows K)))
    (hearlyP : ∀ a l, LargeComp P₂ p w a l → k ≤ a)
    (hearlyT : ∀ a l, LargeComp P₂ p w a l → k ≤ M - (a + l))
    (hattain : (∃ l, LargeComp P₂ p w k l) ∨ ∃ a l, LargeComp P₂ p w a l ∧ a + l = M - k) :
    FreeHeadCuts (castBoard P₂ hspan) p w M (CoverHead P₂ p w) ∧
    IsCut (castBoard P₂ hspan) (M * p) ∧
    (∀ x, rhoRow w (boardW (Prof.span P₁) (castBoard P₂ hspan) jtSeries) ⬝ᵥ x = 0 →
      InKe w (((Operators.blk (projOp (Prof.span P₁) (castBoard P₂ hspan) jtSeries) 0 0 (w + 1) -
          Operators.blk (projOp (Prof.span P₁) (castBoard P₂ hspan) jtSeries) (M * p) (M * p)
            (w + 1)) -
        adj (gram w (boardW (Prof.span P₁) (castBoard P₂ hspan) jtSeries))
          (Operators.blk (projOp (Prof.span P₁) (castBoard P₂ hspan) jtSeries) 0 0 (w + 1) -
            Operators.blk (projOp (Prof.span P₁) (castBoard P₂ hspan) jtSeries) (M * p) (M * p)
              (w + 1))) *ᵥ x)) ∧
    (∀ x, rhoRow w (boardW (Prof.span P₁) (castBoard P₂ hspan) jtSeries) ⬝ᵥ x = 0 →
      Operators.blk (projOp (Prof.span P₁) (castBoard P₂ hspan) jtSeries) (1 * p) (1 * p) (w + 1) *ᵥ
        x = Operators.blk (projOp (Prof.span P₁) (castBoard P₂ hspan) jtSeries) (M * p) (M * p)
          (w + 1) *ᵥ x) ∧
    (∀ x, rhoRow w (boardW (Prof.span P₁) (castBoard P₂ hspan) jtSeries) ⬝ᵥ x = 0 →
      Operators.blk (projOp (Prof.span P₁) (antiT (castBoard P₂ hspan)) jtSeries) (1 * p) (1 * p)
          (w + 1) *ᵥ x =
        Operators.blk (projOp (Prof.span P₁) (antiT (castBoard P₂ hspan)) jtSeries) (M * p) (M * p)
          (w + 1) *ᵥ x) := by
  classical
  have hSmall := noSmallCrossing_of_cells K hS hχ hch hper hwid hM hsK hini hterm hcells hKwin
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
  have hp := hp_of_component hS hχ ⟨u, hu⟩ hper hwid hM (by omega) hspan hg cR cL
  obtain ⟨hfP, hfM⟩ := hfree_of_setting_closed hS hχ ⟨u, hu⟩ hper hwid hM (by omega) hspan hg cR cL
    hfr.1 hfr.2
  exact ⟨hfc, (hfc M le_rfl (not_cover_top hsp₂)).1, hp, hfP, hfM⟩

end SkewRestorationClock.Cell
