/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/FreeStopSettingHpNW.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Cell.StopStartNW
import SkewRestorationClock.Cell.FreeStopChartStartRef
import SkewRestorationClock.Cell.FreeStopSettingHp
import SkewRestorationClock.Cell.UniqFirstInputs
import SkewRestorationClock.Cell.FreeStopSettingFirst
import SkewRestorationClock.Cell.FreeStopSettingNW
import SkewRestorationClock.Cell.FreeStopSettingHpFirst

/-!
# `lem:free-stop` on a chart source: the paired end equality from the setting

`lem_free_stop_chart_setting_first`: `lem_free_stop_on_chart_source_first` without the hypothesis `hp`, produced by
`hp_of_component` for a large component of the mate (the cell at the earliest start), with the cuts after the
head `1` and before the head `M - 1` from `hfc` (both heads are free before the stop).

The comparison of the first and last words of the source and of the mate, and the identification of their initial blocks (`HiniBlocks`), are not used: the stop and the heads are computed from the paired sums (`stopAt_of_starts_nw`, `hsrc_hm_at_window_nw`, `lem_free_stop_chart_start_ref`) and the initial-triple sum (`initial_triple_sum_all`) stands in for the identification.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon SkewRestorationClock.Grid
  SkewRestorationClock.Words SkewRestorationClock.Strip SkewRestorationClock.Domino
  SkewRestorationClock.Windows SkewRestorationClock.Compensation PowerSeries Matrix

theorem lem_free_stop_chart_setting_nw {r kk p w M k d c : ℕ} {P₁ P₂ : Profile (r + 1)} (K : Profile kk)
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
    (hfc : FreeHeadCuts (castBoard P₂ hspan) p w M (CoverHead P₂ p w))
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
  rw [hM] at hM2
  rw [hwid] at hwp
  have hp0 : 0 < p := by omega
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
  have cL : IsCut (castBoard P₂ hspan) ((M - 1) * p) :=
    (hfc (M - 1) (by omega) (by
      have h := hfr.2
      rwa [show M - 1 = M - 1 from rfl] at h)).1
  have hp := hp_of_component hS hχ hch hper hwid hM (by omega) hspan hg cR cL
  exact lem_free_stop_on_chart_source_nw K hS hχ hch hper hwid hM hspan hcd hc hk2 hkM hsK hini hterm
    hcells hKwin hfc hearlyP hearlyT hattain hp hlo hnsP hnsM hfreeP hfreeM


end SkewRestorationClock.Cell
