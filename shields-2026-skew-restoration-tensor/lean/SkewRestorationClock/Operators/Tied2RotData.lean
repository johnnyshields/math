/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Operators/Tied2RotData.lean (nonspanning ribbon head inclusions (ribbonSelInclNonspanning))
import SkewRestorationClock.Operators.HeadsHalfTurn
import SkewRestorationClock.Operators.Tied2CaseSplit
import SkewRestorationClock.Windows.BordersWinCells
import SkewRestorationClock.Statements.Setting
import SkewRestorationClock.Ribbon.Reduction
import SkewRibbonPeriod.Reduction.HeightChain

/-!
# The half-turn of a chart and its mate

Formalizes the half-turn symmetry used for "orient toward its terminal owner"
(`shields-2026-skew-restoration-clock.tex`, `lem:unique-end`): the half-turn of a proper legal chart with
ribbon outer is a proper legal chart with ribbon outer of the half-turn diagram, the half-turn profiles are
Schur mates, and the proper board of the half-turn profile is the turn of the proper board
(`properPaddedInverse_rotate`).

`rot_chart_data` collects the chart-level facts needed to apply the branch theorems to
`(χ.rotate, rotate F, PF.rotate, PH.rotate)`.

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open SkewGluing SkewRestorationClock.Words

/-- The half-turn of a ribbon is a ribbon. -/
theorem isRibbon_rotate {D : Diagram} (hD : Ribbon.IsRibbon D) : Ribbon.IsRibbon (rotate D) := by
  refine ⟨isConnectedSkew_rotate hD.1, fun k hk => ?_⟩
  have hsp := span_eq_of_isConnectedSkew hD.1
  have hsr := span_rotate (D := D)
  rw [heightB_eq_height (isConnectedSkew_rotate hD.1) hk,
    SkewRibbonPeriod.height_rotate_at hD.1]
  have := hD.2 (span D - 1 - k) (by rw [hsr] at hk; omega)
  rw [heightB_eq_height hD.1 (by rw [hsr] at hk; omega)] at this
  have e : ((span D - 1 - k : ℕ) : ℤ) = (span D : ℤ) - 1 - k := by
    rw [hsr] at hk
    omega
  rwa [e] at this

/-- **The chart-level data of the half-turn.** -/
theorem rot_chart_data {F : Diagram} {χ : Chart} {p : ℕ} (hχ : IsProperLegalOfPitch χ p)
    (hF' : χ.IsChartOf F) (hD : Ribbon.IsRibbon χ.D) {r r' : ℕ} (PF : Profile (r + 1))
    (PH : Profile (r' + 1)) (v : ℤ × ℤ) (hFeq : F = translate v PF.cells)
    (hS : PF.schur = PH.schur) :
    IsProperLegalOfPitch χ.rotate p ∧ χ.rotate.IsChartOf (rotate F) ∧ Ribbon.IsRibbon χ.rotate.D ∧
      (∃ v' : ℤ × ℤ, rotate F = translate v' PF.rotate.cells) ∧
      PF.rotate.schur = PH.rotate.schur ∧ χ.rotate.ω.width = χ.ω.width ∧
      span χ.rotate.D = span χ.D := by
  refine ⟨⟨hχ.1.rotate, hχ.2⟩, TwoRoots.chart_rotate hχ.1 hF', isRibbon_rotate hD, ?_, ?_,
    MarkedInner.width_rotate _, span_rotate⟩
  · refine ⟨-v + (-(((r + 1 : ℕ) : ℤ), PF.xi 0 + (r + 1 : ℕ) - 1)), ?_⟩
    rw [hFeq, rotate_translate_eq, SkewRestorationClock.Windows.rotate_cells_eq, translate_translate]
  · rw [Profile.schur_rotate, Profile.schur_rotate]; exact hS

end SkewRestorationClock.Operators
