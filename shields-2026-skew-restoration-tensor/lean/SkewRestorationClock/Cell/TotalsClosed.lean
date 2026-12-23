/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/TotalsClosed.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Cell.TotalsColor
import SkewRestorationClock.Cell.TotalsUnit
import SkewRestorationClock.Cell.PropAdmissionNW

/-!
# Unconditional `TotalsBundle`, `CellTotalsNW`, and `Grid.PropAdmission`

Formalizes `shields-2026-skew-restoration-clock.tex`, «Admitting a mark on a single copy»
(`prop:admission`): "When all large components are cell components, their common inner `K` admits
a legal mark of pitch `p`."

* `totalsBundle_of_chart`: for a proper legal chart source `P₁` with nonribbon outer `χ.D` and
  a Schur mate `P₂`, `TotalsBundle P₁ P₂ hspan p χ.ω.width` holds unconditionally — both on
  `(P₁, P₂)` (`htot_of_chart`, `htotU_of_chart`) and on the half-turned pair `(P₁.rotate,
  P₂.rotate)` (via `χ.rotate`, `Profile.schur_rotate`, `Operators.isRibbon_rotate`, and
  `MarkedInner.width_rotate`).
* `cellTotalsNW : CellTotalsNW` unconditionally.
* `propAdmission_unconditional : Grid.PropAdmission` unconditionally (`propAdmission_nw`).

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon SkewRestorationClock.Grid
  SkewRestorationClock.Words SkewRestorationClock.Strip SkewRestorationClock.Domino
  SkewRestorationClock.Windows SkewRestorationClock.Compensation

/-- **Unconditional `TotalsBundle` for a chart source with nonribbon outer and a Schur mate.** -/
theorem totalsBundle_of_chart {m p : ℕ} {P₁ P₂ : Profile (m + 1)} {χ : Chart}
    (hχp : IsProperLegalOfPitch χ p) (hch : χ.IsChartOf P₁.cells) (hD : ¬ IsRibbon χ.D)
    (hpos : 0 < χ.ω.width) (hS : P₁.schur = P₂.schur)
    (hspan : Prof.span P₂ = Prof.span P₁) :
    TotalsBundle P₁ P₂ hspan p χ.ω.width := by
  have hχR : IsProperLegalOfPitch χ.rotate p := ⟨hχp.1.rotate, hχp.2⟩
  obtain ⟨t, ht⟩ := SkewRibbonPeriod.Chart.isChartOf_rotate hχp.1 hch
  have hchR : χ.rotate.IsChartOf P₁.rotate.cells :=
    ⟨(((m + 1 : ℕ) : ℤ), P₁.xi 0 + ((m + 1 : ℕ) : ℤ) - 1) + t, by
      rw [Profile.cells_rotate, ht, translate_translate_eq]⟩
  have hDR : ¬ IsRibbon χ.rotate.D := by
    intro h
    apply hD
    have := Operators.isRibbon_rotate h
    rwa [show (SkewGluing.rotate χ.rotate.D) = χ.D from SkewGluing.rotate_rotate] at this
  have hwidR : χ.rotate.ω.width = χ.ω.width := MarkedInner.width_rotate χ.ω
  have hSR : P₁.rotate.schur = P₂.rotate.schur := by
    rw [Profile.schur_rotate, Profile.schur_rotate]; exact hS
  exact ⟨htot_of_chart hχp hch hD rfl hS hspan,
    htotU_of_chart hχp hch hD rfl hS hspan hpos,
    htot_of_chart hχR hchR hDR hwidR hSR (rot_hspan hspan),
    htotU_of_chart hχR hchR hDR hwidR hSR (rot_hspan hspan) hpos⟩

/-- **`CellTotalsNW` holds unconditionally.** -/
theorem cellTotalsNW : CellTotalsNW := by
  intro F χ p hχp hF hD hpos m P₁ P₂ u hFu hS hlarge
  have hch := isChartOf_cells hF P₁ u hFu
  exact totalsBundle_of_chart hχp hch hD hpos hS.symm (span_eq_of_schur_eq' P₂ P₁ hS)

/-- **`Grid.PropAdmission` holds unconditionally** (`prop:admission`). -/
theorem propAdmission_unconditional : Grid.PropAdmission :=
  propAdmission_nw cellTotalsNW

end SkewRestorationClock.Cell
