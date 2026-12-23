/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Grid.FreeActionAll
import SkewRestorationClock.Cell.FreeFirstChart

/-!
# `lem:free-action` in the turned read

Formalizes `shields-2026-skew-restoration-clock.tex`, «Compensated inputs and the last column»
(`lem:free-action`: "In either read").

The minus read is the plus read of the half-turn: `P₁^*` and `P₂^*` have the same Schur function
(`Profile.schur_rotate`), `χ^* = (D^*, ω^*)` is a proper legal chart of `P₁^*` of the same pitch,
width and outer span.  `lem_free_action_all_turn` is `lem_free_action_all` for
`(P₁^*, P₂^*, χ^*)`: the free head `a` of the turned mate acts on `R_0` as a native neutral projection.

Sorry-free.
-/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows SkewRestorationClock.Ribbon

theorem lem_free_action_all_turn {r p w M a : ℕ} {P₁ P₂ : Profile (r + 1)}
    (hS : P₁.schur = P₂.schur) {χ : Chart} (hχ : χ.IsProperLegal) (hch : χ.IsChartOf P₁.cells)
    (hper : χ.period = p) (hwid : χ.ω.width = w) (hspD : span χ.D = M)
    {A B : ℕ} (h0 : IsPosComp (profRows P₂.rotate, profCols P₂.rotate) A B) (hl : p ≤ B - A)
    (ha : a = 1 ∨ a * p + w = B - A)
    (hIH : ∀ (A B : ℕ) (h0 : IsPosComp (profRows P₂.rotate, profCols P₂.rotate) A B),
      p ≤ B - A →
      ∀ (S : Setting p w (B - A) (compProfile h0).schur P₁.rotate P₂.rotate) (k : ℕ), 1 ≤ k →
      k ≤ S.O₂.r → p + w < span (S.cellOf k) →
      ∃ χ' : Chart, χ'.IsProperLegal ∧ χ'.period = p ∧ χ'.ω.width = w ∧
        χ'.IsChartOf (S.cellOf k))
    (hwin : WindowsAgree p χ.rotate.ω.E P₂.rotate.cells ∨
      (WindowsAgree p χ.rotate.ω.rotate.E P₂.rotate.cells ∧
        WindowsAgree p χ.rotate.ω.E P₂.rotate.rotate.cells))
    (hfree : ∀ a₀ l, LargeComp P₂.rotate p w a₀ l → ¬ (a₀ ≤ a ∧ a ≤ a₀ + l)) :
    FreeHeadAction P₂.rotate p M a w := by
  have hD : IsConnectedSkew χ.D := hχ.1
  have hch' : χ.rotate.IsChartOf P₁.rotate.cells := by
    obtain ⟨t, ht⟩ := SkewRibbonPeriod.Chart.isChartOf_rotate hχ hch
    exact ⟨(((r + 1 : ℕ) : ℤ), P₁.xi 0 + ((r + 1 : ℕ) : ℤ) - 1) + t, by
      rw [Profile.cells_rotate, ht, translate_translate_eq]⟩
  have hper' : χ.rotate.period = p := by
    have : χ.rotate.period = χ.ω.rotate.period := rfl
    rw [this, MarkedInner.period_rotate]; exact hper
  have hspD' : span χ.rotate.D = M := by
    change span (SkewGluing.rotate χ.D) = M
    rw [span_rotate]; exact hspD
  exact lem_free_action_all (P₁ := P₁.rotate) (P₂ := P₂.rotate) (χ := χ.rotate)
    (by rw [Profile.schur_rotate, Profile.schur_rotate]; exact hS) hχ.rotate hch' hper'
    ((MarkedInner.width_rotate χ.ω).trans hwid) hspD' h0 hl ha hIH hwin hfree

end SkewRestorationClock.Grid
