/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/ChartMateSetting.lean (private return on a chart source (privateReturnFinal_chart_source), N3 adapter)
import SkewRestorationClock.Domino.ChartLargeHeights
import SkewRestorationClock.Domino.MateLargeComponent

/-!
# A `Setting` for every connected Schur mate of a chart source with a child

Formalizes `shields-2026-skew-restoration-clock.tex`, «Whole components and the two end windows»
(`lem:windows`, tex l. 235-236 and l. 521): the source `F = D ∘_ω E` of a proper legal chart of
pitch `p` whose outer has a component `C` of its interior, and any connected Schur mate `H` with a
profile `P₂` of the same number of rows.

`chart_mate_setting`: `H` has a positive component `[A, B]` of span `N_C p + w ≥ p`
(`chart_mate_posComp`) and a `Windows.Setting p w (B - A) f P₁ P₂` with the occurrence of that
component (`setting_of_component_of_chart`), with no hypothesis on the mate beyond the Schur
equality.

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open SkewGluing SkewRestorationClock SkewRestorationClock.Operators SkewRestorationClock.Ribbon
  SkewRestorationClock.Windows SkewRestorationClock.Grid

/-- **A `Setting` of the large child `C` for every Schur mate of a chart source.** -/
theorem chart_mate_setting {χ : Chart} {p : ℕ} (hχ : IsProperLegalOfPitch χ p) {r : ℕ}
    {P₁ P₂ : Profile (r + 1)} {v : ℤ × ℤ} (hF : P₁.cells = translate v χ.parent)
    (hS : P₁.schur = P₂.schur) {C : Diagram}
    (hC : C ∈ CornerGluing.edgeComponents (CornerGluing.diagramInterior χ.D)) :
    ∃ (A B : ℕ) (h0 : IsPosComp (profRows P₂, profCols P₂) A B),
      p ≤ B - A ∧ ∃ S : Windows.Setting p χ.ω.width (B - A) (compProfile h0).schur P₁ P₂,
        ∃ i, i < S.O₂.r ∧ S.O₂.a (i + 1) = A := by
  obtain ⟨A, B, h0, -, -, hlarge⟩ := chart_mate_posComp hχ hF hS hC
  obtain ⟨S, hS', -⟩ := setting_of_component_of_chart hχ hF rfl hS (properDet_eq_of_schur hS) h0
    hlarge
  exact ⟨A, B, h0, hlarge, S, hS'⟩

end SkewRestorationClock.Domino
