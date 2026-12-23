/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/RibbonInterior.lean (full module, needed by a sibling lane in addition to `freeHeadIsNative_twoMark`)
import SkewRestorationClock.Domino.ChartMateSetting
import SkewRestorationClock.Ribbon.Reduction

/-!
# A nonribbon outer has a component of its interior

Formalizes `shields-2026-skew-restoration-clock.tex`, «The leading levels on the pitch cycle» and
«Whole components and the two end windows» (tex l. 235-236): "There are none exactly when the outer
is a ribbon, that is, when `D^-` is empty."

`interior_nonempty_of_not_ribbon`: a connected skew diagram with a diagonal of height other than
`1` has a cell whose southeast neighbor is in the diagram (two cells of one diagonal and the skew
rectangle between them).  `edgeComponents_nonempty_of_not_ribbon`: its interior has a component.
`chart_mate_posComp_of_not_ribbon`, `chart_mate_setting_of_not_ribbon`: the statements of
`Domino/MateLargeComponent` and `Domino/ChartMateSetting` with the hypothesis on the component
replaced by `¬ IsRibbon χ.D`.

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open SkewGluing SkewRestorationClock SkewRestorationClock.Operators SkewRestorationClock.Ribbon
  SkewRestorationClock.Windows SkewRestorationClock.Grid SkewRestorationClock.Words

/-- **A nonribbon connected skew diagram has a nonempty southeast interior.** -/
theorem interior_nonempty_of_not_ribbon {D : Diagram} (hD : IsConnectedSkew D)
    (h : ¬ IsRibbon D) : (CornerGluing.diagramInterior D).Nonempty := by
  have hk : ∃ k, k < span D ∧ heightB D k ≠ 1 := by
    by_contra hcon
    push Not at hcon
    exact h ⟨hD, hcon⟩
  obtain ⟨k, hks, hk1⟩ := hk
  have hne := nonempty_diagRows_of_lt hD hks
  have hH := heightB_eq hD hks
  have hlt : lowEnd D k < highEnd D k := by
    have h0 := diagLo_le_diagHi (D := D) (k := minContent D + k) (mem_contents.mpr hne)
    unfold lowEnd highEnd at hH ⊢
    omega
  unfold lowEnd highEnd at hlt
  have hlo := diagLo_mem (D := D) (k := minContent D + k) (mem_contents.mpr hne)
  have hhi := diagHi_mem (D := D) (k := minContent D + k) (mem_contents.mpr hne)
  set c := minContent D + (k : ℤ) with hc
  have hmem : (diagLo D c + 1, diagLo D c + c + 1) ∈ D :=
    hD.1.mem hlo hhi (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  refine ⟨(diagLo D c, diagLo D c + c), ?_⟩
  unfold CornerGluing.diagramInterior
  rw [Finset.mem_filter]
  refine ⟨hlo, ?_⟩
  have : ((diagLo D c, diagLo D c + c) : ℤ × ℤ) + CornerGluing.eCell =
      (diagLo D c + 1, diagLo D c + c + 1) := by
    simp [CornerGluing.eCell]
  rw [this]; exact hmem

/-- **The interior of a nonribbon connected skew diagram has a component.** -/
theorem edgeComponents_nonempty_of_not_ribbon {D : Diagram} (hD : IsConnectedSkew D)
    (h : ¬ IsRibbon D) :
    ∃ C, C ∈ CornerGluing.edgeComponents (CornerGluing.diagramInterior D) := by
  obtain ⟨x, hx⟩ := interior_nonempty_of_not_ribbon hD h
  exact ⟨_, CornerGluing.mem_edgeComponents.mpr ⟨x, hx, rfl⟩⟩

/-- **`chart_mate_posComp` for a nonribbon outer.** -/
theorem chart_mate_posComp_of_not_ribbon {χ : Chart} {p : ℕ} (hχ : IsProperLegalOfPitch χ p)
    {r : ℕ} {P₁ P₂ : Profile (r + 1)} {v : ℤ × ℤ} (hF : P₁.cells = translate v χ.parent)
    (hS : P₁.schur = P₂.schur) (hD : ¬ IsRibbon χ.D) :
    ∃ (A B : ℕ) (h0 : IsPosComp (profRows P₂, profCols P₂) A B),
      ∃ C ∈ CornerGluing.edgeComponents (CornerGluing.diagramInterior χ.D),
        Associated (compProfile h0).schur (SkewGluing.cellSchur (χ.ω.compose C)) ∧
          B - A = CornerGluing.span C * p + χ.ω.width ∧ p ≤ B - A := by
  obtain ⟨C, hC⟩ := edgeComponents_nonempty_of_not_ribbon hχ.1.1 hD
  obtain ⟨A, B, h0, h1⟩ := chart_mate_posComp hχ hF hS hC
  exact ⟨A, B, h0, C, hC, h1⟩

/-- **`chart_mate_setting` for a nonribbon outer**: every connected Schur mate of the source of a
proper legal chart with a nonribbon outer has a large positive component with a `Setting`. -/
theorem chart_mate_setting_of_not_ribbon {χ : Chart} {p : ℕ} (hχ : IsProperLegalOfPitch χ p)
    {r : ℕ} {P₁ P₂ : Profile (r + 1)} {v : ℤ × ℤ} (hF : P₁.cells = translate v χ.parent)
    (hS : P₁.schur = P₂.schur) (hD : ¬ IsRibbon χ.D) :
    ∃ (A B : ℕ) (h0 : IsPosComp (profRows P₂, profCols P₂) A B),
      p ≤ B - A ∧ ∃ S : Windows.Setting p χ.ω.width (B - A) (compProfile h0).schur P₁ P₂,
        ∃ i, i < S.O₂.r ∧ S.O₂.a (i + 1) = A := by
  obtain ⟨C, hC⟩ := edgeComponents_nonempty_of_not_ribbon hχ.1.1 hD
  exact chart_mate_setting hχ hF hS hC

end SkewRestorationClock.Domino
