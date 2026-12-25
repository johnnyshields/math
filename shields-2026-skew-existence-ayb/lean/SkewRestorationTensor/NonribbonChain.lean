/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-tensor/lean/SkewRestorationTensor/NonribbonChain.lean (cited tensor)
import SkewRestorationClock.Windows.BordersWinClosing
import SkewRestorationClock.Grid.CompSchurDvd
import SkewRestorationClock.Compensation.Comp2ComponentWindows

/-!
# The nonribbon step: one literal common inner

Formalizes the window argument of `sec:transfer` in `shields-2026-skew-restoration-tensor.tex`:
for a proper legal chart source and any connected Schur mate, every large component of the mate
opens on the pitch grid and closes at the overlap phase, the first and last `p`-diagonal windows
of every matched occurrence agree with those of the mate, and the cell components and the inners
of all charts of the noncell components are translates of one literal diagram `K` of span
`p + w`.

`nonribbon_common_inner_of_charts` takes the chart existence for noncell matched components as
the binder `hIH` on the `Setting` of each large prime. Sorry-free.
-/

namespace SkewRestorationTensor

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Windows
  SkewRestorationClock.Operators SkewRestorationClock.Ribbon

/-- **The literal common inner for a chart source and any Schur mate.** The pitch, outer span and
overlap bounds are derived from the proper legal chart. Noncell matched components carry the
binder `hIH` (a chart of pitch `p` and width `w`), the output of the area induction. -/
theorem nonribbon_common_inner_of_charts {r₁ r₂ p : ℕ} {P₁ : Profile (r₁ + 1)}
    {P₂ : Profile (r₂ + 1)} (hS : P₁.schur = P₂.schur) {χ : Chart} (hχ : χ.IsProperLegal)
    (hch : χ.IsChartOf P₁.cells) (hper : χ.period = p)
    (hIH : ∀ (A B : ℕ) (h0 : IsPosComp (profRows P₂, profCols P₂) A B), p ≤ B - A →
      ∀ (S : Setting p χ.ω.width (B - A) (compProfile h0).schur P₁ P₂) (k : ℕ), 1 ≤ k →
      k ≤ S.O₂.r → p + χ.ω.width < span (S.cellOf k) →
      ∃ χ' : Chart, χ'.IsProperLegal ∧ χ'.period = p ∧ χ'.ω.width = χ.ω.width ∧
        χ'.IsChartOf (S.cellOf k)) :
    ∃ K : Diagram, IsConnectedSkew K ∧ span K = p + χ.ω.width ∧
      ∀ (A B : ℕ) (h0 : IsPosComp (profRows P₂, profCols P₂) A B), p ≤ B - A →
        ∃ S : Setting p χ.ω.width (B - A) (compProfile h0).schur P₁ P₂,
          (∀ k ≤ S.O₂.r, OpensOnGridClosesAtPhase p χ.ω.width P₂.cells (S.placedCell k)) ∧
          (∀ k ≤ S.O₂.r, WindowsAgree p (S.cellOf k) P₂.cells) ∧
          ∀ k, 1 ≤ k → k ≤ S.O₂.r →
            (span (S.cellOf k) = p + χ.ω.width → ∃ u, S.cellOf k = translate u K) ∧
            ∀ χ' : Chart, χ'.IsProperLegal → χ'.period = p → χ'.ω.width = χ.ω.width →
              χ'.IsChartOf (S.cellOf k) → ∃ u, χ'.ω.E = translate u K := by
  obtain ⟨hD, hd, he, hω⟩ := hχ
  have hωp : χ.ω.period = (p : ℤ) := by rw [← hper]; rfl
  have hwz : 0 ≤ (χ.ω.width : ℤ) ∧ (χ.ω.width : ℤ) < χ.ω.period := hω.2.2.1
  have heSpan := SkewGluing.two_le_span_of_two_le_card hω.1.1 he
  have hePitch := hω.1.span_eq
  have hp : 2 ≤ p := by omega
  have hw : χ.ω.width < p := by omega
  have hM : 2 ≤ span χ.D := SkewGluing.two_le_span_of_two_le_card hD hd
  exact SkewRestorationClock.Windows.lem_windows_chart_source hS ⟨hD, hd, he, hω⟩ hch hper rfl
    hp hM hw rfl hIH

end SkewRestorationTensor
