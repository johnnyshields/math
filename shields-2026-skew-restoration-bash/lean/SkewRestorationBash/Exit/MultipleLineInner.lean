/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Statement
import SkewRestorationBash.ElementaryExits

/-!
# The line-mark part of the several-component exit

For a source-minimal chart whose marked inner is a line, the chart on the specified mate comes
from the row and column producers and does not read the interior topology.  Hence the
several-component exit (`rs:many-result`) is unconditional for every line mark, and the
remaining content of the exit is the case of a mark that is not a line.
-/

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction

/-- The line-mark part of the several-component exit is unconditional. -/
theorem multiple_exit_of_lineInner {F H : Diagram} {χ : Chart} (hχ : χ.IsSourceMinimal F)
    (hline : LineInner χ.ω) (hH : IsConnectedSkew H) (hs : cellSchur F = cellSchur H) :
    ∃ ψ : Chart, ψ.IsProperLegal ∧ ψ.IsChartOf H := by
  have hF : χ.IsChartOf F := by
    obtain ⟨u, hu⟩ := hχ.2.1
    exact ⟨u, hu⟩
  obtain ⟨ψ, hp, hc, _⟩ := exists_strict_chart_of_line_inner_mate hχ.1 hF hline hH.1 hs
  exact ⟨ψ, hp, hc⟩

/-- Reduction of the several-component exit to the marks that are not lines. -/
theorem topologyChartExitAt_multipleNoncell_of_not_line {n : ℕ}
    (h : ∀ (F H : Diagram) (χ : Chart), χ.IsSourceMinimal F → ¬ LineInner χ.ω →
      IsConnectedSkew H → cellSchur F = cellSchur H → F.card = n →
      hasInteriorTopology χ.D .multipleNoncell → ∃ ψ : Chart, ψ.IsProperLegal ∧ ψ.IsChartOf H) :
    TopologyChartExitAt n .multipleNoncell := by
  intro F H χ hχ hH hs hn hk
  by_cases hline : LineInner χ.ω
  · exact multiple_exit_of_lineInner hχ hline hH hs
  · exact h F H χ hχ hline hH hs hn hk

end SkewRestorationBash
