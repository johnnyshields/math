/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Probes/Line.lean (spanning ribbon head inclusions (prop:spanning chain))
import SkewRestorationClock.Probes.Cases
import SkewGluing.Lines.Mates
import SkewGluing.EqualPeriods

/-!
# `lem:probes`, a line inner on the source

Formalizes `shields-2026-skew-restoration-clock.tex`, «Smaller comparisons with both charts
given» (`sec:probes`, `lem:probes`): "A line inner on the source gives the conclusion by line
transport and the two extreme windows at the given pitch."

Line transport gives the mate a proper chart with the same marked inner and pitch.  The two
charts of the mate at one pitch have inners that are translates of each other, since the two
extreme windows determine the inner.
-/

namespace SkewRestorationClock

open SkewGluing

/-- **`lem:probes`, line inner on the source.** -/
theorem lemProbesLine : LemProbesLine := by
  intro p χ χ' hpair hline
  obtain ⟨hχ, hχ', hsch⟩ := hpair
  have hH : IsConnectedSkew χ'.parent :=
    MarkedInner.IsLegal.isConnectedSkew_compose hχ'.1.2.2.2 hχ'.1.1
  obtain ⟨ξ, hξ, hξω, -, hξc⟩ := Chart.IsProperLegal.exists_chart_of_line hχ.1 hline hH.1 hsch
  have hch' : χ'.IsChartOf χ'.parent := ⟨0, translate_zero.symm⟩
  have hq : ξ.period = χ'.period := by
    have h1 : ξ.period = χ.period := by
      change ξ.ω.period = χ.ω.period
      rw [hξω]
    rw [h1, hχ.2, hχ'.2]
  obtain ⟨δ, hδ, -⟩ := Chart.IsProperLegal.equal_periods_cases hξ hχ'.1 hξc hch' hq
  rw [hξω] at hδ
  exact ⟨δ, Or.inl hδ⟩

end SkewRestorationClock
