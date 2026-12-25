/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-tensor/lean/SkewRestorationTensor/DominoChartStrips.lean (cited tensor)
import SkewRestorationClock.Domino.CanonicalStrips
import SkewRestorationTensor.ChartWordBounds

/-!
# Neutral strip data of supplied charts

Constructs the four actual strip witnesses for `sec:domino` from a pair of supplied charts.
The matching span and both variation bounds are derived from Schur equality and the chart words.
-/

namespace SkewRestorationTensor

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Words
open SkewRestorationClock.Domino

/-- Same-pitch supplied charts at a two-diagonal outer span give both canonical strips and their
turns, including the selected last-head data. No two-slot assumption is needed on either parent. -/
theorem canonical_strips_of_chart_pair {r p : ℕ} {F H : Diagram} {χ ψ : Chart}
    (hF : IsConnectedSkew F) (hH : IsConnectedSkew H) (hSchur : cellSchur F = cellSchur H)
    (hχ : χ.IsProperLegal) (hψ : ψ.IsProperLegal) (hFχ : χ.IsChartOf F) (hHψ : ψ.IsChartOf H)
    (hpF : χ.period = p) (hpH : ψ.period = p) (hspan : span χ.D = 2)
    {PF PH : Profile (r + 1)} (hPF : cellProfile F = ⟨r + 1, PF⟩)
    (hPH : cellProfile H = ⟨r + 1, PH⟩) :
    ∃ S S' T T' : AnyStrip LambdaField p jtSeries, CanonicalStrips F H PF PH S S' T T' := by
  obtain ⟨_, hp, _, hw, _, _, _, _⟩ := chart_numerics hpF.symm hχ
  have hNF : span F = 2 * p + χ.ω.width := by
    simpa only [hspan] using (chart_numerics_of_isChartOf hpF.symm hχ hFχ).1
  have hNH := (span_eq_of_cellSchur_eq hH hF hSchur.symm).trans hNF
  exact exists_canonicalStrips hF hH hp hw hNF hNH
    (chart_at_most_two_slots hF hχ hFχ hpF) (chart_at_most_two_slots hH hψ hHψ hpH) hPF hPH

end SkewRestorationTensor
