/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Domino.CollectiveMixed
import SkewRestorationClock.Statements.Witness

/-!
# The standing setting of `LemSmaller` and `LemOrderTwo` is inhabited

Formalizes `shields-2026-skew-restoration-clock.tex`, «Collective generation on the pitch cycle»
(`sec:shifts`): the data on which `DominoBase`, `CanonicalStrips` and the statements `LemSmaller`,
`LemOrderTwo` quantify exist for the chart of the chart figure and its half-turn: a domino base of
pitch `3` with profiles of at least two rows, and canonical strips of the two parents.

`figure_dominoBase`.  The remaining premises of `LemOrderTwo` and `LemSmaller` (both colors present,
`q`, a source minimum) are not checked here: the half-turn pair has an empty blue color.

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open SkewGluing SkewRestorationClock.Operators

theorem figure_dominoBase :
    ∃ (r : ℕ) (PF PH : Profile (r + 1)), DominoBase 3 r PF PH figureChart figureChartRot ∧
      ∃ S₁ S₂ S₃ S₄ : AnyStrip LambdaField 3 jtSeries,
        CanonicalStrips figureChart.parent figureChartRot.parent PF PH S₁ S₂ S₃ S₄ := by
  have hF : IsConnectedSkew figureF := figureF_isConnectedSkew
  have hrows : 2 ≤ numRows figureF := by decide +kernel
  have hnum := (cellProfile_spec hF).1
  have hrot := cellProfile_rotate hF
  rcases hc : cellProfile figureF with ⟨n, PF⟩
  rw [hc] at hnum hrot
  obtain ⟨r, rfl⟩ : ∃ r, n = r + 1 := ⟨n - 1, by simp only at hnum; omega⟩
  have hFc : cellProfile figureChart.parent = ⟨r + 1, PF⟩ := hc
  have hHc : cellProfile figureChartRot.parent = ⟨r + 1, PF.rotate⟩ := by
    rw [figureChartRot_parent]; exact hrot
  have hS : PF.schur = PF.rotate.schur := by
    have h1 := cellSchur_of_isConnectedSkew hF
    have h2 := cellSchur_of_isConnectedSkew (isConnectedSkew_rotate hF)
    rw [hc] at h1
    rw [hrot] at h2
    rw [← h1, ← h2, cellSchur_rotate]
  have hb : DominoBase 3 r PF PF.rotate figureChart figureChartRot :=
    ⟨figure_chartedPair.1, figure_chartedPair.2.2, by
      exact ⟨by decide +kernel, by decide +kernel⟩, hFc, hHc, hS⟩
  refine ⟨r, PF, PF.rotate, hb, ?_⟩
  have hF' : span figureChart.parent = 2 * 3 + 2 := by
    have := figure_numbers; exact this.1
  have hH' : span figureChartRot.parent = 2 * 3 + 2 := by
    rw [figureChartRot_parent, span_rotate]; exact hF'
  have hV := (figure_thmPitch_instance (Or.inl rfl)).2.2.1
  have hV' := (figure_thmPitch_instance (Or.inr rfl)).2.2.1
  exact exists_canonicalStrips hF (by rw [figureChartRot_parent]; exact isConnectedSkew_rotate hF)
    (by omega) (by omega) hF' hH' (le_of_eq hV)
    (by rw [figureChartRot_parent]; exact le_of_eq hV') hFc hHc

end SkewRestorationClock.Domino
