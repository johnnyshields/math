/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Statements.Witness
import SkewRestorationClock.Domino.VaryGFinal
import SkewRestorationClock.Domino.CanonicalStrips
import SkewRestorationClock.Operators.ChartVaries

/-!
# Non-vacuity of the setting of `lem:smaller`

Formalizes `shields-2026-skew-restoration-clock.tex`, «Individual entries and the smaller pitch»
(`lem:smaller`): the setting `DominoContext` of `LemSmallerG`, a comparison of two charted
Schur-equal domino parents of span `2p + w` with canonical strips, is inhabited.

* `dominoContext_of_chart`: a proper legal chart of pitch `p` with a domino outer and a parent of
  at least two rows, paired with itself, gives a `DominoContext` (the strips are those of
  `exists_canonicalStrips`).
* `dominoContext_pitch_three`: the chart figure (pitch `3`, width `2`).
* `zigzagChart`: `domino ∘_ω E` with `E` the four-cell zigzag and the empty horizontal mark, a
  proper legal chart of pitch `4`, width `0`, on the eight-cell zigzag ribbon.  The closed words of
  its parent have at most two varying labeled residues modulo `2` and modulo `4` (the necessary
  condition for the conclusion of `LemSmallerG` at `g = 2`).
* `dominoContext_pitch_four`: `DominoContext` at pitch `4`, so that `g = 2` satisfies
  `1 < g < p`, `g ∣ p`.

The two periodicity hypotheses `RowPeriodic g` of the strips are not proved here for these
instances.

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators PowerSeries

/-- **A chart with a domino outer and a parent of at least two rows, paired with itself, is a
`DominoContext`.** -/
theorem dominoContext_of_chart {p : ℕ} {χ : Chart} (hχ : IsProperLegalOfPitch χ p)
    (hD : IsDominoOuter χ.D) (hrows : 2 ≤ numRows χ.parent) :
    ∃ (w r : ℕ) (PF PH : Profile (r + 1)) (S₁ S₂ S₃ S₄ : AnyStrip LambdaField p jtSeries),
      DominoContext p r w PF PH χ χ S₁ S₂ S₃ S₄ := by
  obtain ⟨w, hp2, hw, hNF, -, -, -⟩ := domino_numerics hχ hχ rfl hD hD
  have hch : χ.IsChartOf χ.parent := ⟨0, (translate_zero).symm⟩
  have hFc := hχ.1.isConnectedSkew_parent_of hch
  have hVF := varies_le_two_chart hχ
  have hnF := (cellProfile_spec hFc).1
  rcases hF' : cellProfile χ.parent with ⟨n, PF⟩
  rw [hF'] at hnF
  simp only at hnF
  obtain ⟨r, rfl⟩ : ∃ r, n = r + 1 := ⟨n - 1, by omega⟩
  obtain ⟨S₁, S₂, S₃, S₄, hcan⟩ :=
    exists_canonicalStrips hFc hFc hp2 hw hNF hNF hVF hVF hF' hF'
  have hsp : Prof.span PF = 2 * p + w := by
    have h1 := span_cellProfile hFc
    rw [hF'] at h1
    exact h1.trans hNF
  exact ⟨w, r, PF, PF, S₁, S₂, S₃, S₄, ⟨⟨⟨hχ, hχ, rfl⟩, hD, hD, hF', hF', rfl⟩, hp2, hw,
    ⟨S₃, S₄, hcan, Or.inl ⟨rfl, rfl⟩⟩, hsp, hsp⟩⟩

/-- **The setting of `lem:smaller` at pitch `3`**: the chart figure. -/
theorem dominoContext_pitch_three :
    ∃ (w r : ℕ) (PF PH : Profile (r + 1)) (S₁ S₂ S₃ S₄ : AnyStrip LambdaField 3 jtSeries),
      DominoContext 3 r w PF PH figureChart figureChart S₁ S₂ S₃ S₄ :=
  dominoContext_of_chart figureChart_isProperLegalOfPitch
    ⟨by decide +kernel, by decide +kernel⟩ (by decide +kernel)

/-! ### A composite pitch: the zigzag -/

/-- The four-cell zigzag ribbon: steps up, right, up. -/
def zigzagE : Diagram := {(3, 0), (2, 0), (2, 1), (1, 1)}

/-- The empty horizontal mark on the zigzag: displacement `ne E - sw E + (0, 1)`. -/
def zigzagInner : MarkedInner where
  E := zigzagE
  W := ∅
  v := (-2, 2)
  case := .a

/-- The chart `domino ∘_ω zigzagE`: pitch `4`, width `0`, parent the eight-cell zigzag. -/
def zigzagChart : Chart := ⟨domino, zigzagInner⟩

theorem zigzagChart_isProperLegalOfPitch : IsProperLegalOfPitch zigzagChart 4 :=
  ⟨by unfold Chart.IsProperLegal; decide +kernel, by decide +kernel⟩

theorem zigzagChart_numbers : zigzagChart.parent.card = 8 ∧ span zigzagChart.parent = 8 ∧
    2 ≤ numRows zigzagChart.parent ∧ IsDominoOuter zigzagChart.D := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- The necessary condition for the conclusion of `LemSmallerG` at `g = 2`: at most two labeled
residues of the closed words vary modulo `2`, and modulo `4`. -/
theorem zigzag_varies :
    (diagramVariesSet zigzagChart.parent 2).card ≤ 2 ∧
      (diagramVariesSet zigzagChart.parent 4).card ≤ 2 := by
  refine ⟨?_, ?_⟩ <;> decide +kernel

/-- **The setting of `lem:smaller` at the composite pitch `4`** (so `g = 2` has `1 < g < p`,
`g ∣ p`). -/
theorem dominoContext_pitch_four :
    ∃ (w r : ℕ) (PF PH : Profile (r + 1)) (S₁ S₂ S₃ S₄ : AnyStrip LambdaField 4 jtSeries),
      DominoContext 4 r w PF PH zigzagChart zigzagChart S₁ S₂ S₃ S₄ :=
  dominoContext_of_chart zigzagChart_isProperLegalOfPitch zigzagChart_numbers.2.2.2
    zigzagChart_numbers.2.2.1

end SkewRestorationClock.Domino
