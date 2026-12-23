/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Statements.Reductions
import SkewRestorationClock.Statements.FixedMark
import SkewRestorationClock.Statements.Probes

/-!
# Non-vacuity of the headline statements

Formalizes `shields-2026-skew-restoration-clock.tex`, «Introduction» (`sec:intro`,
`thm:pitch`, `thm:fiber`): concrete charts for which the hypotheses of the headline statements
hold, with their numbers checked against `N = M p + w`.

* The chart `figureChart`, the outer domino on the marked inner `chartFigureInner` of the chart
  figure: a proper legal chart of pitch `3`, width `2`, `N_D = 2`, `N_E = 5`, `N_F = 8 = 2 · 3 + 2`
  on a diagram of `10` cells (`figureChart_isProperLegalOfPitch`, `figure_numbers`).
* The conclusion of `thm:pitch` for this chart at the two members `F` and `F*` of its connected
  Schur class, including the two varying labeled residues (`figure_thmPitch_instance`), and a
  second member of the prescribed marked fiber (`figureRot_mem_markedFiber`).
* The hypotheses of `lem:fixed-mark` at the figure chart and its half-turn
  (`figure_fixedMark_hypotheses`).
* A charted pair of `lem:probes` at the figure chart and its half-turn (`figure_chartedPair`).
* A source-minimal chart whose pitch is forced by the span: `(4) = (2) ∘ (2)` with the empty mark
  (`rowFourChart_isSourceMinimal`).

Every check is by kernel evaluation of a decidable statement or by the proved lemmas of
`SkewRestorationClock.Statements.Setting`.

Sorry-free.
-/

namespace SkewRestorationClock

open SkewGluing

/-! ### The chart of the figure -/

/-- The chart `F = D ∘_ω E` of the chart figure: the outer domino on `chartFigureInner`. -/
def figureChart : Chart := ⟨domino, chartFigureInner⟩

/-- The diagram of the figure chart. -/
def figureF : Diagram := figureChart.parent

/-- The chart of the half-turn `F*` of the figure: the half-turned outer on `ω*`. -/
def figureChartRot : Chart := ⟨rotate domino, chartFigureInner.rotate⟩

theorem figureChart_isProperLegal : figureChart.IsProperLegal := by
  unfold Chart.IsProperLegal
  decide +kernel

theorem figureChartRot_isProperLegal : figureChartRot.IsProperLegal := by
  unfold Chart.IsProperLegal
  decide +kernel

theorem figureChart_isProperLegalOfPitch : IsProperLegalOfPitch figureChart 3 :=
  ⟨figureChart_isProperLegal, by decide +kernel⟩

theorem figureChartRot_isProperLegalOfPitch : IsProperLegalOfPitch figureChartRot 3 :=
  ⟨figureChartRot_isProperLegal, by decide +kernel⟩

theorem figureChart_isChartOf : figureChart.IsChartOf figureF := ⟨0, translate_zero.symm⟩

/-- The half-turn chart presents exactly the half-turn of the figure diagram. -/
theorem figureChartRot_parent : figureChartRot.parent = rotate figureF := by
  decide +kernel

theorem figureChartRot_isChartOf : figureChartRot.IsChartOf (rotate figureF) :=
  ⟨0, by rw [translate_zero]; exact figureChartRot_parent.symm⟩

theorem figureF_isConnectedSkew : IsConnectedSkew figureF := by
  decide +kernel

/-- **The numbers of the figure chart**: `N_F = 8 = N_D · p + w` with `N_D = 2`, `p = 3`, `w = 2`,
`N_E = p + w = 5`, on a diagram of `10` cells with `|D| = 2` and `|E| = 6`. -/
theorem figure_numbers :
    span figureF = 8 ∧ span figureChart.D = 2 ∧ figureChart.period = 3 ∧
      figureChart.ω.width = 2 ∧ span figureChart.ω.E = 5 ∧ 8 = 2 * 3 + 2 ∧
      figureF.card = 10 ∧ figureChart.D.card = 2 ∧ figureChart.ω.E.card = 6 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, rfl, ?_, ?_, ?_⟩ <;> decide +kernel

/-- **The conclusion of `thm:pitch` at the figure chart**, for `H = F` and `H = F*`: `H` is a
connected Schur mate of `F` with exactly two varying labeled residues modulo `3`, and the proper
legal chart `H = A ∘_η K` of pitch `3` and width `2` has `N_A = 2 = M`, `N_K = 5 = p + w` and
`2 ≤ |A|, |K| < 10 = n`. -/
theorem figure_thmPitch_instance {H : Diagram} (hH : H = figureF ∨ H = rotate figureF) :
    IsConnectedSkew H ∧ cellSchur H = cellSchur figureF ∧
      (Words.diagramVariesSet H 3).card = 2 ∧
      ∃ χ' : Chart, IsProperLegalOfPitch χ' 3 ∧ χ'.IsChartOf H ∧
        χ'.ω.width = figureChart.ω.width ∧ span χ'.D = span figureChart.D ∧
        span χ'.ω.E = 3 + figureChart.ω.width ∧
        2 ≤ χ'.D.card ∧ χ'.D.card < figureF.card ∧ 2 ≤ χ'.ω.E.card ∧
        χ'.ω.E.card < figureF.card := by
  rcases hH with rfl | rfl
  · refine ⟨figureF_isConnectedSkew, rfl, ?_, figureChart, figureChart_isProperLegalOfPitch,
      figureChart_isChartOf, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel
  · refine ⟨isConnectedSkew_rotate figureF_isConnectedSkew, cellSchur_rotate _, ?_,
      figureChartRot, figureChartRot_isProperLegalOfPitch, figureChartRot_isChartOf,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- The prescribed marked fiber of the figure chart contains `F` and the half-turn `F*`. -/
theorem figureRot_mem_markedFiber :
    rotate figureF ∈ markedFiber figureChart.ω (cellSchur figureChart.D) := by
  refine ⟨rotate domino, ?_, ?_, ?_, Or.inr ⟨0, ?_⟩⟩
  · exact isConnectedSkew_rotate (by decide +kernel)
  · decide +kernel
  · exact cellSchur_rotate _
  · rw [translate_zero]
    exact figureChartRot_parent.symm

theorem figure_mem_markedFiber :
    figureF ∈ markedFiber figureChart.ω (cellSchur figureChart.D) :=
  parent_mem_markedFiber figureChart_isProperLegal

/-- The hypotheses of `lem:fixed-mark` are inhabited by the figure chart and its half-turn: two
proper legal charts of pitch `3` of Schur-equal diagrams, the inner of the second being the
half-turn of the first. -/
theorem figure_fixedMark_hypotheses :
    IsProperLegalOfPitch figureChart 3 ∧ IsProperLegalOfPitch figureChartRot 3 ∧
      figureChart.IsChartOf figureF ∧ figureChartRot.IsChartOf (rotate figureF) ∧
      cellSchur (rotate figureF) = cellSchur figureF ∧
      ∃ t, figureChartRot.ω.E = translate t figureChart.ω.E ∨
        figureChartRot.ω.E = translate t (rotate figureChart.ω.E) :=
  ⟨figureChart_isProperLegalOfPitch, figureChartRot_isProperLegalOfPitch, figureChart_isChartOf,
    figureChartRot_isChartOf, cellSchur_rotate _, 0, Or.inr (by rw [translate_zero]; rfl)⟩

/-- The figure chart and its half-turn form a charted pair at pitch `3` with a settled inner
comparison, and the figure outer is a domino. -/
theorem figure_chartedPair :
    ChartedPair 3 figureChart figureChartRot ∧ InnerSettled figureChart figureChartRot ∧
      IsDominoOuter figureChart.D := by
  refine ⟨⟨figureChart_isProperLegalOfPitch, figureChartRot_isProperLegalOfPitch, ?_⟩,
    ⟨0, Or.inr (by rw [translate_zero]; rfl)⟩, ?_⟩
  · rw [figureChartRot_parent]
    exact cellSchur_rotate _
  · exact ⟨by decide +kernel, by decide +kernel⟩

/-! ### A source-minimal chart -/

/-- The empty mark on the row `(2)`: displacement `(0, 2)`, width `0`, pitch `2`. -/
def rowTwoEmptyInner : MarkedInner where
  E := skewOf [2] []
  W := ∅
  v := (0, 2)
  case := .a

/-- `(4) = (2) ∘ (2)` with the empty mark: the outer domino on the row `(2)`. -/
def rowFourChart : Chart := ⟨domino, rowTwoEmptyInner⟩

/-- The row of four cells. -/
def rowFour : Diagram := skewOf [4] []

theorem rowFourChart_isProperLegal : rowFourChart.IsProperLegal := by
  unfold Chart.IsProperLegal
  decide +kernel

theorem rowFourChart_parent : rowFourChart.parent = rowFour := by
  decide +kernel

theorem rowFourChart_isChartOf : rowFourChart.IsChartOf rowFour :=
  ⟨0, by rw [translate_zero]; exact rowFourChart_parent.symm⟩

theorem rowFourChart_isProperLegalOfPitch : IsProperLegalOfPitch rowFourChart 2 :=
  ⟨rowFourChart_isProperLegal, by decide +kernel⟩

/-- At span `4` a proper chart has pitch `2` (`2 ≤ p ≤ 4 / 2`), so the chart `(2) ∘ (2)` of the row
`(4)` is source-minimal. -/
theorem rowFourChart_isSourceMinimal : rowFourChart.IsSourceMinimal rowFour := by
  refine ⟨rowFourChart_isProperLegal, rowFourChart_isChartOf, fun χ' hχ' hc => ?_⟩
  have hpp := isProperLegalOfPitch_toNat hχ'
  obtain ⟨hN, -, hM, hp2, -⟩ := hpp.span_data hc
  have hspan : span rowFour = 4 := by decide +kernel
  have h2q : 2 * χ'.period.toNat ≤ 4 := by
    calc 2 * χ'.period.toNat ≤ span χ'.D * χ'.period.toNat := Nat.mul_le_mul_right _ hM
      _ ≤ span χ'.D * χ'.period.toNat + χ'.ω.width := Nat.le_add_right _ _
      _ = 4 := by rw [← hN, hspan]
  have hq : χ'.period.toNat = 2 := by omega
  rw [hpp.score_eq hc, hq, hspan]
  exact le_of_eq (by decide +kernel)

end SkewRestorationClock
