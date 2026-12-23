/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Domino.SpanHeadEither
import SkewRestorationClock.Domino.ThinChart215
import SkewRestorationClock.Domino.ThinBranchA
import SkewRestorationClock.Windows.BordersWinCornerFlags

/-!
# `lem:span-head` at a head with exactly one nonzero corner

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `lem:span-head`).

The chart `(colThree, stair321)`: the column of three cells (period `2`, width `1`, case `b`) over
the nonribbon outer `(3, 2, 1)` (span `5`, thin heads `1` and `4`), parent span `11`, profile
`pf216` (nine rows).  At the thin head `1` (window `2`) the plain corner of the proper board of the
parent is nonzero and the turned corner vanishes (`oneCorner_head_one`); at the thin head `4`
(window `8`) the plain corner vanishes and the turned corner is nonzero (`oneCorner_head_four`).

`oneCorner_span_head_one`, `oneCorner_span_head_four`: `lem_span_head_either` applied at these heads
with the parent as the mate.  The head `1` exercises the plus reading, the head `4` the minus
reading, and at each the other corner is zero.

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open SkewGluing SkewRestorationClock SkewRestorationClock.Strip SkewRestorationClock.Words
  SkewRestorationClock.Operators SkewRestorationClock.Ribbon SkewRestorationClock.Windows
  SkewRestorationClock.Grid Matrix PowerSeries

abbrev stair321 : Diagram := skewOf [3, 2, 1] []

theorem stair321_connected : IsConnectedSkew stair321 := by decide +kernel
theorem stair321_span : span stair321 = 5 := by decide +kernel

def pf216 : Profile 8 where
  r := ![1, 1, 1, 2, 2, 2, 3, 2, 1]
  g := ![0, 0, 0, 1, 1, 1, 1, 0]
  r_pos := by decide
  g_lt_castSucc := by decide
  g_lt_succ := by decide

def chart216 : Chart := ⟨stair321, colThree⟩

theorem chart216_proper : IsProperLegalOfPitch chart216 2 :=
  ⟨⟨stair321_connected, by decide +kernel, by decide +kernel, colThree_legal⟩, colThree_period⟩

theorem chart216_width : chart216.ω.width = 1 := colThree_width
theorem chart216_span : span chart216.D = 4 + 1 := stair321_span
theorem pf216_span : Prof.span pf216 = 11 := by decide +kernel

theorem pf216_chartOf : chart216.IsChartOf pf216.cells :=
  ⟨(4, 10), by unfold chart216 Chart.parent; decide +kernel⟩

theorem pf216_height_one : heightB pf216.cells 1 = 1 := by decide +kernel
theorem pf216_height_three : heightB pf216.cells 3 = 1 := by decide +kernel
theorem pf216_height_seven : heightB pf216.cells 7 = 1 := by decide +kernel
theorem pf216_height_eight : heightB pf216.cells 8 = 1 := by decide +kernel
theorem pf216_height_nine : heightB pf216.cells 9 = 1 := by decide +kernel

theorem pf216_cols : profCols pf216 = {1, 2, 4, 5, 6, 8, 9, 10} := by decide +kernel
theorem pf216_rows : profRows pf216 = {1, 3, 5, 6, 7, 8, 9, 10} := by decide +kernel

/-- The cuts at the windows `2` and `8`. -/
theorem pf216_cuts :
    (IsCut (Prof.properPaddedInverse pf216) 2 ∧
      IsCut (Prof.properPaddedInverse pf216) (2 + (1 + 1))) ∧
    (IsCut (Prof.properPaddedInverse pf216) 8 ∧
      IsCut (Prof.properPaddedInverse pf216) (8 + (1 + 1))) ∧
    IsCut (Prof.properPaddedInverse pf216) (8 + 1) := by
  have hsp := pf216_span
  obtain ⟨-, ⟨c2, c4, -, -⟩, -⟩ :=
    head_cuts_of_local_heights pf216 pf216 rfl (M := 5) (p := 2) (w := 1) (by norm_num)
      (by rw [hsp]) (i := 1) (by norm_num) (fun _ => pf216_height_one) pf216_height_three
      (fun _ => pf216_height_nine) pf216_height_seven
  obtain ⟨-, ⟨c8, c10, -, -⟩, -⟩ :=
    head_cuts_of_local_heights pf216 pf216 rfl (M := 5) (p := 2) (w := 1) (by norm_num)
      (by rw [hsp]) (i := 4) (by norm_num) (fun _ => pf216_height_seven) pf216_height_nine
      (fun _ => pf216_height_three) pf216_height_one
  have c9 : IsCut (Prof.properPaddedInverse pf216) (8 + 1) :=
    isCut_properPadded_generic pf216 (by norm_num) (by rw [hsp]; norm_num) pf216_height_eight
  exact ⟨⟨c2, by simpa using c4⟩, ⟨c8, by simpa using c10⟩, c9⟩

theorem pf216_corner_two :
    blk (Prof.properPaddedInverse pf216) 2 2 (1 + 1) 0 (Fin.last 1) ≠ 0 := by
  refine corner_ne_zero_of_flags pf216 (by rw [pf216_span]; norm_num)
    pf216_cuts.1.1 pf216_cuts.1.2 ?_ ?_ ?_ ?_
  · rw [pf216_cols]; decide
  · intro k h1 h2
    obtain rfl : k = 1 := by omega
    rw [pf216_cols]; decide
  · rw [pf216_rows]; decide
  · intro k h1
    obtain rfl : k = 0 := by omega
    rw [pf216_rows]; decide

theorem pf216_corner_eight :
    blk (Prof.properPaddedInverse pf216) 8 8 (1 + 1) 0 (Fin.last 1) = 0 :=
  corner_zero_of_cut (by norm_num) (by rw [pf216_span]; norm_num) pf216_cuts.2.2

/-- The turned corner at the window `m + 1 - a - (w + 1)` is the plain corner at `a`. -/
theorem pf216_turned_corner_eight :
    blk (antiT (Prof.properPaddedInverse pf216)) 8 8 (1 + 1) 0 (Fin.last 1) ≠ 0 := by
  rw [corner_blk_antiT (a := 2) (by rw [pf216_span]) ]
  exact pf216_corner_two

theorem pf216_turned_corner_two :
    blk (antiT (Prof.properPaddedInverse pf216)) 2 2 (1 + 1) 0 (Fin.last 1) = 0 := by
  rw [corner_blk_antiT (a := 8) (by rw [pf216_span])]
  exact pf216_corner_eight

/-- **Exactly one corner is nonzero at each thin head of the chart `(colThree, stair321)`.** -/
theorem oneCorner_head_one :
    blk (Prof.properPaddedInverse pf216) 2 2 (1 + 1) 0 (Fin.last 1) ≠ 0 ∧
      blk (antiT (Prof.properPaddedInverse pf216)) 2 2 (1 + 1) 0 (Fin.last 1) = 0 :=
  ⟨pf216_corner_two, pf216_turned_corner_two⟩

theorem oneCorner_head_four :
    blk (Prof.properPaddedInverse pf216) 8 8 (1 + 1) 0 (Fin.last 1) = 0 ∧
      blk (antiT (Prof.properPaddedInverse pf216)) 8 8 (1 + 1) 0 (Fin.last 1) ≠ 0 :=
  ⟨pf216_corner_eight, pf216_turned_corner_eight⟩

theorem pf216_hw0 : 0 + (1 + 1) ≤ Prof.span pf216 + 1 := by rw [pf216_span]; norm_num

/-- **`lem:span-head` at the head `1` (plus reading spans, the turned corner is zero).**  The parent
as the mate: the window inclusion in both readings and `Y = 0` in both readings. -/
theorem oneCorner_span_head_one :
    ∃ CH IH : Finset (Fin (Prof.span pf216 + 1)),
      IsPaddedInverse (mulMat (Prof.span pf216) jtSeries) (Prof.properPaddedInverse pf216) CH IH ∧
      Incl 1 (1 * 2) pf216_hw0 (by rw [pf216_span]; norm_num) CH IH ∧
      Incl 1 (1 * 2) pf216_hw0 (by rw [pf216_span]; norm_num) (IH.map Fin.revPerm.toEmbedding)
        (CH.map Fin.revPerm.toEmbedding) ∧
      (blk (projOp (Prof.span pf216) (Prof.properPaddedInverse pf216) jtSeries) (1 * 2) (1 * 2)
          (1 + 1) -
        blk (projOp (Prof.span pf216) (Prof.properPaddedInverse pf216) jtSeries) 0 0 (1 + 1) =
        Matrix.vecMulVec (coeffVec 1 (1 : LambdaField⟦X⟧))
          (blk (projOp (Prof.span pf216) (Prof.properPaddedInverse pf216) jtSeries) (1 * 2)
            (1 * 2) (1 + 1) 0)) ∧
      (blk (projOp (Prof.span pf216) (antiT (Prof.properPaddedInverse pf216)) jtSeries) (1 * 2)
          (1 * 2) (1 + 1) -
        blk (projOp (Prof.span pf216) (antiT (Prof.properPaddedInverse pf216)) jtSeries) 0 0
          (1 + 1) =
        Matrix.vecMulVec (coeffVec 1 (1 : LambdaField⟦X⟧))
          (blk (projOp (Prof.span pf216) (antiT (Prof.properPaddedInverse pf216)) jtSeries)
            (1 * 2) (1 * 2) (1 + 1) 0)) :=
  lem_span_head_either pf216 pf216 rfl (M := 5) (p := 2) (w := 1) (t := 1) (by norm_num)
    (by rw [pf216_span]) pf216_height_one pf216_height_nine pf216_height_one pf216_height_three
    pf216_height_nine pf216_height_seven (by norm_num) (by norm_num) rfl (by norm_num)
    (by rw [pf216_span]; norm_num) (Or.inl pf216_corner_two)
    (chart_hsrcIncl chart216_proper pf216_chartOf pf216 0 translate_zero.symm (t := 1)
      (by norm_num) (by rw [chart216_span]; norm_num) (by rw [pf216_span, chart216_span]; rfl)
      (by rw [pf216_span, chart216_width]; norm_num))

/-- **`lem:span-head` at the head `4` (only the minus reading spans, the plain corner is zero).** -/
theorem oneCorner_span_head_four :
    ∃ CH IH : Finset (Fin (Prof.span pf216 + 1)),
      IsPaddedInverse (mulMat (Prof.span pf216) jtSeries) (Prof.properPaddedInverse pf216) CH IH ∧
      Incl 1 (4 * 2) pf216_hw0 (by rw [pf216_span]; norm_num) CH IH ∧
      Incl 1 (4 * 2) pf216_hw0 (by rw [pf216_span]; norm_num) (IH.map Fin.revPerm.toEmbedding)
        (CH.map Fin.revPerm.toEmbedding) ∧
      (blk (projOp (Prof.span pf216) (Prof.properPaddedInverse pf216) jtSeries) (4 * 2) (4 * 2)
          (1 + 1) -
        blk (projOp (Prof.span pf216) (Prof.properPaddedInverse pf216) jtSeries) 0 0 (1 + 1) =
        Matrix.vecMulVec (coeffVec 1 (1 : LambdaField⟦X⟧))
          (blk (projOp (Prof.span pf216) (Prof.properPaddedInverse pf216) jtSeries) (4 * 2)
            (4 * 2) (1 + 1) 0)) ∧
      (blk (projOp (Prof.span pf216) (antiT (Prof.properPaddedInverse pf216)) jtSeries) (4 * 2)
          (4 * 2) (1 + 1) -
        blk (projOp (Prof.span pf216) (antiT (Prof.properPaddedInverse pf216)) jtSeries) 0 0
          (1 + 1) =
        Matrix.vecMulVec (coeffVec 1 (1 : LambdaField⟦X⟧))
          (blk (projOp (Prof.span pf216) (antiT (Prof.properPaddedInverse pf216)) jtSeries)
            (4 * 2) (4 * 2) (1 + 1) 0)) :=
  lem_span_head_either pf216 pf216 rfl (M := 5) (p := 2) (w := 1) (t := 4) (by norm_num)
    (by rw [pf216_span]) pf216_height_one pf216_height_nine pf216_height_seven pf216_height_nine
    pf216_height_three pf216_height_one (by norm_num) (by norm_num) rfl (by norm_num)
    (by rw [pf216_span]; norm_num) (Or.inr pf216_turned_corner_eight)
    (chart_hsrcIncl chart216_proper pf216_chartOf pf216 0 translate_zero.symm (t := 4)
      (by norm_num) (by rw [chart216_span]; norm_num) (by rw [pf216_span, chart216_span]; rfl)
      (by rw [pf216_span, chart216_width]; norm_num))

end SkewRestorationClock.Domino
