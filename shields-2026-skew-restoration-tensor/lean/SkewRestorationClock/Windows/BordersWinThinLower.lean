/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Windows/BordersWinThinLower.lean (spanning ribbon head inclusions (prop:spanning chain))
import SkewRestorationClock.Windows.BordersWinThinSrcIncl
import SkewRestorationClock.Windows.BordersWinEnterSpanning
import SkewRestorationClock.Operators.SpanHeadInclLocal
import SkewRestorationClock.Operators.ConjFromCorner

/-!
# `NonribbonThinLower` at the chart `(rowFive, thinOuter)`

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`lem:span-head`, `lem:enter`).

The composite `thinParentProfile` of `rowFive` over the nonribbon outer `thinOuter` (pitch `4`,
width `1`, outer span `5`) has the thin heads `1` and `4`.  At both, the plain corner is nonzero
(`thinParent_corner_one`, `thinParent_corner_four`), the six heights of the source word that
`lem_span_head_incl_local` takes are `1`, and the source inclusions are those of
`chart_source_incl`.  So the window blocks of both readings differ from the initial one by
`e ⊗ (row 0)` (`thinParent_span_head`), the deviation of `lem:enter` is zero, and
`thinParent_thinLower` is the conclusion of `NonribbonThinLower` at this chart, with the composite
itself as the mate.

Sorry-free.
-/

namespace SkewRestorationClock.Windows

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon SkewRestorationClock.Grid
  SkewRestorationClock.Words Matrix PowerSeries

/-- **The two conclusions of `lem:span-head` at a head of the thin composite, from its heights.** -/
theorem thinParent_span_head_of_heights {t : ℕ} (ht1 : 1 ≤ t) (ht5 : t < 5)
    (hcorner : blk (Prof.properPaddedInverse thinParentProfile) (t * 4) (t * 4) (1 + 1) 0
      (Fin.last 1) ≠ 0)
    (hC : heightB thinParentProfile.cells (t * 4 - 1) = 1)
    (hD : heightB thinParentProfile.cells (t * 4 + 1) = 1)
    (hE : heightB thinParentProfile.cells ((5 - t) * 4 + 1) = 1)
    (hF : heightB thinParentProfile.cells ((5 - t) * 4 - 1) = 1) :
    blk (projOp (Prof.span thinParentProfile) (Prof.properPaddedInverse thinParentProfile)
        jtSeries) (t * 4) (t * 4) (1 + 1) -
      blk (projOp (Prof.span thinParentProfile) (Prof.properPaddedInverse thinParentProfile)
        jtSeries) 0 0 (1 + 1) =
      Matrix.vecMulVec (coeffVec 1 (1 : LambdaField⟦X⟧))
        (blk (projOp (Prof.span thinParentProfile) (Prof.properPaddedInverse thinParentProfile)
          jtSeries) (t * 4) (t * 4) (1 + 1) 0) ∧
    blk (projOp (Prof.span thinParentProfile)
        (antiT (Prof.properPaddedInverse thinParentProfile)) jtSeries) (t * 4) (t * 4) (1 + 1) -
      blk (projOp (Prof.span thinParentProfile)
        (antiT (Prof.properPaddedInverse thinParentProfile)) jtSeries) 0 0 (1 + 1) =
      Matrix.vecMulVec (coeffVec 1 (1 : LambdaField⟦X⟧))
        (blk (projOp (Prof.span thinParentProfile)
          (antiT (Prof.properPaddedInverse thinParentProfile)) jtSeries) (t * 4) (t * 4)
          (1 + 1) 0) := by
  have hsp := thinParent_span
  have hw : t * 4 + (1 + 1) ≤ Prof.span thinParentProfile + 1 := by omega
  have hconj := conj_of_corner thinParentProfile thinParentProfile rfl rfl (a := t * 4) (w := 1)
    (by norm_num) hw hcorner
  obtain ⟨CH, IH, -, -, -, e1, e2⟩ :=
    lem_span_head_incl_local thinParentProfile thinParentProfile rfl (M := 5) (p := 4) (w := 1)
      (t := t) (by norm_num) (by omega) thinComp_height_one
      (show heightB thinParentProfile.cells (5 * 4 - 1) = 1 from thinComp_height_nineteen)
      hC hD hE hF ht1 ht5 rfl (by norm_num) hw hconj.1 hconj.2 hcorner
      (thinParent_hsrcIncl (j := t) ht1 ht5 hw)
  exact ⟨e1, e2⟩

/-- **The two conclusions of `lem:span-head` at the heads `1` and `4`.** -/
theorem thinParent_span_head {t : ℕ} (ht : t = 1 ∨ t = 4) :
    blk (projOp (Prof.span thinParentProfile) (Prof.properPaddedInverse thinParentProfile)
        jtSeries) (t * 4) (t * 4) (1 + 1) -
      blk (projOp (Prof.span thinParentProfile) (Prof.properPaddedInverse thinParentProfile)
        jtSeries) 0 0 (1 + 1) =
      Matrix.vecMulVec (coeffVec 1 (1 : LambdaField⟦X⟧))
        (blk (projOp (Prof.span thinParentProfile) (Prof.properPaddedInverse thinParentProfile)
          jtSeries) (t * 4) (t * 4) (1 + 1) 0) ∧
    blk (projOp (Prof.span thinParentProfile)
        (antiT (Prof.properPaddedInverse thinParentProfile)) jtSeries) (t * 4) (t * 4) (1 + 1) -
      blk (projOp (Prof.span thinParentProfile)
        (antiT (Prof.properPaddedInverse thinParentProfile)) jtSeries) 0 0 (1 + 1) =
      Matrix.vecMulVec (coeffVec 1 (1 : LambdaField⟦X⟧))
        (blk (projOp (Prof.span thinParentProfile)
          (antiT (Prof.properPaddedInverse thinParentProfile)) jtSeries) (t * 4) (t * 4)
          (1 + 1) 0) := by
  rcases ht with rfl | rfl
  · exact thinParent_span_head_of_heights (by norm_num) (by norm_num) thinParent_corner_one
      thinComp_height_three thinComp_height_five thinComp_height_seventeen thinComp_height_fifteen
  · exact thinParent_span_head_of_heights (by norm_num) (by norm_num) thinParent_corner_four
      thinComp_height_fifteen thinComp_height_seventeen thinComp_height_five thinComp_height_three

/-- **`NonribbonThinLower` at the chart `(rowFive, thinOuter)`**, the composite as the mate: the
conclusion for the thin heads `j = 1` and `j = 4` (pitch `4`, `M' = 4`, width `1`). -/
theorem thinParent_thinLower {j : ℕ} (hj : j = 1 ∨ j = 4) :
    Ribbon.EnterDeviationLower (m := Prof.span thinParentProfile)
        (w := (Chart.mk thinOuter rowFive).ω.width) (s := j * 4)
        (Prof.properPaddedInverse thinParentProfile) ∧
      Ribbon.EnterDeviationLower (m := Prof.span thinParentProfile)
        (w := (Chart.mk thinOuter rowFive).ω.width) (s := (4 + 1 - j) * 4)
        (antiT (Prof.properPaddedInverse thinParentProfile)) :=
  ⟨Ribbon.enterDeviationLower_of_spanning (thinParent_span_head hj).1,
    Ribbon.enterDeviationLower_of_spanning
      (thinParent_span_head (t := 4 + 1 - j) (by omega)).2⟩

end SkewRestorationClock.Windows
