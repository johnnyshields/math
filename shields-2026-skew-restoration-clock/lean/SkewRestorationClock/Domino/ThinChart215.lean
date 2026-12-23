/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Strip.WordsGrid
import SkewRestorationClock.Grid.ThinChartExists
import SkewRestorationClock.Grid.ThinInclInstances
import SkewRestorationClock.Domino.NativeOfIncl

/-!
# A zero-corner thin chart with pitch `2` and width `1`

Formalizes `shields-2026-skew-restoration-clock.tex`, «Compensated inputs and the last column»
(`lem:native-pair`) at the smallest chart with a thin head at which both source corners vanish: the
mark `colThree` (the column of three cells, period `2`, width `1`, case `b`) over the nonribbon
outer `outer215 = (4, 3)/(1)` (span `5`, thin heads `1` and `4`), parent span `11`.  `pf215` is the
profile of the parent (ten rows).

`chart215_proper`, `pf215_chartOf`: the chart is proper legal of pitch `2` and `pf215` is its
parent.
`pf215_thinInclAt`, `pf215r_thinInclAt`: the window inclusions at the thin heads, for the source and
for its half-turn as the mate, by `decide`.  `pf215_native`, `pf215r_native`: the rows `i ≥ 1` of
the principal blocks at the windows `2 j` (plain) and `(5 - j) 2` (turned) are those of the initial
block, at `j = 1` and `j = 4` (`windowRowsAgree_of_incl`).

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open SkewGluing SkewRestorationClock.Strip SkewRestorationClock.Words SkewRestorationClock
  SkewRestorationClock.Grid SkewRestorationClock.Operators SkewRestorationClock.Ribbon

def colThree : MarkedInner where
  E := skewOf [1, 1, 1] []
  W := {(2, 0)}
  v := (-2, 0)
  case := .b

abbrev outer215 : Diagram := skewOf [4, 3] [1]

theorem colThree_legal : colThree.IsLegal := by decide
theorem colThree_period : colThree.period = 2 := by decide
theorem colThree_width : colThree.width = 1 := by decide
theorem outer215_connected : IsConnectedSkew outer215 := by decide +kernel
theorem outer215_span : span outer215 = 5 := by decide +kernel

def pf215 : Profile 9 where
  r := ![1, 1, 1, 2, 2, 2, 2, 1, 1, 1]
  g := ![0, 0, 0, 1, 1, 1, 0, 0, 0]
  r_pos := by decide
  g_lt_castSucc := by decide
  g_lt_succ := by decide

theorem pf215_span : Prof.span pf215 = 11 := by decide +kernel

def chart215 : Chart := ⟨outer215, colThree⟩

theorem chart215_proper : IsProperLegalOfPitch chart215 2 :=
  ⟨⟨outer215_connected, by decide +kernel, by decide +kernel, colThree_legal⟩, colThree_period⟩

theorem chart215_width : chart215.ω.width = 1 := colThree_width

theorem chart215_span : span chart215.D = 4 + 1 := outer215_span

theorem pf215_eq : chart215.parent = translate (-6, -10) pf215.cells := by
  unfold chart215 Chart.parent; decide +kernel

theorem pf215_chartOf : chart215.IsChartOf pf215.cells :=
  ⟨(6, 10), by unfold chart215 Chart.parent; decide +kernel⟩

theorem outer215_thin_cases {j : ℕ} (hj1 : 1 ≤ j) (hj : j < 4 + 1) (h : ThinAt outer215 j) :
    j = 1 ∨ j = 4 := by
  unfold ThinAt at h
  have e : ∀ k, k < 5 → heightB outer215 k = highEnd outer215 k - lowEnd outer215 k + 1 :=
    fun k hk => heightB_eq outer215_connected (by rw [outer215_span]; exact hk)
  rw [outer215_span] at h
  obtain ⟨a, b, c, d⟩ := h
  have key : ∀ j, j < 5 → 1 ≤ j →
      (highEnd outer215 (j - 1) - lowEnd outer215 (j - 1) + 1 = 1 ∧
        highEnd outer215 j - lowEnd outer215 j + 1 = 1 ∧
        highEnd outer215 (5 - j) - lowEnd outer215 (5 - j) + 1 = 1 ∧
        highEnd outer215 (5 - j - 1) - lowEnd outer215 (5 - j - 1) + 1 = 1) →
      j = 1 ∨ j = 4 := by decide +kernel
  refine key j (by omega) hj1 ⟨?_, ?_, ?_, ?_⟩
  · rw [← e _ (by omega)]; exact a
  · rw [← e _ (by omega)]; exact b
  · rw [← e _ (by omega)]; exact c
  · rw [← e _ (by omega)]; exact d

theorem pf215_incl_2 (hw0 : 0 + (1 + 1) ≤ Prof.span pf215 + 1)
    (hws : 2 + (1 + 1) ≤ Prof.span pf215 + 1) :
    Incl 1 2 hw0 hws (Finset.univ.image (Prof.properCol pf215))
      (Finset.univ.image (Prof.properRow pf215)) := by
  unfold Incl winSel; decide +kernel +revert

theorem pf215_incl_8 (hw0 : 0 + (1 + 1) ≤ Prof.span pf215 + 1)
    (hws : 8 + (1 + 1) ≤ Prof.span pf215 + 1) :
    Incl 1 8 hw0 hws (Finset.univ.image (Prof.properCol pf215))
      (Finset.univ.image (Prof.properRow pf215)) := by
  unfold Incl winSel; decide +kernel +revert

theorem pf215_inclT_2 (hw0 : 0 + (1 + 1) ≤ Prof.span pf215 + 1)
    (hws : 2 + (1 + 1) ≤ Prof.span pf215 + 1) :
    Incl 1 2 hw0 hws ((Finset.univ.image (Prof.properRow pf215)).map Fin.revPerm.toEmbedding)
      ((Finset.univ.image (Prof.properCol pf215)).map Fin.revPerm.toEmbedding) := by
  unfold Incl winSel; decide +kernel +revert

theorem pf215_inclT_8 (hw0 : 0 + (1 + 1) ≤ Prof.span pf215 + 1)
    (hws : 8 + (1 + 1) ≤ Prof.span pf215 + 1) :
    Incl 1 8 hw0 hws ((Finset.univ.image (Prof.properRow pf215)).map Fin.revPerm.toEmbedding)
      ((Finset.univ.image (Prof.properCol pf215)).map Fin.revPerm.toEmbedding) := by
  unfold Incl winSel; decide +kernel +revert

/-- **`NonribbonThinIncl` at the chart `(colThree, outer215)` with the source as the mate**: the
plain window `2` and the turned window `8` at the thin head `1`, the plain window `8` and the turned
window `2` at the thin head `4`. -/
theorem pf215_thinInclAt : NonribbonThinInclAt chart215 2 pf215 4 := by
  intro hw0 j hj1 hjM hth
  rcases outer215_thin_cases hj1 hjM hth with rfl | rfl
  · exact ⟨fun hws => pf215_incl_2 hw0 hws, fun hws => pf215_inclT_8 hw0 hws⟩
  · exact ⟨fun hws => pf215_incl_8 hw0 hws, fun hws => pf215_inclT_2 hw0 hws⟩

/-- **The thin heads of the chart `(colThree, outer215)` are native for the source itself**: the
rows
`i ≥ 1` of the principal block of `projOp` at the window `j p` of the proper board, and at
`(5 - j) p` of its turn, are those of the initial block, at `j = 1` and `j = 4`. -/
theorem pf215_native {j : ℕ} (hj : j = 1 ∨ j = 4) :
    WindowRowsAgree chart215.ω.width (j * 2) (Prof.properPaddedInverse pf215) ∧
      WindowRowsAgree chart215.ω.width ((4 + 1 - j) * 2)
        (antiT (Prof.properPaddedInverse pf215)) := by
  have hth : ThinAt chart215.D j := by
    rcases hj with rfl | rfl <;> (unfold ThinAt; decide +kernel)
  exact windowRowsAgree_of_thinInclAt chart215_proper pf215_chartOf pf215.isConnectedSkew_cells
    rfl pf215 0 (SkewGluing.translate_zero.symm)
    chart215_span pf215_thinInclAt (by omega) (by omega) hth

/-! ### The half-turn of the source as the mate -/

theorem pf215r_incl_2 (hw0 : 0 + (1 + 1) ≤ Prof.span pf215.rotate + 1)
    (hws : 2 + (1 + 1) ≤ Prof.span pf215.rotate + 1) :
    Incl 1 2 hw0 hws (Finset.univ.image (Prof.properCol pf215.rotate))
      (Finset.univ.image (Prof.properRow pf215.rotate)) := by
  unfold Incl winSel; decide +kernel +revert

theorem pf215r_incl_8 (hw0 : 0 + (1 + 1) ≤ Prof.span pf215.rotate + 1)
    (hws : 8 + (1 + 1) ≤ Prof.span pf215.rotate + 1) :
    Incl 1 8 hw0 hws (Finset.univ.image (Prof.properCol pf215.rotate))
      (Finset.univ.image (Prof.properRow pf215.rotate)) := by
  unfold Incl winSel; decide +kernel +revert

theorem pf215r_inclT_2 (hw0 : 0 + (1 + 1) ≤ Prof.span pf215.rotate + 1)
    (hws : 2 + (1 + 1) ≤ Prof.span pf215.rotate + 1) :
    Incl 1 2 hw0 hws
      ((Finset.univ.image (Prof.properRow pf215.rotate)).map Fin.revPerm.toEmbedding)
      ((Finset.univ.image (Prof.properCol pf215.rotate)).map Fin.revPerm.toEmbedding) := by
  unfold Incl winSel; decide +kernel +revert

theorem pf215r_inclT_8 (hw0 : 0 + (1 + 1) ≤ Prof.span pf215.rotate + 1)
    (hws : 8 + (1 + 1) ≤ Prof.span pf215.rotate + 1) :
    Incl 1 8 hw0 hws
      ((Finset.univ.image (Prof.properRow pf215.rotate)).map Fin.revPerm.toEmbedding)
      ((Finset.univ.image (Prof.properCol pf215.rotate)).map Fin.revPerm.toEmbedding) := by
  unfold Incl winSel; decide +kernel +revert

theorem pf215r_thinInclAt : NonribbonThinInclAt chart215 2 pf215.rotate 4 := by
  intro hw0 j hj1 hjM hth
  rcases outer215_thin_cases hj1 hjM hth with rfl | rfl
  · exact ⟨fun hws => pf215r_incl_2 hw0 hws, fun hws => pf215r_inclT_8 hw0 hws⟩
  · exact ⟨fun hws => pf215r_incl_8 hw0 hws, fun hws => pf215r_inclT_2 hw0 hws⟩

/-- **The thin heads of the chart are native for the half-turn of the source as the mate.** -/
theorem pf215r_native {j : ℕ} (hj : j = 1 ∨ j = 4) :
    WindowRowsAgree chart215.ω.width (j * 2) (Prof.properPaddedInverse pf215.rotate) ∧
      WindowRowsAgree chart215.ω.width ((4 + 1 - j) * 2)
        (antiT (Prof.properPaddedInverse pf215.rotate)) := by
  have hth : ThinAt chart215.D j := by
    rcases hj with rfl | rfl <;> (unfold ThinAt; decide +kernel)
  exact windowRowsAgree_of_thinInclAt chart215_proper pf215_chartOf
    pf215.rotate.isConnectedSkew_cells
    (by rw [cellSchur_cells, cellSchur_cells]; exact Profile.schur_rotate pf215)
    pf215.rotate 0 (SkewGluing.translate_zero.symm) chart215_span pf215r_thinInclAt (by omega)
    (by omega) hth

end SkewRestorationClock.Domino
