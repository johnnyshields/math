/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Cell.FreeStopSpanLocal
import SkewRestorationClock.Cell.FreeStopM5
import SkewRestorationClock.Cell.FreeStopQ5
import SkewRestorationClock.Cell.N17BothChart
import SkewRestorationClock.Windows.BordersWinSpanWindow

/-!
# The first internal head is a stop at the `p = 3, w = 2, M = 5` and `p = 4, w = 1, M = 5` pairs

Formalizes `shields-2026-skew-restoration-clock.tex`, «Admitting a mark on a single copy»
(`prop:admission`, two free first heads, `lem:span-head`): "A spanning pair is a stop by the residue
proof of `lem:span-head`."

At the nonribbon pairs of `FreeStopM5` and `FreeStopQ5` the mate board has a nonzero plain corner at
the first internal window (the window has no inner height one), so the first head spans and
`stopAt_of_chart_corner` gives `StopAt D 1` for the board data of the pair.

* `m5_stopAt_one`: the pair `m5Mate`, `m5Partner` (`p = 3`, `w = 2`, outer of span `5` with
  `H(2) ≠ 1`).
* `q5_stopAt_one`: the pair `q5Mate`, `q5Partner` (`p = 4`, `w = 1`).

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing PowerSeries Matrix SkewRestorationClock.Operators SkewRestorationClock.Ribbon
  SkewRestorationClock.Windows SkewRestorationClock.Words

/-- **The plain corner of the mate board at a window with no inner height one is nonzero.**  The
board is the proper board of the mate transported along `span P_H = span P_F`. -/
theorem mate_corner_of_window {r r' : ℕ} (PF : Profile (r + 1)) (PH : Profile (r' + 1))
    (hm : Prof.span PH = Prof.span PF) {a w : ℕ} (ha : 1 ≤ a) (hw0 : 0 < w)
    (haw : a + w < Prof.span PH) (h1 : heightB PH.cells (a - 1) = 1)
    (h2 : heightB PH.cells (a + w) = 1) (hno : ¬ InnerCut PH a w) :
    Operators.blk (castBoard PH hm) a a (w + 1) 0 (Fin.last w) ≠ 0 :=
  blk_cast_ne_zero PH PF hm (corner_ne_zero_of_noInnerCut PH ha hw0 haw h1 h2 hno)

theorem m5Partner_heights :
    heightB m5Partner.cells 2 = 1 ∧ heightB m5Partner.cells 14 = 1 ∧ heightB m5Partner.cells 5 = 1 ∧
      heightB m5Partner.cells 11 = 1 := by
  decide +kernel

theorem m5Mate_window :
    heightB m5Mate.cells 2 = 1 ∧ heightB m5Mate.cells 5 = 1 ∧ ¬ InnerCut m5Mate 3 2 := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  rintro ⟨r, hr, h⟩
  interval_cases r <;> revert h <;> decide +kernel

/-- The plain corner of the mate board at the first internal window is nonzero. -/
theorem m5Mate_corner (hm : Prof.span m5Mate = Prof.span m5Partner) :
    Operators.blk (castBoard m5Mate hm) (1 * 3) (1 * 3) (2 + 1) 0 (Fin.last 2) ≠ 0 :=
  mate_corner_of_window m5Partner m5Mate hm (by norm_num) (by norm_num)
    (by rw [m5Mate_span]; norm_num) m5Mate_window.1 m5Mate_window.2.1 m5Mate_window.2.2

/-- **The first internal head is a stop, with the initial inclusion, at the `p = 3`, `w = 2`
pair.** -/
theorem m5_stopAt_one :
    ∃ D : EnterBoardData (Prof.span m5Partner) m5ChartP.ω.width 3,
      D.LF = Prof.properPaddedInverse m5Partner ∧ D.LH = castBoard m5Mate m5Mate_span_eq ∧
        StopAt D 1 ∧ ∀ hw00 : 0 + (m5ChartP.ω.width + 1) ≤ Prof.span m5Partner + 1,
          Incl m5ChartP.ω.width 3 hw00 D.hws D.CH D.IH := by
  obtain ⟨D, hLF, hLH⟩ := m5_chart_boardData
  obtain ⟨h1, h2, h3, h4⟩ := m5Partner_heights
  have hw : m5ChartP.ω.width = 2 := m5ChartP_width
  have hs : span m5ChartP.D = 5 := m5ChartP_span
  have e1 : heightB m5Partner.cells m5ChartP.ω.width = 1 := by rw [hw]; exact h1
  have e2 : heightB m5Partner.cells (span m5ChartP.D * 3 - 1) = 1 := by rw [hs]; exact h2
  have e3 : heightB m5Partner.cells (1 * 3 - 1) = 1 := by simpa using h1
  have e4 : heightB m5Partner.cells (1 * 3 + m5ChartP.ω.width) = 1 := by
    rw [hw]; exact h3
  have e5 : heightB m5Partner.cells ((span m5ChartP.D - 1) * 3 + m5ChartP.ω.width) = 1 := by
    rw [hs, hw]; exact h2
  have e6 : heightB m5Partner.cells ((span m5ChartP.D - 1) * 3 - 1) = 1 := by
    rw [hs]; exact h4
  have e7 : 0 < m5ChartP.ω.width := by rw [hw]; norm_num
  have e8 : Operators.blk (castBoard m5Mate m5Mate_span_eq) (1 * 3) (1 * 3)
      (m5ChartP.ω.width + 1) 0 (Fin.last m5ChartP.ω.width) ≠ 0 := by
    rw [hw]; exact m5Mate_corner m5Mate_span_eq
  have e10 : 1 < span m5ChartP.D := by rw [hs]; norm_num
  refine ⟨D, hLF, hLH, ?_, fun hw00 => ?_⟩
  · exact stopAt_of_chart_corner m5ChartP_proper m5Partner_chartOf m5Partner m5Mate 0
      SkewGluing.translate_zero.symm m5Schur.symm m5Mate_span_eq (t := 1) e1 e2 e3 e4 e5 e6
      le_rfl e10 e7 e8 D hLH
  · exact incl_of_chart_corner m5ChartP_proper m5Partner_chartOf m5Partner m5Mate 0
      SkewGluing.translate_zero.symm m5Schur.symm m5Mate_span_eq (t := 1) rfl e1 e2 e3 e4 e5 e6
      e10 e7 e8 D hLH hw00

theorem q5Partner_heights :
    heightB q5Partner.cells 1 = 1 ∧ heightB q5Partner.cells 19 = 1 ∧ heightB q5Partner.cells 3 = 1 ∧
      heightB q5Partner.cells 5 = 1 ∧ heightB q5Partner.cells 17 = 1 ∧
      heightB q5Partner.cells 15 = 1 := by
  decide +kernel

theorem q5Mate_window :
    heightB q5Mate.cells 3 = 1 ∧ heightB q5Mate.cells 5 = 1 ∧ ¬ InnerCut q5Mate 4 1 := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  rintro ⟨r, hr, h⟩
  interval_cases r
  revert h
  decide +kernel

/-- The plain corner of the mate board at the first internal window is nonzero. -/
theorem q5Mate_corner (hm : Prof.span q5Mate = Prof.span q5Partner) :
    Operators.blk (castBoard q5Mate hm) (1 * 4) (1 * 4) (1 + 1) 0 (Fin.last 1) ≠ 0 :=
  mate_corner_of_window q5Partner q5Mate hm (by norm_num) (by norm_num)
    (by rw [q5Mate_span]; norm_num) q5Mate_window.1 q5Mate_window.2.1 q5Mate_window.2.2

/-- **The first internal head is a stop, with the initial inclusion, at the `p = 4`, `w = 1`
pair.** -/
theorem q5_stopAt_one :
    ∃ D : EnterBoardData (Prof.span q5Partner) q5ChartP.ω.width 4,
      D.LF = Prof.properPaddedInverse q5Partner ∧ D.LH = castBoard q5Mate q5Mate_span_eq ∧
        StopAt D 1 ∧ ∀ hw00 : 0 + (q5ChartP.ω.width + 1) ≤ Prof.span q5Partner + 1,
          Incl q5ChartP.ω.width 4 hw00 D.hws D.CH D.IH := by
  obtain ⟨D, hLF, hLH⟩ := q5_chart_boardData
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := q5Partner_heights
  have hw : q5ChartP.ω.width = 1 := q5ChartP_width
  have hs : span q5ChartP.D = 5 := q5ChartP_span
  have e1 : heightB q5Partner.cells q5ChartP.ω.width = 1 := by rw [hw]; exact h1
  have e2 : heightB q5Partner.cells (span q5ChartP.D * 4 - 1) = 1 := by rw [hs]; exact h2
  have e3 : heightB q5Partner.cells (1 * 4 - 1) = 1 := by simpa using h3
  have e4 : heightB q5Partner.cells (1 * 4 + q5ChartP.ω.width) = 1 := by
    rw [hw]; exact h4
  have e5 : heightB q5Partner.cells ((span q5ChartP.D - 1) * 4 + q5ChartP.ω.width) = 1 := by
    rw [hs, hw]; exact h5
  have e6 : heightB q5Partner.cells ((span q5ChartP.D - 1) * 4 - 1) = 1 := by
    rw [hs]; exact h6
  have e7 : 0 < q5ChartP.ω.width := by rw [hw]; norm_num
  have e8 : Operators.blk (castBoard q5Mate q5Mate_span_eq) (1 * 4) (1 * 4)
      (q5ChartP.ω.width + 1) 0 (Fin.last q5ChartP.ω.width) ≠ 0 := by
    rw [hw]; exact q5Mate_corner q5Mate_span_eq
  have e10 : 1 < span q5ChartP.D := by rw [hs]; norm_num
  refine ⟨D, hLF, hLH, ?_, fun hw00 => ?_⟩
  · exact stopAt_of_chart_corner q5ChartP_proper q5Partner_chartOf q5Partner q5Mate 0
      SkewGluing.translate_zero.symm q5Schur.symm q5Mate_span_eq (t := 1) e1 e2 e3 e4 e5 e6
      le_rfl e10 e7 e8 D hLH
  · exact incl_of_chart_corner q5ChartP_proper q5Partner_chartOf q5Partner q5Mate 0
      SkewGluing.translate_zero.symm q5Schur.symm q5Mate_span_eq (t := 1) rfl e1 e2 e3 e4 e5 e6
      e10 e7 e8 D hLH hw00

end SkewRestorationClock.Cell
