/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.StraightHeadBridgeExit

/-!
# The pure-cell exit from the free-grid words of the remaining source marks

The source marks split into a straight row, a straight column, and the rest; the rest splits into
marks with no gap between the head and the next period and marks with a gap.  Straight rows and
columns with a gap are proved.  What remains is stated as the head and seam words at free grids
for the two remaining classes.
-/

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction

/-- No gap between the head and the next period: the head fills the whole period. -/
def NoGapMark (μ : MarkedInner) : Prop := ¬ (μ.widthZ + 1 < μ.period)

/-- A gap, and the overlap is neither a straight row nor a straight column. -/
def OtherGapMark (μ : MarkedInner) : Prop :=
  μ.widthZ + 1 < μ.period ∧ ¬ RowMark μ ∧ ¬ ColMark μ

theorem cellsHeadsFreeFor_union {P Q : MarkedInner → Prop} {n : ℕ}
    (hP : CellsHeadsFreeFor P n) (hQ : CellsHeadsFreeFor Q n) :
    CellsHeadsFreeFor (fun μ => P μ ∨ Q μ) n := by
  intro F H χ hset hPQ
  rcases hPQ with h | h
  · exact hP F H χ hset h
  · exact hQ F H χ hset h

theorem cellsSeamsFreeFor_union {P Q : MarkedInner → Prop} {n : ℕ}
    (hP : CellsSeamsFreeFor P n) (hQ : CellsSeamsFreeFor Q n) :
    CellsSeamsFreeFor (fun μ => P μ ∨ Q μ) n := by
  intro F H χ hset hPQ
  rcases hPQ with h | h
  · exact hP F H χ hset h
  · exact hQ F H χ hset h

/-- The pure-cell exit, from the free-grid head and seam words of the two classes of source marks
not covered by a straight row or column with a gap. -/
theorem topologyChartExitAt_cells_of_remaining {n : ℕ} (hJ : JointPackage n)
    (hHN : CellsHeadsFreeFor NoGapMark n) (hSN : CellsSeamsFreeFor NoGapMark n)
    (hHO : CellsHeadsFreeFor OtherGapMark n) (hSO : CellsSeamsFreeFor OtherGapMark n) :
    TopologyChartExitAt (n + 1) .cells := by
  intro F H χ hχ hH hs hn hk
  by_cases hr : RowMark χ.ω
  · exact topologyChartExitAtFor_cells_row hJ F H χ hχ hH hs hn hk hr
  by_cases hc : ColMark χ.ω
  · exact topologyChartExitAtFor_cells_col hJ F H χ hχ hH hs hn hk hc
  have hU := topologyChartExitAtFor_cells_of_free_grids
    (P := fun μ => NoGapMark μ ∨ OtherGapMark μ) hJ (cellsHeadsFreeFor_union hHN hHO)
    (cellsSeamsFreeFor_union hSN hSO)
  refine hU F H χ hχ hH hs hn hk ?_
  by_cases hg : χ.ω.widthZ + 1 < χ.ω.period
  · exact Or.inr ⟨hg, hr, hc⟩
  · exact Or.inl hg

end SkewRestorationBash
