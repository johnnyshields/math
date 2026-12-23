/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.StraightHeadNoGapBridge

/-!
# The pure-cell exit from the free-grid words of the marks that are not a straight row or column

Source marks whose overlap is a straight row of case `(a)` or a straight column of case `(b)` are
proved, with or without a gap between the head and the next period.  The pure-cell exit follows
from the head and seam words at free grids for the remaining source marks.
-/

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction

/-- The overlap is a straight row of case `(a)`. -/
def RowCore (μ : MarkedInner) : Prop :=
  μ.case = .a ∧ 1 ≤ μ.width ∧ μ.W.Nonempty ∧ RowWords μ.W μ.width

/-- The overlap is a straight column of case `(b)`. -/
def ColCore (μ : MarkedInner) : Prop :=
  μ.case = .b ∧ 1 ≤ μ.width ∧ μ.W.Nonempty ∧ ColWords μ.W μ.width

/-- A source mark whose overlap is neither a straight row of case `(a)` nor a straight column of
case `(b)`. -/
def OtherMark (μ : MarkedInner) : Prop := ¬ RowCore μ ∧ ¬ ColCore μ

theorem topologyChartExitAt_cells_of_other {n : ℕ} (hJ : JointPackage n)
    (hH : CellsHeadsFreeFor OtherMark n) (hS : CellsSeamsFreeFor OtherMark n) :
    TopologyChartExitAt (n + 1) .cells := by
  intro F H χ hχ hHc hs hn hk
  by_cases hr : RowCore χ.ω
  · by_cases hg : χ.ω.widthZ + 1 < χ.ω.period
    · exact topologyChartExitAtFor_cells_row hJ F H χ hχ hHc hs hn hk
        ⟨hr.1, hr.2.1, hr.2.2.1, hr.2.2.2, hg⟩
    · exact topologyChartExitAtFor_cells_of_free_grids (P := RowMarkNG) hJ
        (cellsHeadsFree_row_nogap hJ) (cellsSeamsFree_row_nogap hJ) F H χ hχ hHc hs hn hk
        ⟨hr.1, hr.2.1, hr.2.2.1, hr.2.2.2, hg⟩
  by_cases hc : ColCore χ.ω
  · by_cases hg : χ.ω.widthZ + 1 < χ.ω.period
    · exact topologyChartExitAtFor_cells_col hJ F H χ hχ hHc hs hn hk
        ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2, hg⟩
    · exact topologyChartExitAtFor_cells_of_free_grids (P := ColMarkNG) hJ
        (cellsHeadsFree_col_nogap hJ) (cellsSeamsFree_col_nogap hJ) F H χ hχ hHc hs hn hk
        ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2, hg⟩
  exact topologyChartExitAtFor_cells_of_free_grids (P := OtherMark) hJ hH hS F H χ hχ hHc hs hn hk
    ⟨hr, hc⟩

/-- The source mark has width zero (the EMPTY mark). -/
def ZeroWidthMark (μ : MarkedInner) : Prop := μ.widthZ = 0

theorem cellsHeadsFree_zeroWidth {n : ℕ} : CellsHeadsFreeFor ZeroWidthMark n := by
  intro F H χ hset hP ω hdata hcen hcar hwpos
  obtain ⟨-, -, hwid, -⟩ := id hdata
  have : ω.widthZ = χ.ω.widthZ := by
    change (ω.width : ℤ) = (χ.ω.width : ℤ)
    rw [hwid]
  have h0 : χ.ω.widthZ = 0 := hP
  omega

theorem cellsSeamsFree_zeroWidth {n : ℕ} : CellsSeamsFreeFor ZeroWidthMark n := by
  intro F H χ hset hP ω hdata hcen hcar hwpos
  obtain ⟨-, -, hwid, -⟩ := id hdata
  have : ω.widthZ = χ.ω.widthZ := by
    change (ω.width : ℤ) = (χ.ω.width : ℤ)
    rw [hwid]
  have h0 : χ.ω.widthZ = 0 := hP
  omega

/-- Source marks whose overlap is a straight row of case `(a)`, a straight column of case `(b)`,
or empty. -/
def StraightMark (μ : MarkedInner) : Prop := RowCore μ ∨ ColCore μ ∨ ZeroWidthMark μ

/-- The pure-cell exit for source marks that are a straight row, a straight column or EMPTY, from
the joint package alone: no word hypothesis remains. -/
theorem topologyChartExitAtFor_cells_straight {n : ℕ} (hJ : JointPackage n) :
    TopologyChartExitAtFor StraightMark (n + 1) .cells := by
  intro F H χ hχ hHc hs hn hk hP
  rcases hP with hr | hc | hz
  · by_cases hg : χ.ω.widthZ + 1 < χ.ω.period
    · exact topologyChartExitAtFor_cells_row hJ F H χ hχ hHc hs hn hk
        ⟨hr.1, hr.2.1, hr.2.2.1, hr.2.2.2, hg⟩
    · exact topologyChartExitAtFor_cells_of_free_grids (P := RowMarkNG) hJ
        (cellsHeadsFree_row_nogap hJ) (cellsSeamsFree_row_nogap hJ) F H χ hχ hHc hs hn hk
        ⟨hr.1, hr.2.1, hr.2.2.1, hr.2.2.2, hg⟩
  · by_cases hg : χ.ω.widthZ + 1 < χ.ω.period
    · exact topologyChartExitAtFor_cells_col hJ F H χ hχ hHc hs hn hk
        ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2, hg⟩
    · exact topologyChartExitAtFor_cells_of_free_grids (P := ColMarkNG) hJ
        (cellsHeadsFree_col_nogap hJ) (cellsSeamsFree_col_nogap hJ) F H χ hχ hHc hs hn hk
        ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2, hg⟩
  · exact topologyChartExitAtFor_cells_of_free_grids (P := ZeroWidthMark) hJ
      cellsHeadsFree_zeroWidth cellsSeamsFree_zeroWidth F H χ hχ hHc hs hn hk hz

end SkewRestorationBash
