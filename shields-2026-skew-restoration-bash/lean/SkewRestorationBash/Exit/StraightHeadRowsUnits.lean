/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.StraightHeadWordSums
import SkewRestorationBash.Exit.StraightHeadUnitCount

/-!
# Rows, cells and units of a source

For a connected skew source `D` of span `M`, the number of rows is `1 + r + u`, where `r` counts
the grids carrying the cell pair of bits `(0, 1)` and `u` the grids with both coarse bits one
(`a27geometry:free-grid`, `ρ(D) = r + u + 1`), provided the coarse bits of `D` have the
single-cell pattern `CellBitPattern`.  That the coarse bits of a source whose interior
components are all single cells have this pattern is the geometric input left as a hypothesis.
-/

open Finset

namespace SkewRestorationBash

/-- The coarse bits of `D` as natural numbers. -/
noncomputable def coarseX (D : Finset (ℤ × ℤ)) (j : ℕ) : ℕ := (SkewGluing.Xw D (j : ℤ)).toNat

/-- The second coarse word of `D` as natural numbers. -/
noncomputable def coarseY (D : Finset (ℤ × ℤ)) (j : ℕ) : ℕ := (SkewGluing.Yw D (j : ℤ)).toNat

/-- `ρ(D) = r + u + 1` for a source with the single-cell bit pattern. -/
theorem rows_eq_cells_add_units {D : Finset (ℤ × ℤ)} (hD : CornerGluing.IsConnectedSkew D)
    (hpat : CellBitPattern (CornerGluing.span D - 1) (coarseX D) (coarseY D)) :
    ((D.image Prod.fst).card : ℤ) =
      1 + (((Icc 1 (CornerGluing.span D - 1)).filter
          fun j => coarseX D j = 0 ∧ coarseY D j = 1).card : ℤ) +
        (((Icc 1 (CornerGluing.span D - 1)).filter
          fun j => coarseX D j = 1 ∧ coarseY D j = 1).card : ℤ) := by
  have hS : (SkewGluing.span D : ℤ) = (CornerGluing.span D : ℤ) := rfl
  have hpos : 1 ≤ CornerGluing.span D := by
    have := SkewGluing.span_pos hD
    omega
  have hnn : ∀ j ∈ Icc 1 (CornerGluing.span D - 1), 0 ≤ SkewGluing.Xw D (j : ℤ) := by
    intro j hj
    have hj' := mem_Icc.mp hj
    rcases SkewGluing.Xw_bit hD (k := (j : ℤ)) (by omega) (by omega) with h | h <;> omega
  have hsum : ∑ j ∈ Icc 1 (CornerGluing.span D - 1), coarseX D j =
      ∑ j ∈ range (CornerGluing.span D - 1), (SkewGluing.Xw D ((j : ℤ) + 1)).toNat := by
    have : Icc 1 (CornerGluing.span D - 1) = Ico 1 (CornerGluing.span D - 1 + 1) := by
      ext j; simp [mem_Icc, mem_Ico]
    rw [this, Finset.sum_Ico_eq_sum_range]
    apply Finset.sum_congr (by simp) 
    intro j _
    unfold coarseX
    congr 2
    push_cast
    ring
  have hcast : ((∑ j ∈ range (CornerGluing.span D - 1),
      (SkewGluing.Xw D ((j : ℤ) + 1)).toNat : ℕ) : ℤ) =
      ∑ j ∈ range (CornerGluing.span D - 1), SkewGluing.Xw D ((j : ℤ) + 1) := by
    push_cast
    apply Finset.sum_congr rfl
    intro j hj
    have hj' := mem_range.mp hj
    rcases SkewGluing.Xw_bit hD (k := (j : ℤ) + 1) (by omega) (by omega) with h | h <;>
      rw [h] <;> rfl
  have hrows := sum_Xw_eq_rows_sub_one hD
  have hones := ones_x_eq hpat
  have : (((∑ j ∈ Icc 1 (CornerGluing.span D - 1), coarseX D j : ℕ)) : ℤ) =
      ((D.image Prod.fst).card : ℤ) - 1 := by
    rw [hsum, hcast, hrows]
  rw [hones] at this
  push_cast at this
  omega
