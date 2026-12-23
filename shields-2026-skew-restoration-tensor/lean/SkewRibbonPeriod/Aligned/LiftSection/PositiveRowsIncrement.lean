-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Aligned/LiftSection/PositiveRowsIncrement.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Aligned/LiftSection/PositiveRowsIncrement.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Aligned/LiftSection/PositiveRowsIncrement.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Aligned.LiftSection.PositiveDetProper
import SkewRibbonPeriod.Empty.RowCount
import SkewGluing.Aligned.OrdinaryEdge
import SkewGluing.RowInner

/-!
# The number of rows of a row probe is affine in its length

Formalizes `shields-2026-skew-ribbon-period.tex`, "A returned section realizes the whole
polynomial" (`prop:noncell-realization`, `eq:phi`).

For a legal mark `η`, the row probe `Row_j ∘_η E` is connected skew, so its rows form the interval
between its northeast and southwest cells.  The southwest cell is that of `E`, and the northeast
cell is that of the last copy, displaced by `(j - 1) v`.  Hence the number of rows is
`r_j = r_1 - (j - 1) v_0`, and `r_{j+1} - r_j = r_2 - r_1 = -v_0` for every legal mark and every
`j ≥ 1`.

**Differs from the paper's route.** No overlap analysis of translates is needed: the row count of
a connected skew diagram is read off its two extreme cells.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing SkewMarkedFactor

theorem diagHi_rowCells' {k : ℤ} {e : ℤ} (hk : 0 ≤ k) (hk' : k < e) :
    diagHi (rowCells 0 e) k = 0 := by
  apply diagHi_eq_of (l := 0)
  · rw [zero_add]; exact mem_rowCells.mpr ⟨rfl, hk, hk'⟩
  · intro i hi
    have := (mem_rowCells.mp hi).1
    omega

/-- The origin of the cell `(0, b)` of a row of `j` cells is `b v`, in every attachment case. -/
theorem origin_rowCells_zero (η : MarkedInner) {j b : ℤ} (hb0 : 0 ≤ b) (hbj : b < j) :
    η.origin (rowCells 0 j) (0, b) = b • η.v := by
  unfold MarkedInner.origin
  cases η.case <;>
    simp [content, diagLo_rowCells hb0 hbj, diagHi_rowCells' hb0 hbj]

/-- The number of rows of the row probe `Row_j ∘_η E`, `j ≥ 1`. -/
theorem rowComposite_numRows_eq {η : MarkedInner} (hη : η.IsLegal) {j : ℕ} (hj : 1 ≤ j) :
    ((rowComposite η j).image Prod.fst).card =
      ((sw η.E).1 - (ne η.E).1 - ((j : ℤ) - 1) * η.v.1 + 1 : ℤ) := by
  have hj' : (0 : ℤ) < j := by exact_mod_cast hj
  have hV : IsConnectedSkew (rowCells 0 (j : ℤ)) := isConnectedSkew_rowCells hj'
  rw [rowComposite_eq_rowCells]
  have hc := hη.isConnectedSkew_compose hV
  have hn := numRows_eq hc
  have hsw := MarkedInner.sw_compose hη hV
  have hne := MarkedInner.ne_compose hη hV
  rw [sw_rowCells hj', origin_rowCells_zero η (le_refl _) hj'] at hsw
  rw [ne_rowCells hj', origin_rowCells_zero η (by omega) (by omega)] at hne
  have e1 : diagHi (η.compose (rowCells 0 (j : ℤ))) (minContent (η.compose (rowCells 0 (j : ℤ)))) =
      (sw (η.compose (rowCells 0 (j : ℤ)))).1 := by
    unfold sw
    rw [MarkedInner.diagLo_eq_diagHi_minContent hc]
  have e2 : diagLo (η.compose (rowCells 0 (j : ℤ))) (maxContent (η.compose (rowCells 0 (j : ℤ)))) =
      (ne (η.compose (rowCells 0 (j : ℤ)))).1 := rfl
  have h1 := congrArg Prod.fst hsw
  have h2 := congrArg Prod.fst hne
  simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, zero_smul, Prod.fst_zero] at h1 h2
  unfold numRows at hn
  rw [e1, e2, h1, h2] at hn
  unfold rowSet at hn
  linarith

/-- **The constant row increment.**  `r_{j+1} - r_j = -v_0` for every legal mark and `j ≥ 1`. -/
theorem positiveRowIncrement {η : MarkedInner} (hη : η.IsLegal) {j : ℕ} (hj : 1 ≤ j) :
    (((rowComposite η (j + 1)).image Prod.fst).card : ℤ) -
        ((rowComposite η j).image Prod.fst).card = -η.v.1 := by
  rw [rowComposite_numRows_eq hη (by omega : 1 ≤ j + 1), rowComposite_numRows_eq hη hj]
  push_cast
  ring

/-- **Specialization.**  `r_{j+1} - r_j = r_2 - r_1`. -/
theorem positiveRowIncrement_eq_second {η : MarkedInner} (hη : η.IsLegal) {j : ℕ} (hj : 1 ≤ j) :
    (((rowComposite η (j + 1)).image Prod.fst).card : ℤ) -
        ((rowComposite η j).image Prod.fst).card =
      ((rowComposite η 2).image Prod.fst).card - ((rowComposite η 1).image Prod.fst).card := by
  rw [positiveRowIncrement hη hj, positiveRowIncrement hη (le_refl 1)]

end SkewRibbonPeriod
