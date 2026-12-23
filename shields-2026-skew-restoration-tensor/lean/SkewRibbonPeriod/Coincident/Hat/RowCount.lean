-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Coincident/Hat/RowCount.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Coincident/Hat/RowCount.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Coincident/Hat/RowCount.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Coincident.Hat.Inverse

/-!
# A connected full-span hat is not Schur-equal to its mark

Formalizes `shields-2026-skew-ribbon-period.tex`, appendix "Positive coincident attachment phases"
(`app:coincident`, `lem:hat-dual`), the closing paragraph: "the case-(a) full hat has southwest
cell translated by `-e` and the same northeast cell, so it has one fewer row than `W`.  Row count
is a Schur invariant.  Thus the connected mark prime never equals the full-hat prime."

The row count of a connected skew diagram is `row(sw) - row(ne) + 1`.  The full hat of a case-(a)
mark has its southwest cell one row above that of the mark and the same northeast cell, so it
has exactly one row fewer; the dual mark, whose full hat is the original mark, has one row more.

**Differs from the paper's route.**  The paper reads the row count off the diagrams; here it is
computed from the extreme cells, and the inequality of Schur functions is the contrapositive of
`numRows_eq_of_cellSchur_eq`.

Sorry-free.
-/

namespace SkewRibbonPeriod.Coincident.Hat

open SkewGluing SkewGluing.MarkedInner

variable {ω : MarkedInner} {D : Diagram}

/-- Every row of a connected skew diagram is at least the row of `ne`. -/
theorem ne_row_le (hD : IsConnectedSkew D) {x : ℤ × ℤ} (hx : x ∈ D) : (ne D).1 ≤ x.1 := by
  have hne := ne_mem hD.2.1
  have key : ∀ y ∈ D, content y ≤ content (ne D) := fun y hy => content_le_ne hy
  generalize ne D = n at hne key ⊢
  obtain ⟨rn, cn⟩ := n
  obtain ⟨r, c⟩ := x
  by_contra hlt
  have h1 := key _ hx
  simp only [content] at h1
  have hm := hD.1.mem hx hne (i := rn - 1) (j := cn) (by omega)
    (by omega) (by omega)
    (by omega) (by omega) (by omega)
  have h2 := key _ hm
  simp only [content] at h2
  omega

/-- Every row of a connected skew diagram is at most the row of `sw`. -/
theorem row_le_sw (hD : IsConnectedSkew D) {x : ℤ × ℤ} (hx : x ∈ D) : x.1 ≤ (sw D).1 := by
  have hsw := sw_mem hD.2.1
  have key : ∀ y ∈ D, content (sw D) ≤ content y := fun y hy => content_sw_le hy
  generalize sw D = n at hsw key ⊢
  obtain ⟨rn, cn⟩ := n
  obtain ⟨r, c⟩ := x
  by_contra hlt
  have h1 := key _ hx
  simp only [content] at h1
  have hm := hD.1.mem hsw hx (i := rn + 1) (j := cn) (by omega)
    (by omega) (by omega)
    (by omega) (by omega) (by omega)
  have h2 := key _ hm
  simp only [content] at h2
  omega

/-- The number of rows of a connected skew diagram is `row(sw) - row(ne) + 1`. -/
theorem numRows_eq (hD : IsConnectedSkew D) :
    (numRows D : ℤ) = (sw D).1 - (ne D).1 + 1 := by
  obtain ⟨t0, n, hr⟩ := hD.exists_rows
  have hrs : rowSet D = Finset.Icc t0 (t0 + n) := by
    ext a
    rw [mem_rowSet, hr, Finset.mem_Icc]
  have hcard : numRows D = n + 1 := by
    unfold numRows
    rw [hrs, Int.card_Icc]
    omega
  have hne := ne_mem hD.2.1
  have hsw := sw_mem hD.2.1
  have a1 : (ne D).1 ∈ rowSet D := mem_rowSet.mpr ⟨_, mem_rowCols.mpr hne⟩
  have a2 : (sw D).1 ∈ rowSet D := mem_rowSet.mpr ⟨_, mem_rowCols.mpr hsw⟩
  have b1 : t0 ∈ rowSet D := by rw [hrs]; exact Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
  have b2 : t0 + n ∈ rowSet D := by rw [hrs]; exact Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
  obtain ⟨x1, hx1, hx1r⟩ := Finset.mem_image.mp b1
  obtain ⟨x2, hx2, hx2r⟩ := Finset.mem_image.mp b2
  have := ne_row_le hD hx1
  have := row_le_sw hD hx2
  rw [hrs, Finset.mem_Icc] at a1 a2
  rw [hcard]
  push_cast
  omega

end SkewRibbonPeriod.Coincident.Hat
