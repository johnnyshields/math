/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
-/
import Shields.Combinatorics.Young.LGVTableau
import EdreiClass.LGVTableau
import EdreiClass.LGVInvolution

/-!
# The tableau bijection behind skew Jacobi--Trudi at `m` rows

Formalizes `shields-2026-edrei-spectral-classification.tex`, Appendix B
«Rational endpoint-order combinatorics» (`app:rational-combinatorics`,
`eq:app-skew-Schur`).

`EdreiClass.LGVInvolution` reduces the `m × m` Jacobi--Trudi determinant over the
even alphabet to the non-intersecting families of `m` paths
(`jacobiTrudiDet_eq_sum_nonIntersecting`), for every `m` and with no hypotheses.
`EdreiClass.LGVTableau` identifies those families with the semistandard tableaux
of `λ / μ` at two rows.  This module runs that identification at every `m`.

* **The dictionary.**  Row `i` of `λ / μ` is the word of the path from
  `μ_i + (m-1-i)` to `λ_i + (m-1-i)` — the endpoints `jtSource` and `jtSink`
  prescribe — and the cell `(i, j)` carries the letter that path writes at
  abscissa `j + (m-1-i)`.  `rowPath` traces the path of a row, `skewEntryM` is
  the reading back, and the family is indexed by **source**, matching
  `LGVInvolution`.
* **Non-intersecting is column strictness.**  Consecutive rows are the two-row
  argument verbatim: a pair sharing no lattice point is separated by a full step
  (`lt_of_not_crosses`), and the offsets of rows `i` and `i+1` differ by exactly
  one, so the letters at abscissae `j + (m-1-i)` and `j + (m-1-i-1)` compare
  strictly (`skewEntryM_col_step`).  A general pair of rows chains through the
  rows between them, all of which are skew cells in the same column
  (`skewEntryM_col_strict`).  Conversely a column-strict filling separates its
  rows (`lt_rowPath_succ`, then `lt_rowPath` by the same chaining), because each
  row's counting function is an initial segment of its word.
* **The weight splits by rows.**  `prod_skewCells_rows` writes a product over the
  skew cells as a product over `m` rows of a product over `Ico μ_i λ_i`, and
  `pathWeight_eq_prod_letters` matches each factor with its row's path.  This is
  `prod_skewCells_two_rows` with the two-element case analysis replaced by a
  `biUnion`.
* **The identity.**  `sum_nonIntersecting_eq_skewSchur` runs the two round trips,
  `jacobiTrudiDet_eq_skewSchur` states the `m × m` determinant over the even
  alphabet as `s_{λ/μ}(β)`, and `skewJacobiTrudi_even` is
  `JacobiTrudi.SkewJacobiTrudi` itself at `a = 0`, for every shape and every `m`,
  with no hypothesis carried.  `toeplitzMinor_eq_superSkewSchur_even` is
  `eq:app-skew-Schur` on the appendix's own shapes at no odd variables.

What this does **not** close is the odd alphabet: `SkewJacobiTrudi d b a β α` for
`a > 0` still needs `NonMeetingIsSkewSchurTranspose`, and
`JacobiTrudi.endpoint_order_of_skewJacobiTrudi` runs at `b < a`, so it is not
reached from here.

Sorry-free.

The content of this module now lives in `Shields.Combinatorics.Young.LGVTableau`, shared across the
papers in this repository.  Nothing was dropped in the move and no statement changed; what remains
here is the re-export.
-/

namespace EdreiClass

export Shields (lt_of_mem_skewCells skewCells_eq_biUnion prod_skewCells_rows lt_pathOfWord
  pathOfWord_le rowSource rowSource_val rowPath rowPath_mem lt_rowPath_of_entry
  rowPath_le_of_entry famOfSkew famOfSkew_mem lt_rowPath_succ lt_rowPath
  not_intersects_famOfSkew skewEntryM skewEntryM_of_mem skewEntryM_of_notMem famPath_mem
  skewEntryM_col_step skewEntryM_col_strict skewOfFam skewOfFam_apply famOfSkew_skewOfFam
  skewOfFam_famOfSkew prod_pathWeight_eq_prod_skewCells sum_nonIntersecting_eq_skewSchur
  jacobiTrudiDet_eq_skewSchur skewJacobiTrudi_even jacobiTrudiDet_eq_superSkewSchur_even
  toeplitzMinor_eq_superSkewSchur_even nonCrossingIsSkewSchur_of_two jacobiTrudiDet_three_column)

/-! ## Axiom footprint -/

/-- info: 'Shields.sum_nonIntersecting_eq_skewSchur' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Shields.sum_nonIntersecting_eq_skewSchur

/-- info: 'Shields.jacobiTrudiDet_eq_skewSchur' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Shields.jacobiTrudiDet_eq_skewSchur

/-- info: 'Shields.skewJacobiTrudi_even' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Shields.skewJacobiTrudi_even

/-- info: 'Shields.toeplitzMinor_eq_superSkewSchur_even' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Shields.toeplitzMinor_eq_superSkewSchur_even

/-- info: 'Shields.nonCrossingIsSkewSchur_of_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Shields.nonCrossingIsSkewSchur_of_two

end EdreiClass
