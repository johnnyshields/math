/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
-/
import Shields.Combinatorics.Young.LGVTableauTwo
import EdreiClass.LGV

/-!
# The tableau bijection behind skew Jacobi--Trudi at two rows

Formalizes `shields-2026-edrei-spectral-classification.tex`, Appendix B
«Rational endpoint-order combinatorics» (`app:rational-combinatorics`,
`eq:app-skew-Schur`).

`EdreiClass.LGV` reduces the `2 × 2` Jacobi--Trudi determinant over the even
alphabet to the weight of the *non-crossing* pairs of paths
(`jacobiTrudiDet_two_eq_sum_nonCrossing`) and leaves three independent residues.
This module discharges the first, `NonCrossingIsSkewSchur`: those pairs are the
semistandard tableaux of `λ / μ`.

* **The dictionary.**  Row `u` of `λ / μ` is the word of the path from
  `μ_u + (1 - u)` to `λ_u + (1 - u)`: the cell `(u, j)` carries the letter that
  path writes at abscissa `j + 1 - u`.  `skewEntry` is that reading and
  `pathsOfSkew` its inverse, each row run through `EdreiClass.pathOfWord`.
* **Non-crossing is column strictness.**  A pair sharing no lattice point is
  separated by a full step (`lt_of_not_crosses`), which after the shift is
  `T 0 j < T 1 j`; conversely a column-strict filling forces that separation
  (`lt_pathsOfSkew`), because each row's counting function is an initial
  segment of its word.
* **The identity.**  `nonCrossingIsSkewSchur` runs the two round trips and
  matches the weights row by row, `jacobiTrudiDet_two_eq_skewSchur` states the
  `2 × 2` determinant over the even alphabet as `s_{λ/μ}(β)`, and
  `skewJacobiTrudi_two` is `SkewJacobiTrudi` at two rows and no odd variables
  with no hypothesis carried.
  `jacobiTrudiDet_eq_superSkewSchur_of_le_two` collects that with the one-row
  case: `eq:app-skew-Schur` holds at `a = 0` for every shape inside two rows.
  `jacobiTrudiDet_two_column` evaluates the smallest instance where the crossing
  cancellation fires, `h_1^2 - h_2 h_0 = β_0 β_1`.

The two residues `EdreiClass.LGV` leaves beyond this one are untouched here but
closed elsewhere: the involution past two paths in `LGVInvolution`, and the odd
alphabet in `LGVOdd` with `LGVOddTableau`.  `LGVTableauM` lifts the bijection
below from two rows to every `m`, and with it `SkewJacobiTrudi` holds for the
even alphabet (`LGVTableauM.skewJacobiTrudi_even`).
`JacobiTrudi.endpoint_order_of_skewJacobiTrudi` still carries its hypothesis,
since it asks for `b < a` and so is never satisfied at `a = 0`.

Sorry-free.

The content of this module now lives in `Shields.Combinatorics.Young.LGVTableauTwo`, shared across
the papers in this repository.  Nothing was dropped in the move and no statement changed; what
remains here is the re-export.
-/

namespace EdreiClass

export Shields (mem_skewCells_row_of_mem lt_two_of_mem_skewCells mem_skewCells_row skewRow_mono
  rowWord rowWord_apply rowWord_mono pathsOfSkew pathsOfSkew_fst_mem pathsOfSkew_snd_mem
  lt_pathsOfSkew_fst pathsOfSkew_snd_le lt_pathsOfSkew not_crosses_pathsOfSkew skewEntry
  skewEntry_zero skewEntry_one skewEntry_of_notMem skewEntry_col_strict skewOfPaths
  skewOfPaths_apply pathOfWord_eq_of_entry pathsOfSkew_skewOfPaths skewOfPaths_pathsOfSkew
  prod_skewCells_two_rows prod_skewCells_eq_pathWeight nonCrossingIsSkewSchur
  jacobiTrudiDet_two_eq_skewSchur skewJacobiTrudi_two jacobiTrudiDet_eq_superSkewSchur_of_le_two
  jacobiTrudiDet_two_column)

/-! ## Axiom footprint -/

/-- info: 'Shields.nonCrossingIsSkewSchur' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Shields.nonCrossingIsSkewSchur

/-- info: 'Shields.skewJacobiTrudi_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Shields.skewJacobiTrudi_two

/-- info: 'Shields.jacobiTrudiDet_two_eq_skewSchur' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Shields.jacobiTrudiDet_two_eq_skewSchur

end EdreiClass
