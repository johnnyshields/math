/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
-/
import Shields.Combinatorics.Young.LGVOddTableauTwo
import EdreiClass.SkewJT

/-!
# The tableau bijection for the odd alphabet

Formalizes `shields-2026-edrei-spectral-classification.tex`, Appendix B
«Rational endpoint-order combinatorics» (`app:rational-combinatorics`,
`eq:app-super-branching`, `eq:app-skew-Schur`).

`EdreiClass.LGVOdd` builds the odd path model and leaves one residue,
`NonMeetingIsSkewSchurTranspose`: that the non-meeting pairs of odd paths carry
the weight of the tableaux of the **conjugate** skew shape `λ' / ν'`.  This
module discharges it.  It is the odd counterpart of
`EdreiClass.LGVTableau.nonCrossingIsSkewSchur`, with the geometry swapped:

* **The dictionary is by columns.**  Column `i` of `λ' / ν'` is the word of the
  path of row `i` of `λ / ν`, read at the sources the Jacobi--Trudi shift
  prescribes, `ν_0 + 1` for `i = 0` and `ν_1` for `i = 1`.  The cell `(j, i)` of
  the conjugate shape carries the letter that path writes at abscissa
  `j + 1 - i`.  `eColWord` is that reading and `eSkewEntry` its inverse, each
  column run through `EdreiClass.ePathOfWord`.
* **Point disjointness is the row condition, and it is weak.**  Two odd paths
  sharing no lattice point satisfy `r i < q i` at *every* height
  (`lt_of_not_eMeets`), one step weaker than the even model's
  `r (i+1) < q i`; after the shift that reads `T j 0 ≤ T j 1`, the weak
  increase along a row of `λ' / ν'`.  Conversely a row-weak filling forces that
  separation (`lt_ePathsOfSkew`).
* **Strict increase down a column is the unit step.**  `pathLetter_strictMono`
  makes the letters of an odd path strictly increase, which is `col_strict` on
  the conjugate shape.  This is where the two geometries part company: the even
  word is a row and its transposed statement would be false.

The identity is `nonMeetingIsSkewSchurTranspose`, proved at every `a` and `α`
over any commutative ring with no hypothesis carried.

## What this closes

`SkewJT.sum_nonMeeting_mixed_eq_superSkewSchur_of_odd` carried exactly this
statement as its last hypothesis, so the composition
`sum_nonMeeting_mixed_eq_superSkewSchur_uncond` is **unconditional**: for a pair
of shapes with `λ` inside two rows, the non-intersecting pairs of mixed paths
carry `superSkewSchur lam mu b a β α`, the branching sum of
`eq:app-super-branching`.  Both tableau bijections the splice consumes are now
theorems — the even one in `EdreiClass.LGVTableau`, the odd one here — so
nothing between the mixed path model and the two-row branching identity is
assumed.

`SkewJacobiTrudi` itself is untouched.  What still stands between the branching
identity and it is the cancellation for the *mixed* crossing predicate — the
involution selecting the least intersection height across both geometries at
once — and, at more than two rows, the correspondence between non-intersecting
`m`-families and tableaux.

Sorry-free.
The mathematics here is paper-independent and lives in
`Shields.Combinatorics.Young.LGVOddTableauTwo`; this module re-exports it under the paper's
namespace.
-/

namespace EdreiClass

export Shields (mem_transpose_iff_lt_rowLen mem_skewCells_transpose
  lt_two_of_mem_skewCells_transpose mem_skewCells_transpose_col eSkewCol_strict eColWord
  eColWord_apply eColWord_mono ePathsOfSkew ePathsOfSkew_fst_mem ePathsOfSkew_snd_mem
  lt_ePathsOfSkew_fst ePathsOfSkew_snd_le lt_ePathsOfSkew not_eMeets_ePathsOfSkew eSkewEntry
  eSkewEntry_zero eSkewEntry_one eSkewEntry_of_notMem eSkewEntry_row_weak eSkewEntry_col_strict
  eSkewOfPaths eSkewOfPaths_apply ePathOfWord_congr ePathOfWord_eq_of_entry
  ePathsOfSkew_eSkewOfPaths eSkewOfPaths_ePathsOfSkew prod_skewCells_transpose_two_cols
  prod_skewCells_transpose_eq_pathWeight nonMeetingIsSkewSchurTranspose
  sum_nonMeeting_mixed_eq_superSkewSchur_uncond elemDet_two_column)

/-! ## Axiom footprint -/

/-- info: 'Shields.nonMeetingIsSkewSchurTranspose' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Shields.nonMeetingIsSkewSchurTranspose

/-- info: 'Shields.sum_nonMeeting_mixed_eq_superSkewSchur_uncond' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Shields.sum_nonMeeting_mixed_eq_superSkewSchur_uncond

/-- info: 'Shields.elemDet_two_column' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Shields.elemDet_two_column

end EdreiClass
