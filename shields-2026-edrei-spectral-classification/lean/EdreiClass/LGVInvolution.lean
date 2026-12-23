/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
-/
import Shields.Combinatorics.Young.LGVInvolution
import EdreiClass.LGV

/-!
# The Lindström--Gessel--Viennot involution at `m` paths

Formalizes `shields-2026-edrei-spectral-classification.tex`, Appendix B
«Rational endpoint-order combinatorics» (`app:rational-combinatorics`,
`eq:app-skew-Schur`).

`EdreiClass.LGV` closes the cancellation at two paths, where the least crossing
height decides the splice on its own.  This module runs it at `m` paths, where
the swap has to choose *which* pair to splice.

* **The family and its selection.**  A family is a permutation `σ` of the sinks
  together with a path `F v` from the source `S v` to the sink `C (σ v)` —
  indexed by **source**, so that a tail swap leaves every prefix where it is.
  When two of its paths share a lattice point, `famHeight`, `famIndex`,
  `famAbscissa` and `famPartner` select one: the least crossing height, then the
  least path index that meets a later path there, then the least abscissa on that
  path shared with a later one, then the least such later path.
* **The swap,** `lgvSwap`.  Exchange the tails of the two selected paths above
  the selected height and compose `σ` with the transposition of their indices.
  The selected quadruple is unchanged by this (`select_lgvFam`), so the swap is an
  involution (`lgvFam_lgvFam`, `lgvSwap_lgvSwap`); the transposition reverses the
  sign and `prod_pathWeight_lgvFam` preserves the weight.
* **The cancellation,** `sum_famWeight_eq_sum_nonIntersecting`.  The signed sum
  over all families collapses to the families with no shared lattice point, for
  arbitrary endpoints and every `m`.
* **The determinant,** `jacobiTrudiDet_eq_sum_nonIntersecting`.  With the
  endpoints `eq:app-skew-Schur` prescribes, an intersecting family is forced
  whenever `σ ≠ 1`, so the `m × m` determinant over the even alphabet is the
  total weight of the non-intersecting families with the identity assignment.
  This is `jacobiTrudiDet_two_eq_sum_nonCrossing` at every `m`.

The abscissa is the one selector the two-path case does not need, and it is what
makes the argument close.  The swap widens the selected path's sweep at the
selected height from `[F u i, F u (i+1)]` to `[F u i, F v (i+1)]`, which can meet
a path the original sweep missed; an abscissa below the selected one cannot,
which is why the selection is stable.  Selecting the least partner of the least
index without it is not an involution at arbitrary endpoints: three paths
sweeping `[0,5]`, `[6,7]`, `[3,8]` there meet only in the pairs `(0,2)` and
`(1,2)`, so that rule splices `0` with `2`, and the widened sweep `[0,8]` hands
`0` the nearer partner `1` on the way back.

The tableau bijection that completes this into `JacobiTrudi.SkewJacobiTrudi` is
proved in `LGVTableauM` at every `m`, so the even alphabet is closed
(`LGVTableauM.skewJacobiTrudi_even`).  What remains is the odd alphabet, whose
geometry is different and whose splice is in `EdreiClass.LGVOdd`.

Sorry-free.

The content of this module now lives in `Shields.Combinatorics.Young.LGVInvolution`, shared across
the papers in this repository.  Nothing was dropped in the move and no statement changed; what
remains here is the re-export.
-/

namespace EdreiClass

export Shields (Sweeps mem_crossSet_of_sweeps sweeps_of_mem_crossSet monotone_spliceAt famPath
  famPath_val Intersects crossHeights famHeight crossIndices famIndex crossAbscissae famAbscissa
  crossPartners famPartner crossHeights_nonempty famHeight_mem famHeight_le famHeight_lt
  crossIndices_nonempty famIndex_mem famIndex_le crossAbscissae_nonempty famAbscissa_mem
  famAbscissa_le crossPartners_nonempty famPartner_mem famPartner_le select_spec famSplice
  famSplice_apply famSplice_left famSplice_right famSplice_other famSplice_apply_of_le
  sweeps_famSplice_left sweeps_famSplice_right mem_crossSet_famSplice_of_lt
  sweeps_or_of_sweeps_famSplice monotone_famSplice famSplice_famSplice lgvFam select_lgvFam
  lgvFam_lgvFam natSwap natSwap_val natSwap_mul_self famFinset mem_famFinset
  monotone_of_mem_famFinset famWeight lgvSwap lgvSwap_mem lgvSwap_ne lgvSwap_lgvSwap
  prod_pathWeight_lgvFam sum_famWeight_eq_sum_nonIntersecting jtCoeff_add_right jtSource jtSink
  strictAnti_jtSource strictAnti_jtSink jacobiTrudiDet_eq_sum_famFinset
  perm_eq_one_of_not_intersects jacobiTrudiDet_eq_sum_nonIntersecting jtSource_two jtSink_two
  sum_nonIntersecting_two)

/-- info: 'Shields.select_lgvFam' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Shields.select_lgvFam

/-- info: 'Shields.lgvFam_lgvFam' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Shields.lgvFam_lgvFam

/-- info: 'Shields.lgvSwap_lgvSwap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Shields.lgvSwap_lgvSwap

/-- info: 'Shields.sum_famWeight_eq_sum_nonIntersecting' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Shields.sum_famWeight_eq_sum_nonIntersecting

/-- info: 'Shields.jacobiTrudiDet_eq_sum_famFinset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Shields.jacobiTrudiDet_eq_sum_famFinset

/-- info: 'Shields.jacobiTrudiDet_eq_sum_nonIntersecting' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Shields.jacobiTrudiDet_eq_sum_nonIntersecting

end EdreiClass
