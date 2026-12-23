/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
-/
import Shields.Combinatorics.Young.LGVMixed
import EdreiClass.LGVInvolution
import EdreiClass.LGVOddTableau

/-!
# The cancellation for the mixed crossing predicate

Formalizes `shields-2026-edrei-spectral-classification.tex`, Appendix B
«Rational endpoint-order combinatorics» (`app:rational-combinatorics`,
`eq:app-skew-Schur`, `eq:app-super-branching`).

`EdreiClass.LGVInvolution` cancels the signed sum over families of **even**
paths, where non-intersection is interval disjointness at every height, and
`EdreiClass.LGVOdd` cancels a pair of **odd** paths, where it is point
disjointness.  A mixed path carries both geometries at once — `MixedMeets` tests
intervals on the heights `0, …, b-1` and points on the heights `b, …, b+a` — and
this module runs one involution across the two.

* **One occupancy.**  `MOcc` is the set of abscissae a mixed path occupies at a
  height: the interval `[q i, q (i+1)]` below `b`, the single point `q i` from
  `b` on.  `MMeetsAt` is a shared point at one height and `MMeets` is a shared
  point at some height `≤ b + a`; `mMeets_iff_mixedMeets` identifies the latter
  with `LGVOdd.MixedMeets`, so the two readings of the predicate are the same.
  Height `b` belongs to the odd half in both.
* **One splice.**  `LGV.spliceAt` serves both geometries.  The odd cut is at the
  meeting index and the even cut one above it, but at an odd meeting height the
  two profiles already agree there, so the two cuts are the *same function* —
  `spliceAt` is `LGVOdd.eSpliceAt` on the nose whenever the paths meet
  (`spliceAt_eq_eSpliceAt_of_meet`).  `mSplice_mem` is the one new fact: the
  spliced profile is again a mixed path, the unit steps above height `b`
  included.
* **One selection.**  `mFamHeight`, `mFamIndex`, `mFamAbscissa`, `mFamPartner`
  read the least shared point of the family across both geometries at once —
  least height, then least path index meeting a later path there, then least
  abscissa on that path, then least such later path — and `select_mLgvFam` shows
  the four are unchanged by the splice.  Below and *at* the selected height
  nothing moves, which is what makes them stable; at an odd height that is
  immediate, since the occupancies there are untouched.
* **The cancellation,** `sum_mFamWeight_eq_sum_nonIntersecting`: the signed sum
  over all mixed families collapses to the families with no shared lattice
  point, at arbitrary endpoints and every `m`, with no hypotheses.
  `mixedJacobiTrudiDet_eq_sum_nonIntersecting` is the determinant form.

Indexing is by **source**, as in `LGVInvolution`: re-indexing by sink breaks
involutivity, and the abscissa selector is what makes the argument close at
arbitrary endpoints.  Both are measured in
`scripts/verify_lgv_tiebreak_necessity.py`; the mixed selection above is
re-derived in `scripts/verify_mixed_involution.py`, which also pins the
occupancy convention at height `b`.

## What this closes, and what it does not

At two rows everything else is a theorem, so composing with
`LGVOddTableau.sum_nonMeeting_mixed_eq_superSkewSchur_uncond` gives
`skewJacobiTrudi_two_rows`: for `λ` inside two rows,

`det [d_{λ_u - μ_v - u + v}]_{2 × 2} = s_{λ/μ}(β | α)`,

over any commutative ring, every `b`, `a`, `β`, `α` and every `μ ⊆ λ`.  This is
`eq:app-skew-Schur` at two rows with the odd alphabet present, and nothing is
assumed.

`JacobiTrudi.SkewJacobiTrudi` quantifies over every `m`, and the residue is no
longer the cancellation but the tableau side: `NonIntersectingIsSuperSkewSchur`,
that the non-intersecting mixed families of `m` paths carry the branching sum.
It is proved here at `m ≤ 2` (`nonIntersectingIsSuperSkewSchur_two`,
`nonIntersectingIsSuperSkewSchur_of_le_one`) and carried as a hypothesis of
`skewJacobiTrudi_of_nonIntersecting` beyond that.  Three ingredients stand
between the two, and each is proved at two rows only: the height-`b` splice of a
family, `LGVOdd.sum_nonMeeting_mixed_split`, at `m` paths rather than two; the
odd tableau bijection `LGVOddTableau.nonMeetingIsSkewSchurTranspose` at `m`
columns; and the dictionary between the abscissae at height `b` and the
intermediate shapes `μ ⊆ ν ⊆ λ`, which `LGVOdd.twoRow` and `LGVOdd.eq_twoRow`
supply for two.  The even alphabet needed the same two steps —
`LGVInvolution` and then `LGVTableauM` — so closing the cancellation is half of
the passage from two rows to `m`, not the whole of it.  `LGVOddTableauM` is the
other half: it discharges `NonIntersectingIsSuperSkewSchur` at every `m`, so
`skewJacobiTrudi_of_nonIntersecting` below becomes
`LGVOddTableauM.skewJacobiTrudi`, and with it
`JacobiTrudi.endpoint_order_of_skewJacobiTrudi`, which runs at `b < a`, is
discharged.  `nonIntersectingIsSuperSkewSchur_of_le_one` and `_two` below are
subsumed by that general theorem; they are kept as the small cases the general
proof was checked against.

Sorry-free.
The mathematics here is paper-independent and lives in `Shields.Combinatorics.Young.LGVMixed`; this
module re-exports it under the paper's namespace.
-/

namespace EdreiClass

export Shields (MOcc MMeetsAt mMeetsAt_comm mMeetsAt_cross mOcc_of_mMeetsAt mMeetsAt_of_mOcc
  mMeetsAt_congr mMeetSet MMeets mem_mMeetSet mMeets_iff_mixedMeets mMeets_of_lt mixedPaths_mem
  mixedPaths_step spliceAt_eq_eSpliceAt_of_meet mSplice_mem mixedVar mixedWeight_eq_pathWeight
  MIntersects mCrossHeights mFamHeight mCrossIndices mFamIndex mCrossAbscissae mFamAbscissa
  mCrossPartners mFamPartner mCrossHeights_nonempty mFamHeight_mem mFamHeight_le mFamHeight_le_top
  mCrossIndices_nonempty mFamIndex_mem mFamIndex_le mCrossAbscissae_nonempty mFamAbscissa_mem
  mFamAbscissa_le mCrossPartners_nonempty mFamPartner_mem mFamPartner_le select_mSpec
  mOcc_famSplice_self mOcc_or_of_mOcc_famSplice mOcc_of_mOcc_famSplice_lt
  mem_mMeetSet_famSplice_of_lt mLgvFam select_mLgvFam mLgvFam_mLgvFam mFamFinset mem_mFamFinset
  monotone_of_mem_mFamFinset mFamWeight mLgvSwap mLgvSwap_mem mLgvSwap_ne mLgvSwap_mLgvSwap
  prod_mixedWeight_mLgvFam sum_mFamWeight_eq_sum_nonIntersecting mixedPaths_eq_empty_of_lt
  mEdgeSum mEdgeSum_eq_jtCoeff mixedJacobiTrudiDet_eq_sum_mFamFinset
  perm_eq_one_of_not_mIntersects mixedJacobiTrudiDet_eq_sum_nonIntersecting mIntersects_two
  sum_nonMIntersecting_two skewJacobiTrudi_two_rows NonIntersectingIsSuperSkewSchur
  nonIntersectingIsSuperSkewSchur_two nonIntersectingIsSuperSkewSchur_of_le_one
  skewJacobiTrudi_of_nonIntersecting lowPath lowPath_mem constPath_mem mMeets_lowPath)

section AxiomGuards

/-- info: 'Shields.select_mLgvFam' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Shields.select_mLgvFam

/-- info: 'Shields.mLgvFam_mLgvFam' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Shields.mLgvFam_mLgvFam

/-- info: 'Shields.mLgvSwap_mLgvSwap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Shields.mLgvSwap_mLgvSwap

/-- info: 'Shields.sum_mFamWeight_eq_sum_nonIntersecting' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Shields.sum_mFamWeight_eq_sum_nonIntersecting

/-- info: 'Shields.mixedJacobiTrudiDet_eq_sum_nonIntersecting' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Shields.mixedJacobiTrudiDet_eq_sum_nonIntersecting

/-- info: 'Shields.skewJacobiTrudi_two_rows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Shields.skewJacobiTrudi_two_rows

end AxiomGuards

end EdreiClass
