/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
-/
import Shields.Combinatorics.Young.LGVOddPaths
import Shields.Combinatorics.Young.LGVOddResidue
import EdreiClass.LGV

/-!
# The odd alphabet, and the splice at height `b`

Formalizes `shields-2026-edrei-spectral-classification.tex`, Appendix B
«Rational endpoint-order combinatorics» (`app:rational-combinatorics`,
`eq:app-super-branching`, `lem:app-skew-hook`).

`EdreiClass.LGV` builds the path model of the **even** alphabet: at a height
`i < b` a path runs east from `q i` to `q (i+1)` and then north, so it occupies
the whole interval `[q i, q (i+1)]` there and the paths of `hPaths` carry
`completeHom`.  The **odd** alphabet is a different geometry, not the same model
with at most one east step per height:

* an elementary level is a **north/north-east** level — the step from height `i`
  to height `i+1` moves the abscissa by `0` or `1`;
* the path occupies the **single point** `q i` at height `i`, so non-intersection
  is point disjointness, not interval disjointness.

Running `e` through the interval reading returns the wrong polynomial already at
`λ = (2)`, which `scripts/verify_appB_lgv_paths.py` exhibits in check (3).

What is proved here:

* **The odd model,** `ePaths` — the even profiles with unit steps — and
  `ePaths_sum_eq_elemHom`: the paths from `s` to `s + m` across `a` odd levels
  carry total weight `e_m(α_0, …, α_{a-1})`, the `elemHom` of
  `EdreiClass.JacobiTrudi`.  The word of an odd path is a *column*: unit steps
  make the letters strictly increase (`pathLetter_strictMono`), which is the one
  place the two geometries part company, since the even model's letters only
  increase weakly.
* **The mixed model,** `mixedPaths` and `mixedWeight`: `b` even levels below `a`
  odd ones.  `mixedPaths_sum_eq_superHom` is `h_m(ρ_D) = ∑_{p+q=m} h_p(β) e_q(α)`
  read off the paths — the alphabet `d_m` the Jacobi--Trudi matrix of
  `eq:app-skew-Schur` is built from, which is the hypothesis `hd` of
  `jacobiTrudiDet_eq_superSkewSchur_of_le_one`.
* **The splice at height `b`,** `mixedPaths_fiber_eq_split`: a mixed path is an
  even path from `s` to `q b` followed by an odd path from `q b` to `e`, and the
  two halves are independent.  On a one-row skew shape the fibers of the splice
  are the summands of `eq:app-super-branching` term for term
  (`mixedPaths_fiber_eq_branching_term`,
  `mixedPaths_sum_eq_superSkewSchur_rect_row`): the intermediate shape `ν` is the
  abscissa `q b`.  No Cauchy--Binet is involved, and none is available — Mathlib
  has none at the pinned revision, and `leanprover-community/mathlib4` PR 40473,
  which supplies one, is not imported here.
* **The splice of families,** `sum_nonMeeting_mixed_split`: for a pair of mixed
  paths the two non-intersection conditions separate as well as the weights do.
  Interval disjointness is tested on the even heights `0, …, b-1` and point
  disjointness on the odd heights `b, …, b+a`, so the filtered pair sum factors
  over the intermediate abscissae, one factor per half.  Height `b` belongs to
  the odd half: that is where the point condition first bites.
* **The odd cancellation at two paths.**  Two odd paths whose endpoints are
  transposed must meet (`eMeets_of_lt`, a discrete intermediate value theorem
  that uses the unit steps), swapping their tails at the least meeting height is
  a weight-preserving involution (`eSwapPair_eSwapPair`,
  `pathWeight_eSpliceAt_mul`), and so the `2 × 2` determinant over the odd
  alphabet is the weight of the non-meeting pairs alone
  (`elemDet_two_eq_sum_nonMeeting`).  The splice cuts at index `i` rather than
  `i+1` — at an odd height the two profiles already agree at the meeting point.
* **`eq:app-super-branching` at two rows,** `sum_nonMeeting_mixed_eq_superSkewSchur`.
  Given the two tableau bijections, the non-intersecting pairs of mixed paths
  carry the branching sum: the pairs are fibered over the abscissae at height `b`,
  each fiber factors, and the fibers are indexed by the intermediate shapes
  `μ ⊆ ν ⊆ λ`, a fiber whose index is not a partition being empty.  So `ν` *is*
  the pair of abscissae at height `b`, which is the whole content of the splice.
  That fibering runs at every `m` at once
  (`Shields.sum_nonIntersecting_mixed_eq_superSkewSchur`), and this is its `m = 2`
  case, with the pairs read as families over `Fin 2`.

Taken as hypotheses here: the odd tableau bijection
`NonMeetingIsSkewSchurTranspose`, and the even one, `NonCrossingIsSkewSchur` of
`EdreiClass.LGV`.  Both identify a filtered path sum with a skew Schur function,
and neither is about the splice; both sit in the type of
`sum_nonMeeting_mixed_eq_superSkewSchur`, so nothing downstream can consume them
by accident.  **Both are proved elsewhere** — the even one in `LGVTableau`, the
odd one in `LGVOddTableau` — and
`LGVOddTableau.sum_nonMeeting_mixed_eq_superSkewSchur_uncond` is this module's
theorem with both discharged.  They stay hypotheses *here* only to keep this
module about the geometry.

What still stands between that theorem and `SkewJacobiTrudi` at two rows is the
cancellation for the *mixed* crossing predicate — the involution that selects the
least intersection height across both geometries at once.

Sorry-free.
The mathematics here is paper-independent and lives in `Shields.Combinatorics.Young.LGVOddPaths`
and `Shields.Combinatorics.Young.LGVOddResidue`; this module re-exports it under the paper's
namespace.
-/

namespace EdreiClass

export Shields (ePaths mem_ePaths ePaths_mem ePaths_step ePaths_crossing_eq pathLetter_lt_succ
  pathLetter_strictMono boundedSSYT_col_mono eWordOfPath eWordOfPath_apply ePathOfWord
  card_filter_eq_le_one ePathOfWord_mem pathLetter_ePathOfWord ePathOfWord_eWordOfPath
  eWordOfPath_ePathOfWord ePaths_sum_eq_elemHom mixedPaths mem_mixedPaths truncAt shiftAt glueAt
  glueAt_of_le glueAt_of_gt truncAt_mem shiftAt_mem glueAt_truncAt_shiftAt truncAt_glueAt
  shiftAt_glueAt glueAt_mem mixedWeight pathWeight_glueAt pathWeight_truncAt mixedWeight_glueAt
  sum_mul_sum_prod mixedPaths_fiber_eq_split mixedPaths_sum_eq_superHom
  mixedPaths_fiber_eq_branching_term mixedPaths_sum_eq_superSkewSchur_rect_row eMeetSet EMeets
  mem_eMeetSet eMeetSet_comm lt_of_not_eMeets MixedMeets crossSet_congr crossSet_truncAt
  crossSet_glueAt sum_nonMeeting_mixed_split eMeetHeight eMeetHeight_mem eMeetHeight_le_height
  eMeetHeight_spec eMeetHeight_le eSpliceAt eSpliceAt_of_lt eSpliceAt_of_ge eSpliceAt_eSpliceAt
  eSpliceAt_mem meets_eSpliceAt mem_eMeetSet_eSpliceAt_of_lt eMeetHeight_eSpliceAt
  pathWeight_eSpliceAt_mul eMeets_of_lt eSwapPair eSwapPair_eSwapPair
  sum_meeting_eq_sum_transposed eEdgeSum ePaths_eq_empty_of_lt eEdgeSum_eq_jtCoeff
  elemDet_two_eq_eEdgeSum elemDet_two_eq_sum_nonMeeting twoRow mem_twoRow rowLen_twoRow_zero
  rowLen_twoRow_one rowLen_twoRow_of_le eq_of_rowLen le_iff_rowLen eq_twoRow
  NonMeetingIsSkewSchurTranspose eSum_filter_eq_empty sum_nonMeeting_mixed_eq_superSkewSchur)

section AxiomGuards

/-- info: 'Shields.ePaths_sum_eq_elemHom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Shields.ePaths_sum_eq_elemHom

/-- info: 'Shields.mixedPaths_fiber_eq_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Shields.mixedPaths_fiber_eq_split

/-- info: 'Shields.mixedPaths_sum_eq_superHom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Shields.mixedPaths_sum_eq_superHom

/-- info: 'Shields.mixedPaths_sum_eq_superSkewSchur_rect_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Shields.mixedPaths_sum_eq_superSkewSchur_rect_row

/-- info: 'Shields.sum_nonMeeting_mixed_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Shields.sum_nonMeeting_mixed_split

/-- info: 'Shields.elemDet_two_eq_sum_nonMeeting' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Shields.elemDet_two_eq_sum_nonMeeting

/-- info: 'Shields.sum_nonMeeting_mixed_eq_superSkewSchur' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Shields.sum_nonMeeting_mixed_eq_superSkewSchur

end AxiomGuards

end EdreiClass
