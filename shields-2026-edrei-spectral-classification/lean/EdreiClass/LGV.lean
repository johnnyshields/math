/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
-/
import Shields.Algebra.BigOperators.Finset
import Shields.Combinatorics.Young.LGVPaths
import EdreiClass.JacobiTrudi

/-!
# Lindström--Gessel--Viennot paths behind skew Jacobi--Trudi

Formalizes `shields-2026-edrei-spectral-classification.tex`, Appendix B
«Rational endpoint-order combinatorics» (`app:rational-combinatorics`,
`eq:app-skew-Schur`).

`EdreiClass.JacobiTrudi` reduces `eq:app-skew-Schur` to `SkewJacobiTrudi`, an
identity of shapes with no index sets in it, and proves it at one row.  This
module builds the machinery the general case runs on and closes the cancellation
at two rows.

* **The sign-reversing involution,** `sum_eq_sum_filter_of_signReversing`.  On a
  `Finset` carrying an involution that is fixed-point-free off a subpredicate and
  reverses the sign of the summand there, the sum collapses to the subpredicate.
  Mathlib's `Finset.sum_involution` is the engine; this is the shape
  Lindström--Gessel--Viennot consumes it in.
* **The path model,** `hPaths` and `pathWeight`.  A path is a profile
  `q 0, …, q b`, `q i` the abscissa at which it reaches height `i`, so it takes
  `q (i+1) - q i` east steps at height `i`, weighted `β i` each.
* **The alphabet,** `hPaths_sum_eq_completeHom`.  A path writes the letter
  `pathLetter` at each abscissa it crosses, `wordOfPath` and `pathOfWord` are
  inverse, and the total weight of the paths from `s` to `s + m` is
  `completeHom b m β`.  This is what the model is a model *of*: the even factor
  of the alphabet `ρ_D`, `superHom` at no odd variables (`superHom_zero_odd`).
* **Crossing and the tail swap,** `crossSet`, `crossHeight`, `spliceAt`.  Two
  paths cross at height `i` when the abscissa intervals they sweep there meet.
  Splicing at the least crossing height exchanges their sinks (`spliceAt_mem`),
  leaves that height least (`crossHeight_spliceAt`), is an involution
  (`spliceAt_spliceAt`), and preserves the product of the two weights
  (`pathWeight_spliceAt_mul`) — at every other height the step counts are merely
  exchanged, and at the splice their sum is unchanged because the intervals meet.
* **The cancellation at two paths.**  Every pair of the transposed term crosses
  (`crosses_of_lt`), the splice carries the crossing pairs of the leading term
  onto it bijectively (`sum_crossing_eq_sum_transposed`), and so the `2 × 2`
  determinant is the weight of the non-crossing pairs alone
  (`jacobiTrudiDet_two_eq_sum_nonCrossing`).

**`SkewJacobiTrudi` is discharged**, over this module and six others, and
`JacobiTrudi.endpoint_order_of_skewJacobiTrudi` no longer carries it
(`LGVOddTableauM.endpoint_order_uncond`).  The three items this module was left
needing are closed, each in its own module:

1. **The tableau bijection,** `NonCrossingIsSkewSchur`: that the non-crossing
   pairs carry the weight of the tableaux of `λ / μ`.  `lt_of_not_crosses`
   supplies the separation those tableaux need.  Proved in `LGVTableau`
   (`nonCrossingIsSkewSchur`), at every `b` and `β` over any commutative ring,
   so `skewJacobiTrudi_two` is `SkewJacobiTrudi` at two rows and no odd
   variables, unconditionally.
2. **The involution beyond two paths.**  With one pair the least crossing height
   decides the splice; with `m` paths the swap selects least height, then least
   path index, then least abscissa on that path, then least partner.  Proved in
   `LGVInvolution` (`sum_famWeight_eq_sum_nonIntersecting`,
   `jacobiTrudiDet_eq_sum_nonIntersecting`) at general `m` and arbitrary
   endpoints, with no hypotheses.
3. **The odd alphabet is a different geometry.**  The `α` variables are *not* the
   same path model with at most one east step per height.  An elementary level is
   a north/north-east level: the path occupies the single point `q i` at height
   `i` rather than the whole interval, and non-intersection is point disjointness,
   not interval disjointness.  Running `e` through the interval reading returns
   the wrong polynomial already at `λ = (2)`.  Proved in `LGVOdd`: the unit step
   makes the path word a column, so its generating function is `elemHom`
   (`ePaths_sum_eq_elemHom`), and the two halves splice at height `b` by a
   bijection of families (`mixedPaths_fiber_eq_branching_term`), reproducing
   `eq:app-super-branching` with no Cauchy--Binet — Mathlib has none anyway,
   though `leanprover-community/mathlib4` PR 40473 is open with one.

Both tableau bijections are now theorems: the even one in `LGVTableau`, the odd
one in `LGVOddTableau` (`nonMeetingIsSkewSchurTranspose`, every `a` and `α` over
any commutative ring).  With them, `eq:app-super-branching` at two rows is
unconditional — `LGVOddTableau.sum_nonMeeting_mixed_eq_superSkewSchur_uncond`.

The two bijections are conjugate, and the ingredients swap roles, which is where
the transpose comes from.  In the even model non-crossing is a full step
`r (i+1) < q i` and yields **column** strictness, while weak monotonicity of the
word yields **row** weakness.  In the odd model the separation is only
`r i < q i` and yields row weakness, and the **column** strictness comes instead
from the unit step, through `pathLetter_strictMono`.  The weaker separation is
matched by the weaker inequality it has to produce.

`LGVTableauM` then lifts the even bijection from two rows to every `m`, and with
`LGVInvolution` that closes **`SkewJacobiTrudi` for the even alphabet**:
`LGVTableauM.skewJacobiTrudi_even`, for every commutative ring, every `b`, every
`β α`, every `mu ≤ lam` and every `m`.

The cancellation for the **mixed** crossing predicate is proved too, in
`LGVMixed`, at general `m` and arbitrary endpoints with no hypotheses
(`sum_mFamWeight_eq_sum_nonIntersecting`,
`mixedJacobiTrudiDet_eq_sum_nonIntersecting`).  The four-fold selector carries
over unchanged — least height across both geometries, then least path index,
least abscissa, least partner — and the odd model turns out to need no splice of
its own: at an odd meeting point `spliceAt i` and `eSpliceAt i` are the same
function (`LGVMixed.spliceAt_eq_eSpliceAt_of_meet`), so the even splice is reused
verbatim.  With it, `SkewJacobiTrudi` holds with an odd alphabet **at two rows**:
`LGVMixed.skewJacobiTrudi_two_rows`.

`LGVOddTableauM` then lifts the odd tableau side to every `m`, discharging
`LGVMixed.NonIntersectingIsSuperSkewSchur`, and with it **`SkewJacobiTrudi` holds
with an odd alphabet at every `m`** — `LGVOddTableauM.skewJacobiTrudi`, nothing
assumed.  `JacobiTrudi.endpoint_order_of_skewJacobiTrudi` follows
(`endpoint_order_uncond`), and with it `eq:app-skew-Schur` on the appendix's own
index sets (`toeplitzMinor_eq_superSkewSchur_uncond`,
`toeplitzMinor_pos_iff_uncond`).

Two things the two-row case hides, and they are the content of that lift.  The
column reading needs a **gap**, not merely an order: at columns `i₁ < i₂` it wants
`G i₂ h + (i₂ - i₁) ≤ G i₁ h`, because the offsets `m-1-i` differ by `i₂ - i₁`,
and pairwise separation gives only strict inequality — the gap comes from chaining
consecutive pairs.  The same holds at the dictionary, where a surviving fiber needs
`c u ≥ c v + (v - u)`.  At two rows both gaps are `1` and the distinction is
invisible.

**What this does not reach.**  `MainTheorems.main_classification`'s `hposHalf` —
the positivity half of `thm:hook` — is *not* among the consequences, and is not
gated by any of this.  It quantifies over a general symbol whose `SymbolOrder`
may carry `γ > 0` or infinite parameter counts, while `SkewJacobiTrudi` speaks
only of the finite rational alphabet `ρ_D` in `b` even and `a` odd variables.
Nothing in the tree connects `hookMatrix` or `HookPos` to `SkewJacobiTrudi`, and
`toeplitzMinor … (tailSet n k I)` is the appendix's `Δ_C`, not `Δ_{n,k}`.

**On the tie-breaks.**  Earlier text here said all four selectors are needed for
involutivity.  That is not what the search shows: over five boxes, dropping the
abscissa, or reordering it first, or putting index before height, each leaves the
map involutive, and only *reversing* a selector to a maximum breaks it.  The
four-fold rule is used because the three-fold one is not involutive at
**arbitrary** endpoints — three paths sweeping `[0,5]`, `[6,7]`, `[3,8]` meet only
in the pairs `(0,2)` and `(1,2)`, so least-index-least-partner splices `0` with
`2`, and the widened sweep `[0,8]` then hands `0` the nearer partner `1`.  Those
sources are not decreasing, so the configuration never arises with Jacobi--Trudi
endpoints, which is why a box search over them does not exhibit it; but
`sum_famWeight_eq_sum_nonIntersecting` is proved for arbitrary endpoints, where it
does.  The sink-indexing claim is exact as recorded: re-indexing by sink breaks
involutivity on 154 of 1808 families, all of them in the `m = 3` box, so the
effect is invisible to any two-path search.  Both are re-derived in
`scripts/verify_lgv_tiebreak_necessity.py`.

Mathlib at the pinned revision has no Schur polynomials, no Jacobi--Trudi, no
Lindström--Gessel--Viennot and no non-intersecting path machinery, and searching
the open pull requests by statement shape turns up none.

Sorry-free.

The content of this module now lives in `Shields.Combinatorics.Young.LGVPaths`, shared across the
papers in this repository.  Nothing was dropped in the move and no statement changed; what remains
here is the re-export.
-/

namespace EdreiClass

export Shields (sum_eq_sum_filter_of_signReversing hPaths mem_hPaths hPaths_zero hPaths_mono
  hPaths_top hPaths_le pathWeight pathLetter pathLetter_mono pathLetter_le pathLetter_lt_iff
  pathLetter_lt_height card_pathLetter_lt boundedSSYT_row_mono wordOfPath wordOfPath_apply
  pathOfWord pathOfWord_mem pathOfWord_wordOfPath pathLetter_pathOfWord wordOfPath_pathOfWord
  pathWeight_eq_prod_letters hPaths_sum_eq_completeHom crossSet Crosses mem_crossSet
  crossSet_comm crossHeight crossHeight_mem crossHeight_lt crossHeight_le spliceAt
  spliceAt_of_le spliceAt_of_gt spliceAt_spliceAt spliceAt_mem crossesAt_spliceAt
  mem_crossSet_spliceAt_of_lt crossHeight_spliceAt pathWeight_spliceAt_mul hPaths_eq_empty_of_lt
  edgeSum edgeSum_eq_jtCoeff jtCoeff_succ_succ jacobiTrudiDet_two_eq_edgeSum crosses_of_lt
  swapPair swapPair_swapPair sum_crossing_eq_sum_transposed
  jacobiTrudiDet_two_eq_sum_nonCrossing lt_of_not_crosses superHom_zero_odd
  NonCrossingIsSkewSchur skewJacobiTrudi_two_of_nonCrossing)

end EdreiClass
