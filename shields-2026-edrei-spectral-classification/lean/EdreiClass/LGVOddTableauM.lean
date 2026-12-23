/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
-/
import Shields.Combinatorics.Young.LGVOddTableau
import EdreiClass.LGVMixed
import EdreiClass.LGVTableauM
import EdreiClass.JacobiTrudi
import EdreiClass.Packing

/-!
# The mixed alphabet at `m` rows

Formalizes `shields-2026-edrei-spectral-classification.tex`, Appendix B
«Rational endpoint-order combinatorics» (`app:rational-combinatorics`,
`eq:app-skew-Schur`, `eq:app-super-branching`).

`EdreiClass.LGVMixed` reduces the `m × m` Jacobi--Trudi determinant over the
alphabet `ρ_D` to the non-intersecting families of `m` mixed paths, at every `m`
and with no hypotheses, and leaves one residue: `NonIntersectingIsSuperSkewSchur`,
that those families carry the branching sum of `eq:app-super-branching`.  Three
ingredients stood between the two, each proved at two rows only.  This module
proves all three at every `m` and discharges the residue.

* **The odd tableau bijection at `m` columns.**  Column `i` of `λ' / ν'` is the
  word of the path of row `i`, read at the source `jtSource` prescribes,
  `ν_i + (m-1-i)`, and the cell `(j, i)` carries the letter that path writes at
  abscissa `j + (m-1-i)`.  `eRowPath` traces a column, `eSkewEntryM` reads back,
  and `sum_nonEIntersecting_eq_skewSchurTranspose` is the identity.  Point
  disjointness is the weak row condition and the unit step is `col_strict`,
  exactly as at two columns; what is new is the offset.  Consecutive columns
  differ by one, so a weak row inequality buys a full step
  (`lt_eRowPath_succ`), and a general pair chains through the columns between
  them — in the reading direction with a **gap**, `le_famPath_of_not_eIntersects`:
  columns `i₁ < i₂` are separated by `i₂ - i₁`, which is exactly the difference
  of their offsets.
* **The splice at height `b`, at `m` paths.**  `sum_nonIntersecting_mixed_split`:
  fixing the abscissa of every path at height `b`, the mixed families factor into
  a non-crossing even family below and a non-meeting odd family above, weight for
  weight.  `mIntersects_iff` is the one new fact — the mixed predicate on a family
  is the even predicate on the truncations *or* the odd predicate on the shifts.
* **The dictionary.**  The `m` abscissae at height `b` are the intermediate shape:
  `mRows` builds the diagram with prescribed row lengths, and
  `shapeOfAbscissae` sends `c` to the shape with `ν_i = c_i - (m-1-i)`, inverse to
  `ν ↦ jtSource ν m`.  A fiber whose `c` is not strictly decreasing has an empty
  odd half (`eFilter_eq_empty_of_not_drop`), and strict decrease of `c` is exactly
  the partition condition on `ν` once the offsets are subtracted.

`nonIntersectingIsSuperSkewSchur` is the residue at every `m`, so
`skewJacobiTrudi` is `JacobiTrudi.SkewJacobiTrudi` for the mixed alphabet with
nothing assumed: for every `μ ⊆ λ` inside `m` rows, over any commutative ring,

`det [d_{λ_u - μ_v - u + v}]_{u,v < m} = s_{λ/μ}(β | α)`.

Everything the development stated against `SkewJacobiTrudi` follows for the
alphabet `ρ_D` with nothing assumed: `toeplitzMinor_pos_iff_uncond` is
`lem:app-skew-hook` and `lem:app-block-condition` on the minor, and
`endpoint_order_uncond` is `prop:app-endpoint-orders`, which runs at `b < a` and
had carried `SkewJacobiTrudi` as its single hypothesis.  What that does *not*
reach is `MainTheorems.main_classification`'s `hposHalf`: the positivity half of
`thm:hook` is stated at a general symbol, whose `SymbolOrder` may carry `γ > 0`
or infinite parameter counts, and `SkewJacobiTrudi` speaks only about the finite
rational alphabet.

Conventions are re-derived, independently of the Lean, in
`scripts/verify_odd_lgv_general_m.py`: the odd bijection at `m` columns as a
bijection cell by cell, the splice at `m` paths fiber by fiber, the dictionary as
a bijection, and the composition at `m = 2, 3`.  An off-by-one in the offset
`m - 1 - i` or a transpose in the wrong direction is invisible to Lean, which
would simply prove a different self-consistent statement.

Sorry-free.
The mathematics here is paper-independent and lives in `Shields.Combinatorics.Young.LGVOddTableau`;
this module re-exports it under the paper's namespace.
-/

namespace EdreiClass

export Shields (lt_ePathOfWord ePathOfWord_le EIntersects lt_of_mem_skewCells_transpose
  skewCells_transpose_eq_biUnion prod_skewCells_transpose_cols eRowPath eRowPath_mem
  lt_eRowPath_of_entry eRowPath_le_of_entry
  lt_eRowPath_succ lt_eRowPath eFamOfSkew eFamOfSkew_mem not_eIntersects_eFamOfSkew eFamPath_mem
  le_famPath_of_not_eIntersects eSkewEntryM eSkewEntryM_of_mem eSkewEntryM_of_notMem
  eSkewEntryM_row_weak eSkewEntryM_col_strict eSkewOfFam eSkewOfFam_apply eFamOfSkew_eSkewOfFam
  eSkewOfFam_eFamOfSkew prod_pathWeight_eq_prod_skewCells_transpose
  sum_nonEIntersecting_eq_skewSchurTranspose mIntersects_iff intersects_truncAt intersects_glueAt
  sum_nonIntersecting_mixed_split mRows mem_mRows rowLen_mRows abscissaRowLen shapeOfAbscissae
  AbscissaDrop add_sub_le_of_abscissaDrop abscissaRowLen_anti rowLen_shapeOfAbscissae
  jtSource_shapeOfAbscissae shapeOfAbscissae_jtSource eFilter_eq_empty_of_not_drop
  nonIntersectingIsSuperSkewSchur skewJacobiTrudi jacobiTrudiDet_eq_superSkewSchur
  toeplitzMinor_eq_superSkewSchur_uncond skewJacobiTrudi_of_eq toeplitzMinor_pos_iff_uncond
  jacobiTrudiDet_three_column_odd)


/-! ## The endpoint-order theorem, with the identity discharged -/

/-- **`prop:app-endpoint-orders`, with nothing assumed.**  The minimal size of a
row set whose Toeplitz minor `eq:app-DeltaC` is positive is the raw endpoint
order `eq:app-order-raw`.  This is
`JacobiTrudi.endpoint_order_of_skewJacobiTrudi` with its single hypothesis
discharged, and with it `Packing.endpoint_order_of_block_condition`'s
`hblock`. -/
theorem endpoint_order_uncond {b a : ℕ} {β α d : ℕ → ℝ}
    (hd : ∀ k, d k = superHom b a k β α) {n k L Lk : ℕ} (hL : Lk + k = L) (hkn : k ≤ n)
    (hnL : n ≤ Lk) (hba : b < a) (hbk : b < k) (hka : k ≤ a) (hβ : ∀ i, i < b → 0 < β i)
    (hα : ∀ i, i < a → 0 < α i) :
    IsLeast {c : ℕ | ∃ I : Finset ℕ,
      (I ⊆ Finset.range n ∧ (∀ j, j < k → j ∈ I) ∧
        0 < toeplitzMinor d k I.card I (tailSet n k I)) ∧ I.card = c}
      (Packing.rawOrder n k a b) :=
  endpoint_order_of_skewJacobiTrudi (skewJacobiTrudi_of_eq hd) hL hkn hnL hba hbk hka hβ hα

/-! ## Axiom footprint -/

section AxiomGuards

/-- info: 'Shields.sum_nonEIntersecting_eq_skewSchurTranspose' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Shields.sum_nonEIntersecting_eq_skewSchurTranspose

/-- info: 'Shields.sum_nonIntersecting_mixed_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Shields.sum_nonIntersecting_mixed_split

/-- info: 'Shields.shapeOfAbscissae_jtSource' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Shields.shapeOfAbscissae_jtSource

/-- info: 'Shields.nonIntersectingIsSuperSkewSchur' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Shields.nonIntersectingIsSuperSkewSchur

/-- info: 'Shields.skewJacobiTrudi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Shields.skewJacobiTrudi

/-- info: 'Shields.toeplitzMinor_eq_superSkewSchur_uncond' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Shields.toeplitzMinor_eq_superSkewSchur_uncond

/-- info: 'EdreiClass.endpoint_order_uncond' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms endpoint_order_uncond

/-- info: 'Shields.jacobiTrudiDet_three_column_odd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Shields.jacobiTrudiDet_three_column_odd

end AxiomGuards

end EdreiClass
