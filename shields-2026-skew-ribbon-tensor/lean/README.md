# Lean 4 formalization — Testing ribbon Schur equivalence with a pinned gap

The `SkewRibbonTensor` namespace uses Lean 4.34.1 to formalize the pinned gap and first-column tests, the common inner factor, canonical-list classification, the distinguishing-count results, and the one-target rank and end-block test of `shields-2026-skew-ribbon-tensor.tex`. `AxiomCheck` guards the headline results against changes to their axiom footprints.

The proofs in the paper are noncomputational and do not depend on the code here.

## Build

```sh
lake exe cache get
lake build SkewRibbonTensor.Assembly
lake build SkewRibbonTensor.CertificateTheorems
lake build SkewRibbonTensor.LocalTarget
lake build SkewRibbonTensor.AxiomCheck
lake build SkewRibbonTensor.Examples
```

These dotted targets can be built separately. `import SkewRibbonTensor` brings in all the paper modules.

## Result coverage

| Where | Result | Paper | Lean |
|---|---|---|---|
| §1 Thm 1.1 | Pinned gap test | `thm:pinned-test` | ✅ Full — `thm_pinned_test`, `PinnedSelection.card_le`; `exists_pinned_test` constructs the profile and one triple per orbit from three-part agreement. |
| §1 Thm 1.2 | A distinguishing multiset | `thm:certificate` | ✅ Full — `thm_certificate`, using `chooseBirthCertificate` to select the count. |
| §1 Thm 1.3 | First columns | `thm:first-column` | ✅ Full — `thm_first_column`; `exists_first_column_test` constructs an exact orbit choice and counts its entry families. |
| §1 Cor 1.4 | Common inner factor | `cor:common-inner` | ✅ Full — `cor_common_inner`. |
| §2 Prop 2.2 | Orientation and spacing | `prop:profile` | ✅ Full — `exists_profile`, `exists_triple_choice`. |
| §4 Prop 4.2 | First changing diagonal | `prop:diagonal` | ✅ Full — `prop_diagonal`. |
| §5 Prop 5.1 | Cutoff divisibility | `prop:cutoff` | ✅ Full — `prop_cutoff`, with the switch identities and bounds proved in `Repetition`. |
| §5 Cor 5.3 | First supported change | `cor:first-change` | ✅ Full — `cor_first_change` gives both representatives of the varying column and the selector conclusion for each. |
| §6 Thm 6.1 | Canonical lists and class size | `thm:classification` | ✅ Full — `thm_classification_iff`, `thm_classification_card`. |
| §7 Cor 7.2 | A basis of individual counts | `cor:basis` | ✅ Full — `cor_basis`. |
| §8 Prop 8.2 | Pinned response and division | `prop:pinned` | ✅ Full — `prop_pinned`. |
| §8 Thm 8.4 | One-target test | `thm:local` | ✅ Full — `thm_local_tested_entries` gives square-zero and end-block conclusions at actual matrix rank. `localTestedEntries` reuses tied starts. |

## Structural coverage

| Where | Result | Paper | Lean |
|---|---|---|---|
| §2 eq. (2.1) | Signed inventory and Schur equality | `eq:inventory` | ✅ Full — `signedChi_eq_sum`, `ribbon_eq_iff_mult_eq`. |
| §2 eq. (2.2), §2 eq. (2.3), §2 eq. (2.4) | Pair, triple, and signed identities | `eq:pair`, `eq:triple`, `eq:signed` | ✅ Full — `eq_pair_of_eqThroughThree`, `eq_triple_of_twoBlockEq`, `eq_signed_of_eqThroughThree`. |
| §2 Lem 2.1 | Signed-set tournament | `lem:tournament` | ✅ Full — `tournament`. |
| §3 eq. (3.1), §3 eq. (3.2), §3 eq. (3.3) | Gradient, quotient, and reflection | `eq:gradient`, `eq:quotient`, `eq:reflection` | ✅ Full — `pderiv_signedChi_eq_uSeries_mul`, `sampleR_eq_rev`, `reflection_identity`. |
| §3 eq. (3.4), §3 Lem 3.1, §3 eq. (3.5) | Projection and mask formulas | `eq:coordinates`, `lem:mask`, `eq:mask` | ✅ Full — `projPi_eq_conj`, `projPi_mul_projPi`, `matT_eq_mul_matD`, with the boundary variation identities in `Boundary`. |
| §4 eq. (4.1), §4 eq. (4.2) | Pinned entry and grid coefficient | `eq:entry`, `eq:grid-count` | ✅ Full — `pinnedEntry`, `coeff_pinnedMatrix`, `pinnedMatrix_eq_zero_iff`. |
| §4 Lem 4.1, §4 eq. (4.3) | Mixed boundary variation | `lem:mixed`, `eq:mixed` | ✅ Full — `lem_mixed`. |
| §5 Lem 5.2 | Periodicity of the joins | `lem:joins` | ✅ Full — `lem_joins`. |
| §6 eq. (6.1), §6 eq. (6.2) | Composition cuts and substitution | `eq:cuts`, `eq:substitution` | ✅ Full — `eq_cuts`, `eq_substitution`. |
| §7 eq. (7.1), §7 Lem 7.1, §7 eq. (7.2) | Birth distances and exterior coefficient | `eq:birth`, `lem:births`, `eq:birth-coefficient` | ✅ Full — `lem_births`, `birth_coeff_sampleR`, `birthExt_sums_nodup`. |
| §7 eq. (7.3) | Certificate discrepancy | `eq:certificate` | ✅ Full — `first_change_certificate_inventory`. |
| §8 Lem 8.1, §8 eq. (8.1) | Agreement of responses | `lem:responses`, `eq:response` | ✅ Full — `lem_responses`. |
| §8 Lem 8.3 | Rank and end blocks | `lem:rank-windows` | ✅ Full — `lem_rank_windows`. |
| §A Lem A.1, §A eq. (A.1) | Prefix identity | `lem:prefix`, `eq:prefix-test` | ✅ Full — `lem_prefix`, `lem_prefix_of_inventory`. |
| §A Lem A.2 | Rigidity | `lem:rigidity` | ✅ Full — `lift_const_transitions`, `lem_rigidity`. |
| §A Lem A.3 | Six slots | `lem:six-slots` | ✅ Full — `six_slots`, `lem_six_slots`. |
| §A Lem A.4 | Switch period | `lem:switch-period` | ✅ Full — `lem_switch_period`. |
| §A eq. (A.7), §A Lem A.5 | Shortened sample | `eq:step-ratio`, `lem:shortening` | ✅ Full — `stepR_succ`, `extractRetained_stepRRec_eq_short`, `projected_prefixDiff_shortening`, `lem_shortening`; `RestrictedPrefixAt` fixes the original period in the conclusion. |

`ex36_first_column_example` links the weight-36 profile and first supported change to the zero selector at start zero and the later distinguishing counts.

## Differences from the paper

| Where | Item | Lean declaration | Module | Description |
|---|---|---|---|---|
| §7 Cor 7.2 | `cor:basis` | `cor_basis` | `CertificateTheorems` | Selects rows before restricting singleton orbits to palindromes. The list may be longer; it retains the same bound and tests the actual columns. |
| §A Lem A.1 | `lem:prefix` | `lem_prefix` | `FirstColumn.Prefix` | Specializes the mixed identity at start zero and negates the grid generators instead of applying the gradient identity afresh. |
| §A Lem A.2 | `lem:rigidity` | `cayley_punctured_connected` | `FirstColumn.LiftCombinatorics` | Translates a farthest vertex to the puncture and uses shortest paths rather than a translated spanning-tree leaf. |

## Dependencies

The formalization uses Mathlib and the repository's shared Lean tree. The `SkewRibbonCoarsenings`, `SkewRibbonAYB`, and `SkewRibbonClock` modules included here supply the inventory, composition, canonical-list, and triangular boundary-series constructions.

| Component | Used by | Description |
|---|---|---|
| `Shields.LinearAlgebra.Matrix.ToeplitzLower` | `SkewRibbonAYB.MatrixSeries` | Lower-triangular Toeplitz convolution. |
| `Shields.LinearAlgebra.Matrix.TotallyNonneg.Reciprocal` | `SkewRibbonAYB.MatrixSeries` | Toeplitz matrix inversion. |
| `Shields.LinearAlgebra.Matrix.JacobiComplementaryMinor` | through `TotallyNonneg.Reciprocal` | Complementary minors of an inverse. |
| `Shields.LinearAlgebra.Matrix.BlockMono` | through `JacobiComplementaryMinor` | Monotone index maps for block matrices. |
| `Shields.LinearAlgebra.Matrix.TotallyNonneg.Basic` | through `ToeplitzLower`, `JacobiComplementaryMinor`, `LGVInvolution` | Total nonnegativity. |
| `Shields.LinearAlgebra.Matrix.CauchyBinet` | through `TotallyNonneg.Basic` | Cauchy–Binet for minors. |
| `Shields.Combinatorics.Young.LGVTableau` | `SkewRibbonCoarsenings.RibbonSchur` | The path-to-tableau identity for skew Schur polynomials. |
| `Shields.Combinatorics.Young.LGVInvolution` | through `LGVTableau` | Cancellation for intersecting paths. |
| `Shields.Combinatorics.Young.LGVPaths` | through `LGVInvolution` | Lattice paths. |
| `Shields.Combinatorics.Young.LGVSelection` | through `LGVInvolution` | Choice of an intersection. |
| `Shields.Algebra.BigOperators.Finset` | through `LGVInvolution` | Finite-product identities. |
| `Shields.Combinatorics.Young.SkewCells` | through `LGVTableau` | Cells of a skew diagram. |
| `Shields.Combinatorics.Young.JacobiTrudi` | through `SkewCells`, `LGVPaths` | Jacobi–Trudi expressions. |
| `Shields.Combinatorics.Young.SkewSchurPolynomial` | through `JacobiTrudi` | Skew Schur polynomials. |
| `Shields.Combinatorics.Young.SkewSchurPolynomial.Basic` | through `SkewSchurPolynomial`, `SkewSchurPolynomial.Super` | Tableau monomials and the polynomial sum. |
| `Shields.Combinatorics.Young.SkewSchurPolynomial.Index` | through `SkewSchurPolynomial` | Indexing for skew Schur polynomials. |
| `Shields.Combinatorics.Young.SkewSchurPolynomial.Super` | through `SkewSchurPolynomial`, `SkewSchurPolynomial.Index` | Super Schur polynomials. |
| `Shields.Combinatorics.Young.SchurPolynomial` | through `SkewSchurPolynomial.Basic` | Ordinary Schur polynomials. |

## License

This directory is released under the MIT license; see [LICENSE.txt](LICENSE.txt).
This directory is also subject to the patent and trademark terms in the `LICENSE.txt` at the root of the repository.

## References

Refer to the paper for references.
