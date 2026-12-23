# Computational supplement — Testing ribbon Schur equivalence with a pinned gap

Cross-check scripts for *Testing ribbon Schur equivalence with a pinned gap* (`shields-2026-skew-ribbon-tensor.tex`).  The scripts count coarsenings by retaining subsets of cuts and compare the restricted test with the full inventory.  They also compute the pinned matrix from the cut equations and independently by differentiating the signed inventory.

The proofs in the paper are noncomputational and do not depend on the code here.

## Installation

Reference environment: Python 3.12, SymPy 1.14.0, mpmath 1.3.0.

```bash
python3 -m pip install -r requirements.txt
./run_all.sh
```

## Scripts by section

| Where | Script | Paper section | Content |
|---|---|---|---|
| §1 Thm 1.1, §1 Cor 1.4 | `check_pinned_test.py` | `sec:introduction`, `sec:orientation`, `sec:factors` | Compare the all-grid and selected entry tests with complete inventories, including every admissible selection; reconstruct the common inner factor. |
| §1 Thm 1.1, §1 Thm 1.2, §4 Prop 4.2, §7 Lem 7.1, §7 Cor 7.2, §8 Thm 8.4 | `check_pinned_compression.py` | `sec:introduction`, `sec:pinned`, `sec:repetition`, `sec:certificate`, `sec:local` | Compare the leading diagonal and individual birth certificates with integer counts.  Include counterexamples to last-row and short-displacement selections. |
| §1 Thm 1.3, §A Lem A.1 | `check_first_column.py` | `sec:introduction`, `app:first-column` | Test every first-column choice against full inventories.  Compare prefix products with signed derivatives of the inventory and check the weight-36 example. |
| §3 Lem 3.1, §5 Prop 5.1, §5 Lem 5.2, §8 Prop 8.2 | `check_pinned_matrix.py` | `sec:responses`, `sec:repetition`, `sec:local` | Compare the paired formula with signed derivatives.  Check unit division, switch coefficients, periodicity and the recurrence at forbidden entries. |
| §4 Lem 4.1 | `check_unpaired_response.py` | `sec:pinned` | Compare signed counts with the mixed variation when the two first responses differ and the product rule contributes an extra term. |
| §8 Prop 8.2, §8 Lem 8.3, §8 Thm 8.4 | `check_local_windows.py` | `sec:local` | Exercise the extremal-entry criterion, singleton last displacement and end blocks using binary masks.  Check the three conjugate projections in a positive-rank matrix example. |
| §A Lem A.2 | `check_first_column_lift.py` | `app:first-column` | Compare the transition tables with coefficients computed directly in truncated integer rings. |
| §A Lem A.3 | `check_first_column_cubic.py` | `app:first-column` | Derive the two cubic reductions from the normalized prefix equations over a polynomial ring, without enumerating bits. |
| §A Lem A.3 | `check_first_column_transfer.py` | `app:first-column` | Independently check the propagation implications by enumerating local masks and convolving six integer coefficients. |
| §A Lem A.5 | `check_first_column_descent.py` | `app:first-column` | Extract the shorter quotient and prefix identity in both orders of the comparisons. |

Each script exits nonzero on a failed assertion.  A successful run ends with `ALL PASS`.

## Coverage by section

- **Recognition.** Through weight 15, enumerate cut words up to reversal and retain distinct pairs agreeing through three parts.  For each choice of representatives and pins, test whether every allowed selection detects a discrepancy when the full inventories differ.  An entry compares a whole family of grid remainders; the selector uses at most one entry per displacement across all targets.  No two-off-grid counts are assumed after the preliminary comparison.
- **Mixed variations.** At weights 36 and 45, compare independent derivatives with both signs of the tilt at exact integer specializations.  Omitting the product-rule contribution when the pinned input column varies changes the result.
- **Repetition and common factors.** At weight 27 the switch gcd need not be an inner weight; at weight 36 the spacing itself need not be one.  Check the coefficient recurrence and the switch bound in the sampled quotient.
- **Individual witnesses.** Construct the exterior from the sample bits and check its subset sums, coefficient sign, depth and actual inventory discrepancy.  Examples include a changing displacement that is not a switch.  Select independent rows over the rationals using only the orbit data and sample births.  Check the rank and length bounds and detection at the first changing birth.
- **Local result.** The one-target test assumes paired agreement only for neutral pins.  The paired examples keep the grid variables symbolic at weights 12, 15 and 18 and use an exact specialization at weight 36.  The unequal-response examples also cover active pins without paired agreement.  The binary-mask sweep and triangular examples test the mechanism of the local rank bound, not the realizability of every matrix by a ribbon pair.

- **First columns.** Test recognition through weight 15 and on examples with both active signs and several orbits.  Compare the middle-discrepancy and negative-switch formulas with direct symbolic expansion.  A separate integer enumeration checks the propagation implications on local masks, not ribbon pairs.  The other checks distinguish ordinary from repeated coarse variables and include a shortened pair for which zeroing common bits on the retained grid gives a wrong quotient.

## Dependencies

Refer to `requirements.txt`.  The matrix, compression and first-column inventory checks use the cut and inventory functions from `check_pinned_test.py`.  The unequal-response check uses the boundary and projection functions from `check_pinned_matrix.py`; the end-block check uses the extremal selection from `check_pinned_compression.py`.

## License

Code is made available under the MIT license (see `LICENSE.txt`), or as
otherwise noted in the comments of the file.

## References

Refer to the paper for references.
