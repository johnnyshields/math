# Computational supplement — Gap positions in coarsenings of Schur-equivalent ribbons

Cross-check scripts for *Gap positions in coarsenings of Schur-equivalent ribbons* (`shields-2026-skew-ribbon-cuts.tex`).  The scripts enumerate marked coarsenings and coherent partitions of starts, and count distinct orders of a prescribed multiset with and without a grid part.

The proofs in the paper are noncomputational and do not depend on the code here.

## Installation

Reference environment: Python 3.12.  The checks use only the standard library.

```bash
./run_all.sh
```

## Scripts by section

| Where | Script | Paper section | Content |
|---|---|---|---|
| §1 Thm 1.2, §2 Lem 2.3 | `check_birth_parity.py` | `sec:exchange`, `thm:positions`, `lem:unit` | Compare exact balance with the zero-class parity tests for a switch and a nonswitched birth. |
| §1 Thm 1.3, §4 Prop 4.2, …, §5 Prop 5.4 | `check_lift_converse.py` | `thm:common-inner`, `sec:sampling`, `sec:insertion`, `prop:lift`, `ex:pitch`, `ex:seat`, `prop:obstruction` | Compare full inventories with window balance and recover the outer inventories from both grids. |
| §5 Ex 5.2, §5 Prop 5.4 | `check_fitted_discrepancy.py` | `sec:insertion`, `ex:seat`, `prop:obstruction` | Compare whole and window counts for triples with repeated and distinct lengths. |

A failed assertion stops the run.  A successful run ends with `ALL PASS`.

## Coverage by section

The exchange check covers all coherent families at every horizon for the turns `01100` and `00110`.  The converse check compares spacings three and six on the same weight-eighteen pair, then tests a failure of balance at least period five.  A second weight-eighteen pair has outer words `10` and `01` at spacing six, recovered at spacing two in the samples of weight six.  The insertion check uses two weight-fifteen pairs with samples `10` and `01` at spacing five.  These are finite checks, not a verification of the general theorems.

## Dependencies

None.

## License

Code is made available under the MIT license (see `LICENSE.txt`), or as
otherwise noted in the comments of the file.

This directory is also subject to the patent and trademark terms in the
LICENSE.txt at the root of the repository.

## References

Refer to the paper for references.
