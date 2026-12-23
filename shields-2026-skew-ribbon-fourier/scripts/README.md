# Computational supplement — A Fourier proof of ribbon Schur equivalence

Cross-check scripts for *A Fourier proof of ribbon Schur equivalence* (`shields-2026-skew-ribbon-fourier.tex`).  The paper constructs a common nonpalindromic inner ribbon after at most one half-turn and proves the classification by independent factor reversals.  The checks recover factors from cut words and compare Fourier amplitudes by exact polynomial arithmetic.

The proofs in the paper are noncomputational and do not depend on the code here.

## Installation

Reference environment: Python 3.12.3, SymPy 1.14.0 and mpmath 1.3.0.

```sh
python3 -m pip install -r requirements.txt
./run_all.sh
```

## Scripts by section

| Where | Script | Paper section | Content |
|---|---|---|---|
| §1 Thm 1.2, §3 Lem 3.2, §3 Prop 3.3, §3 Ex 3.4 | `check_asymmetric_factors.py` | `sec:introduction`, `sec:frequencies` | Enumerate inventories, test both orientations, construct common neighbors and compare exact spectra on exterior cosets. |
| §2 Prop 2.3, §3 Lem 3.1 | `check_three_part_spectra.py` | `sec:marked-gaps`, `sec:frequencies` | Compare folded three-part gap counts with cyclic correlations and Fourier products. |
| §2 eq. (2.1), §2 Prop 2.1, §3 eq. (3.1), §3 Lem 3.1, §3 Prop 3.3, §3 Ex 3.4 | `check_orientation.py` | `sec:marked-gaps`, `sec:frequencies` | Compare weighted coefficients with squared multiplicity differences, search both readings for a periodic profile, test attainable weights and check the weight-15 obstruction. |

A failed assertion stops the run.  A successful run ends with `ALL PASS`.

## Coverage by section

| Section | Scope |
|---|---|
| `sec:introduction` | For every Schur-equal pair through weight ten not related by translation or a half-turn, find a common inner factor and two equal-inventory outer ribbons, all three distinct from their reversals (`thm:common-inner`). |
| `sec:marked-gaps` | Check the path coefficients and the correlation identity for every word through weight twelve and the polarized correlation identity for every pair with equal two-part data.  Exact character calculations test both directions of `prop:spectral-support` on selected pairs, including the unit and pairs with an empty support.  The weight-15 pair distinguishes agreement through three parts from `eq:homometry`; the weight-24 pair distinguishes spectral separation from the mixed count in `lem:energy`. |
| `sec:marked-gaps`, `sec:frequencies` | Check the weight characterization following `prop:orientation` through weight twelve for both agreement through three parts and full inventory equality, excluding identical and reversed pairs.  For \(2\le d,m\le8\), check the cuts and full inventories of \((1,m-1)\circ(1,d-1)\) and \((m-1,1)\circ(1,d-1)\), including coincidence at \(m=2\) and whole reversal at \(d=2\). |
| `sec:frequencies` | For cyclic orders through 60, check the two difference orders and both primitive sums in the common-neighbor argument of `lem:conductor`, scaling the first generator to one.  For the weight-45 pair of `ex:period`, check the inventories, the asymmetric factors, the failure of inner weight five and the constancy on exterior cosets used in `prop:orientation`.  No claim of exhaustive coverage at weight 45 is made. |
| `sec:frequencies` | For all distinct pairs with equal two-part inventories through weight twelve, check `eq:discrepancy` by partition and in total.  Compare the defect in `eq:scalar` with the labeled sum, grouping the multipliers separately for each sign, and check `eq:orientation` on nontrivial three-part matches.  For the weight-15 pair in `ex:period`, test cancellation on every positive triple and exclude both proper inner weights.  Separate controls test whether orientation implies three-part equality and whether folded counts suffice. |

## Dependencies

Refer to `requirements.txt`.

## License

Code is made available under the MIT license (see `LICENSE.txt`), or as
otherwise noted in the comments of the file.

This directory is also subject to the patent and trademark terms in the
LICENSE.txt at the root of the repository.

## References

Refer to the paper for references.
