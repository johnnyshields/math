# Computational supplement — A proof of ribbon Schur equivalence by mixed derivatives

Cross-check scripts for *A proof of ribbon Schur equivalence by mixed derivatives* (`shields-2026-skew-ribbon-clock.tex`).  The paper recovers a common inner ribbon using mixed derivatives.  The check compares the generic first-derivative orders with a direct search for common inner factors in a fixed orientation.

The proofs in the paper are noncomputational and do not depend on the code here.

## Installation

Use Python 3.10 or newer and run `bash run_all.sh` from this directory.  The check uses only exact integer arithmetic.

## Scripts by section

| Section | Script | Check |
|---|---|---|
| `sec:boundary`, `sec:repetition`, `sec:descent`, `sec:generic-orders` | `check_generic_orders.py` | Compare boundary division, recurrence support, derivative orders and literal factorization. |

## Coverage by section

| Section | Scope |
|---|---|
| `sec:boundary` | The support obtained by reachability in `eq:recurrence` is checked independently by solving both boundary series at the all-ones point in `eq:coordinates`. |
| `sec:repetition` | Compare the least compatible weight of `prop:repetition` with the greatest shared weight and the switch gcd in explicit aligned pairs. |
| `sec:descent` | Reconstruct both cut sets by `eq:cuts` for every candidate inner weight. |
| `sec:generic-orders` | For every distinct Schur-equal pair through span ten and selected larger pairs, check the first departure from each grid, the greatest weight in `prop:generic-orders` and the truncated test.  The generic gcd lies between the individual-column and support gcds under divisibility.  Nonnegativity allows evaluation at ones for each column; the script does not infer generic rank from a numerical rank.  Examples test the span-36 strict inequalities, canonical suffixes and the role of reflection. |

## Dependencies

Refer to `requirements.txt`.  No third-party package is required for the integer checks.

## License

Code is made available under the MIT license (see `LICENSE.txt`), or as
otherwise noted in the comments of the file.

This directory is also subject to the patent and trademark terms in the
LICENSE.txt at the root of the repository.

## References

Refer to the paper for references.
