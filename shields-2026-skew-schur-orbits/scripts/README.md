# Computational supplement — The geometry of skew Schur equivalence classes

Cross-check scripts for *The geometry of skew Schur equivalence classes*. They recompute the finite identities and examples listed below from the boundary, strip, or polynomial definitions in `shields-2026-skew-schur-orbits.tex`.

The exterior-effect example uses an exact finite displacement calculation. The scripts reproduce it and check the geometry and prices on the named examples.

## Installation

```sh
python3 -m pip install -r requirements.txt
./run_all.sh
```

## Scripts by section

| Script | Paper section or result | Content |
|---|---|---|
| `verify_orbits_prices.py` | `sec:translations`, `subsec:budget-graph`, `thm:corner-graph` | Unique optimizing displacements, signed endpoint identity, dilation, corner prices and connectivity at price cutoffs. |

A failed assertion stops the run with a nonzero status. A successful run ends with `ALL PASS`.

## Coverage by section

The table lists the finite checks reproduced here. They do not certify the general arguments outside those checks.

## Dependencies

Refer to `requirements.txt`.

## License

The code is licensed under the MIT License. This directory is also subject to the patent and trademark terms in the `LICENSE.txt` at the root of the repository.

## References

Refer to the paper for references.
