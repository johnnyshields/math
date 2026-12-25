# Computational supplement — Recovering connected skew diagrams from Macdonald and Hall–Littlewood coefficients

Cross-check scripts for *Recovering connected skew diagrams from Macdonald and Hall–Littlewood coefficients*. They recompute the finite identities and examples listed below from the boundary, strip, or polynomial definitions in `shields-2026-skew-deformation-inverse.tex`.

The specialized comparisons in `app:finite` use exact finite arithmetic. The scripts reproduce those comparisons and check the new symbolic identities.

## Installation

```sh
python3 -m pip install -r requirements.txt
./run_all.sh
```

## Scripts by section

| Script | Paper section or result | Content |
|---|---|---|
| `verify_inverse_short_queries.py` | `app:finite` | Four-, five-, seven-, and nine-cell Hall comparisons; normalized and raw Jack jets and the named nine-cell factorization. |

A failed assertion stops the run with a nonzero status. A successful run ends with `ALL PASS`.

## Coverage by section

The table lists the finite checks reproduced here. They do not certify the general arguments outside those checks.

## Dependencies

Refer to `requirements.txt`.

## License

The code is licensed under the MIT License. This directory is also subject to the patent and trademark terms in the `LICENSE.txt` at the root of the repository.

## References

Refer to the paper for references.
