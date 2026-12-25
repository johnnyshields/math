# Computational supplement — Enumeration and asymptotic rigidity of skew Schur equivalence classes

Cross-check scripts for *Enumeration and asymptotic rigidity of skew Schur equivalence classes*. They recompute the finite identities and examples listed below from the boundary, strip, or polynomial definitions in `shields-2026-skew-schur-enumeration.tex`.

The proofs in the paper are noncomputational and do not depend on the code here.

## Installation

```sh
python3 -m pip install -r requirements.txt
./run_all.sh
```

## Scripts by section

| Script | Paper section or result | Content |
|---|---|---|
| `verify_enumeration_area.py` | `subsec:weighted-templates`, `thm:mask-minima` | Five area-48 rank counts via the weighted ballot transfers and first-template inversion. Pure-path minima and the two width-four active heads. |
| `verify_enumeration_growth.py` | `sec:classes-by-span`, `sec:classes-by-area` | Five scaled floors and two root intervals using exact rational enclosures. |

A failed assertion stops the run with a nonzero status. A successful run ends with `ALL PASS`.

## Coverage by section

The table lists the finite checks reproduced here. They do not certify the general arguments outside those checks.

## Dependencies

Refer to `requirements.txt`.

## License

The code is licensed under the MIT License. This directory is also subject to the patent and trademark terms in the `LICENSE.txt` at the root of the repository.

## References

Refer to the paper for references.
