# Computational supplement — Orders of contact in deformations of skew Schur functions

Cross-check scripts for *Orders of contact in deformations of skew Schur functions*. They recompute the finite identities and examples listed below from the boundary, strip, or polynomial definitions in `shields-2026-skew-deformation-contact.tex`.

The finite comparisons use exact integer and symbolic arithmetic, not numerical approximation.

## Installation

```sh
python3 -m pip install -r requirements.txt
./run_all.sh
```

## Scripts by section

| Script | Paper section or result | Content |
|---|---|---|
| `verify_contact_turns.py` | `subsec:exceptions`, `subsec:jack-turns` | Exceptional Hall values at ±1 and zero; equal distance multisets, lag discrepancy, and exact Jack crossing and pole certificates. |
| `verify_contact_corners.py` | `sec:corners` | Hall coefficient products, turn factors, alphabet evaluations, and difference and projective gcds. |
| `verify_contact_jack.py` | `sec:corners`, `app:nine` | Jack 522/441 strip weights, all nine signatures, Schur coefficients, and raw turn roots. |

A failed assertion stops the run with a nonzero status. A successful run ends with `ALL PASS`.

## Coverage by section

The table lists the finite checks reproduced here. They do not certify the general arguments outside those checks.

## Dependencies

Refer to `requirements.txt`. `verify_contact_jack.py` and `verify_contact_turns.py` share the strip geometry in `verify_contact_corners.py`.

## License

The code is licensed under the MIT License. This directory is also subject to the patent and trademark terms in the `LICENSE.txt` at the root of the repository.

## References

Refer to the paper for references.
