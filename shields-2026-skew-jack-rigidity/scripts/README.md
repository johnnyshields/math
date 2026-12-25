# Computational supplement — Recognition of connected skew diagrams from the normalized Jack first jet

Cross-check scripts for *Recognition of connected skew diagrams from the normalized Jack first jet*. They recompute the finite identities and examples listed below from the boundary, strip, or polynomial definitions in `shields-2026-skew-jack-rigidity.tex`.

The proofs in the paper are noncomputational and do not depend on the code here.

## Installation

```sh
python3 -m pip install -r requirements.txt
./run_all.sh
```

## Scripts by section

| Script | Paper section or result | Content |
|---|---|---|
| `verify_jack_certificates.py` | `app:half-angle`, `app:placements` | Short-list residues, the six elementary prime intervals, and exact singleton placement witnesses. |

A failed assertion stops the run with a nonzero status. A successful run ends with `ALL PASS`.

## Coverage by section

The table lists the finite checks reproduced here. They do not certify the general arguments outside those checks.

## Dependencies

Refer to `requirements.txt`.

## License

The code is licensed under the MIT License. This directory is also subject to the patent and trademark terms in the `LICENSE.txt` at the root of the repository.

## References

Refer to the paper for references.
