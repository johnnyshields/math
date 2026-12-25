# Computational supplement — A classification of skew diagrams up to Schur equivalence

Cross-check scripts for *A classification of skew diagrams up to Schur equivalence*. They recompute the finite identities and examples listed below from the boundary, strip, or polynomial definitions in `shields-2026-skew-existence-ayb.tex`.

The classification proof is noncomputational. The coarser-data examples use the exact descent-count and interpolation calculations reproduced here.

## Installation

```sh
python3 -m pip install -r requirements.txt
./run_all.sh
```

## Scripts by section

| Script | Paper section or result | Content |
|---|---|---|
| `verify_ayb_coarser_data.py` | `subsec:coarse-descent` | Descent and major-index frequencies, distinct descent-set counts, and determinant evaluations through fifteen letters. |

A failed assertion stops the run with a nonzero status. A successful run ends with `ALL PASS`.

## Coverage by section

The table lists the finite checks reproduced here. They do not certify the general arguments outside those checks.

## Dependencies

Refer to `requirements.txt`.

## License

The code is licensed under the MIT License. This directory is also subject to the patent and trademark terms in the `LICENSE.txt` at the root of the repository.

## References

Refer to the paper for references.
